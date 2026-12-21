"""Recover the same routed payments from genesis and from a checked prefix.

The two readers use the provisioned reader identity with independent stores
and download caches. Only the operator holds the checkpoint pins and local
prefix token. The recovery allowance is fixed before the first piece GET.
"""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from hashlib import sha256
import json
import multiprocessing
import os
import subprocess
import sys

import bundle
from dispatch import check, digest, read, store
from history import validate
import objects
from peer import CERT, QC_SIZE
from piece_run import CHUNK, STOP, cache_sizes, interrupt_download
import pieces
from recovery import check_anchor, retained, stamp
from validator import Validator

LIMIT = 11 * 1024
FORFEIT = 74


def fresh_client(reader, name):
    """A fresh transfer cache, with no second copy of the reader's private key."""
    client = reader / name
    client.mkdir(mode=0o700)
    for directory in ("tls", "trust"):
        (client / directory).symlink_to(reader / directory, target_is_directory=True)
    return client


def cold_fetch(reader, name, inventory, checkpoint, height):
    client = fresh_client(reader, name)
    dest = client / "bundle"
    bundle.fetch(client, 4, inventory, height, checkpoint, dest)
    check(bundle.index(dest, height) == inventory, "full bundle differs from inventory")
    sizes = cache_sizes(client / "recovery/objects")
    check(set(sizes) == set(inventory.values()), "unexpected cold cache")
    raw = (json.dumps(inventory, sort_keys=True) + "\n").encode()
    return dest, dict(metadata_bytes=len(raw), network_bytes=sum(sizes.values()))


def decision_round(row, height, expected=None):
    text = row.get("round")
    check(type(text) is str and 1 <= len(text) <= 20 and text.isascii() and text.isdecimal()
          and int(text) < 2**64, "invalid decision round")
    actual = int(text)
    check(expected is None or type(expected) is int and actual == expected, "unexpected decision round")
    validate(row, height, expected_round=actual)
    return actual


def checked_pair(path, expected_round):
    """Match both CoupledCodec.frame headers. Lean independently verifies the signatures."""
    raw = read(path, 3 * (QC_SIZE + 65) + 1)
    size = raw[::2].find(b"\x00")
    check(size > 0 and raw[:2 * size:2] == b"\x01" * size, "broken certificate frame")
    for phase, qc in enumerate((raw[1:2 * size:2], raw[2 * size + 1:])):
        header = CERT + expected_round.to_bytes(8, "big") + bytes([phase])
        check(len(qc) in (QC_SIZE, QC_SIZE + 65) and qc.startswith(header),
              "wrong certificate round or phase")
        ids = list(qc[len(header)::65])
        check(ids == sorted(set(ids)) and ids[-1] < 4, "wrong certificate signers")
    return raw


def _evidence(local, row):
    return local / (row["history"] + ".rounds")


@dataclass(frozen=True)
class RetainedPrefix:
    """Private replay receipt kept by the operator across the second admission."""
    pin: str
    first: tuple
    stamps: tuple
    token: str = field(repr=False)
    transfer: dict

    def confirm(self, reader, pin, first, expected_round):
        check(self.pin == pin and self.first == tuple(sorted(first.items())),
              "prefix committee or payment changed")
        local = reader / "store"
        check(self.stamps == (stamp(local / "public-history"), retained(local, [first])),
              "active prefix or retained evidence changed")
        check_anchor(local, pin, [first], self.token)
        return checked_pair(_evidence(local, first), decision_round(first, 1, expected_round))


def checked_prefix(reader, pin, first, downloaded, *, expected_round=None):
    from live import parse
    number = decision_round(first, 1, expected_round)
    pair = checked_pair(downloaded / "1.rounds", number)
    local = reader / "store"
    args = reader / "registry", pin, local
    with Validator() as worker:
        worker.command("init", local)
        restored = parse(worker.command("restore", *args, "genesis", downloaded, first["checkpoint"]))
        check(decision_round(restored, 1, number) == number and restored == first, "wrong initial payment")
        check((local / "public-history").read_bytes() == digest(first["history"])
              and checked_pair(_evidence(local, first), number) == pair, "wrong restored prefix evidence")
        token = worker.command("anchor", *args, first["checkpoint"])
    check_anchor(local, pin, [first], token)
    return token


def _publish_first(root, first, expected_round):
    from routed import publish
    folder = root / "v0/bundle-1"
    refs = bundle.index(folder, 1)
    check(set(p.name for p in folder.iterdir()) == set(refs)
          and refs["checkpoint.bin"] == first["checkpoint"], "wrong first export")
    checked_pair(folder / "1.rounds", decision_round(first, 1, expected_round))
    publish(root, folder)  # The content-addressed importer accepts identical copies.
    return refs


def _retain(reader, pin, first, refs, expected_round):
    downloaded, transfer = cold_fetch(reader, "prefix", refs, first["checkpoint"], 1)
    token = checked_prefix(reader, pin, first, downloaded, expected_round=expected_round)
    local = reader / "store"
    stamps = stamp(local / "public-history"), retained(local, [first])
    return RetainedPrefix(pin, tuple(sorted(first.items())), stamps, token, transfer)


def retain_prefix(root, pin, first, *, expected_round=6):
    """Replay the first public bundle before admitting a successor. Never copy a signer."""
    refs = _publish_first(root, first, expected_round)
    return _retain(root / "reader", pin, first, refs, expected_round)


def piece_sizes(refs):
    """Distinct addresses in first-request order, irrespective of JSON key order."""
    check(refs["chunk_size"] == CHUNK, "unexpected routed piece size")
    sizes = {}
    for name in bundle.names(2, after_height=1):
        descriptor = refs["objects"][name]
        for i, address in enumerate(descriptor["pieces"]):
            length = min(CHUNK, descriptor["size"] - i * CHUNK)
            check(length > 0 and sizes.setdefault(address, length) == length,
                  "inconsistent piece lengths")
    return sizes


def check_spend(refs, first_cache, saved, repaired, before, result):
    """Derive totals from the actual piece lengths and the immutable inventory."""
    sizes = piece_sizes(refs)
    check(len(first_cache) == 4 and set(first_cache) == set(list(sizes)[:4])
          and all(sizes[key] == size for key, size in first_cache.items())
          and saved in first_cache and repaired in first_cache and saved != repaired,
          "unexpected interrupted cache")
    raw = pieces.encode(refs)
    initial = sum(first_cache.values())
    paid = sum(sizes.values()) + sizes[repaired]
    for state, payload in ((before, initial), (result["budget"], paid)):
        check(state["limit_bytes"] == LIMIT and state["metadata_bytes"] == len(raw)
              and state["inventory_sha256"] == sha256(raw).hexdigest()
              and state["reserved_bytes"] == payload and state["spent_bytes"] == len(raw) + payload
              and state["remaining_bytes"] == LIMIT - len(raw) - payload >= 0,
              "allowance changed across reader restart")
    check(result["pieces"] == sum(len(obj["pieces"]) for obj in refs["objects"].values())
          and result["network_bytes"] + initial == paid
          and result["network_pieces"] == len(sizes) - 3
          and result["metadata_bytes"] == len(raw)
          and result["payload_bytes"] == sum(obj["size"] for obj in refs["objects"].values()),
          "unexpected delivery count")
    return dict(chunk_size=CHUNK, pieces=result["pieces"], distinct_pieces=len(sizes),
                before_exit_bytes=initial, retained_bytes=initial - sizes[repaired],
                repaired_bytes=sizes[repaired], resumed_bytes=result["network_bytes"],
                network_bytes=paid, metadata_bytes=len(raw), interrupted_exit=STOP,
                budget=result["budget"], changed_limit_rejected=True)


def restart_download(home, refs, checkpoint, servers, survivor):
    """Exercise the real piece reader with the issuer offline and only one mirror left."""
    from live import stop
    inventory = home / "extension.json"
    store(inventory, pieces.encode(refs), immutable=True)
    dest = home / "extension"
    pointer = home / "store/public-history"
    active = stamp(pointer)
    cache = home / "recovery/objects"
    check(not os.path.lexists(cache), "expected a fresh extension cache")
    partial = interrupt_download(home, inventory, checkpoint, dest, 2, budget=LIMIT)
    before = pieces.budget_status(home, 2, 1, checkpoint)
    check(stamp(pointer) == active and servers[0].poll() is None, "wrong interruption point")
    stop(servers[0])
    saved, repaired = refs["objects"]["checkpoint.bin"]["pieces"]
    check(saved in partial and repaired in partial, "checkpoint pieces were not cached")
    # The healthy cached copy now has no live source. A different piece
    # must be fetched again, under the original allowance.
    (survivor / saved).unlink()
    (cache / repaired).write_bytes(b"damaged cache")
    cmd = [sys.executable, "-B", pieces.__file__, "fetch", home, "4", inventory,
           "2", "1", checkpoint, dest, "--budget"]
    bad = subprocess.run([*cmd, str(LIMIT + 1)], capture_output=True, timeout=60)
    check(bad.returncode == 2 and b"piece inventory or budget changed" in bad.stderr
          and not os.path.lexists(dest)
          and pieces.budget_status(home, 2, 1, checkpoint) == before,
          "changed allowance was not refused")
    result = json.loads(subprocess.check_output([*cmd, str(LIMIT)], timeout=120))
    check(stamp(pointer) == active and pieces.budget_status(home, 2, 1, checkpoint) == result["budget"]
          and result["index"] == bundle.index(dest, 2, after_height=1)
          and result["index"]["objects"] == {k: v["sha256"] for k, v in refs["objects"].items()},
          "wrong extension or premature activation")
    return dest, check_spend(refs, partial, saved, repaired, before, result)


def _fetch_child(home, checkpoint, limit, attempt):
    """Interpose only in a test process, never in the normal fetch command."""
    refs = pieces.inventory(home / "extension.json")
    original = objects.Source.get
    calls, received = [], []

    def observed(source, identity, keys, address):
        if attempt == 0:
            # The provider iterator has synced the reservation. Exit before
            # opening even the first TCP connection or writing a cache file.
            check(address.hex() == next(iter(piece_sizes(refs))), "wrong first reservation")
            os._exit(FORFEIT)
        calls.append(address.hex())
        data = original(source, identity, keys, address)
        received.append(address.hex())
        return data

    objects.Source.get = observed
    try:
        result = pieces.fetch(home, 4, refs, 2, 1, checkpoint, home / "extension", budget=limit)
    except ValueError as error:
        if str(error) != "piece budget exhausted":
            raise
        result = None
    log = dict(calls=calls, received=received, result=result)
    store(home / f"attempt-{attempt}.json", json.dumps(log).encode(), immutable=True)


def _attempt(home, checkpoint, limit, attempt):
    child = multiprocessing.get_context("spawn").Process(
        target=_fetch_child, args=(home, checkpoint, limit, attempt))
    child.start()
    child.join(120)
    if child.is_alive():
        child.kill()
        child.join()
    check(child.exitcode == (FORFEIT if attempt == 0 else 0), "unexpected routed reader exit")
    if attempt:
        return json.loads((home / f"attempt-{attempt}.json").read_bytes())


def reservation_boundary(reader, refs, pin, first, second, token, original, servers, survivor):
    """Two independent allowances against one checked ledger, with one mirror down."""
    checkpoint = second["checkpoint"]
    local = reader / "store"
    pointer = local / "public-history"
    baseline = stamp(pointer), retained(local, [first])
    check(pointer.read_bytes() == digest(first["history"]), "wrong active prefix")
    check_anchor(local, pin, [first], token)
    check(refs["objects"]["checkpoint.bin"]["sha256"] == checkpoint, "different target pin")
    check(servers[0].poll() is not None and servers[1].poll() is None, "expected one surviving mirror")
    # The damaged-cache exercise removed a good checkpoint piece. Restore
    # public copies before testing two genuinely empty caches.
    check(pieces.pack(original, 2, 1, CHUNK, survivor) == refs, "different extension inventory")
    raw = pieces.encode(refs)
    sizes = piece_sizes(refs)
    order = list(sizes)
    lost, final = sizes[order[0]], sizes[order[-1]]
    need = sum(sizes.values())
    exact = len(raw) + need + lost
    receipt = dict(metadata_bytes=len(raw), distinct_bytes=need, forfeited_bytes=lost,
                   final_piece_bytes=final, required_bytes=exact, distinct_pieces=len(order))
    for case, limit in (("short", exact - 1), ("exact", exact)):
        home = fresh_client(reader, case)
        dest = home / "extension"
        cache = home / "recovery/objects"
        inventory = home / "extension.json"
        store(inventory, raw, immutable=True)

        def confirm(reserved, expected, published=False):
            state = pieces.budget_status(home, 2, 1, checkpoint)
            spent = len(raw) + reserved
            check(state == dict(limit_bytes=limit, metadata_bytes=len(raw), reserved_bytes=reserved,
                                inventory_sha256=sha256(raw).hexdigest(), spent_bytes=spent,
                                remaining_bytes=limit - spent), "wrong persistent allowance")
            check((cache_sizes(cache) if cache.exists() else {}) == expected,
                  "wrong verified cache after restart")
            check(os.path.lexists(dest) == published and inventory.read_bytes() == raw
                  and (stamp(pointer), retained(local, [first])) == baseline,
                  "unexpected publication or modified prefix")
            check_anchor(local, pin, [first], token)
            return state

        _attempt(home, checkpoint, limit, 0)
        before = confirm(lost, {})
        complete = case == "exact"
        wanted = order if complete else order[:-1]
        expected = {address: sizes[address] for address in wanted}
        trial = _attempt(home, checkpoint, limit, 1)
        check(trial["received"] == wanted and list(dict.fromkeys(trial["calls"])) == wanted,
              "unexpected mirror request or response")
        state = confirm(lost + sum(expected.values()), expected, published=complete)
        result = trial["result"]
        evidence = dict(interrupted_exit=FORFEIT, cached_after_exit_bytes=0,
                        after_exit=before, budget=state, network_bytes=sum(expected.values()),
                        network_pieces=len(wanted), final_piece_requested=order[-1] in trial["calls"])
        if not complete:
            check(result is None and state["remaining_bytes"] == final - 1, "expected one byte short")
            retry = _attempt(home, checkpoint, limit, 2)
            check(retry == dict(calls=[], received=[], result=None)
                  and confirm(lost + need - final, expected) == state,
                  "exhausted retry changed state or contacted a provider")
            evidence.update(retry_provider_calls=len(retry["calls"]), retry_budget_unchanged=True,
                            destination_absent=True)
        else:
            check(result and result["budget"] == state and state["remaining_bytes"] == 0
                  and result["network_bytes"] == need and result["network_pieces"] == len(order)
                  and result["index"] == bundle.index(dest, 2, after_height=1)
                  and all((dest / k).read_bytes() == (original / k).read_bytes()
                          for k in bundle.names(2, after_height=1)), "wrong exact-limit download")
            evidence.update(identical_suffix=True)
        receipt[case] = evidence
    receipt["prefix_unchanged"] = True
    return reader / "exact/extension", receipt


def checked_downloads(warm, first, second, suffix, full, *, expected_first_round=None):
    """Require one exact pair per height before either reader can activate the successor."""
    rounds = decision_round(first, 1, expected_first_round), decision_round(second, 2)
    pairs = [checked_pair(full / f"{i}.rounds", r) for i, r in enumerate(rounds, 1)]
    check(checked_pair(_evidence(warm, first), rounds[0]) == pairs[0]
          and checked_pair(suffix / "2.rounds", rounds[1]) == pairs[1],
          "cold and warm inputs use different quorum pairs")
    for folder in (suffix, full):
        check(sha256(read(folder / "checkpoint.bin")).hexdigest() == second["checkpoint"],
              "different target checkpoint")
    return pairs


def verify(reader, pin, first, second, token, suffix, full, wallet, *, expected_first_round=None):
    """Run both ledger checks with every provider and every validator offline."""
    from live import parse, run
    warm, cold = reader / "store", reader / "cold/store"
    check_anchor(warm, pin, [first], token)
    pairs = checked_downloads(warm, first, second, suffix, full, expected_first_round=expected_first_round)
    prior = retained(warm, [first])
    key = reader / "teaching-key"
    key.write_text("1\n")

    def restore(local):
        with Validator() as worker:
            args = reader / "registry", pin, local
            if local == warm:
                reply = worker.command("restore-suffix", *args, first["checkpoint"], token,
                                       suffix, second["checkpoint"])
            else:
                worker.command("init", local)
                reply = worker.command("restore", *args, "genesis", full, second["checkpoint"])
            check(parse(reply) == second, "recovered a different routed payment")
            cell = local / "restored.cell"
            check(parse(worker.command("read", *args, second["checkpoint"], cell)) == second
                  and run(wallet, "open", key, cell) == "1", "wallet recovery failed")
            return cell.read_bytes()

    with ThreadPoolExecutor(max_workers=2) as pool:
        a, b = pool.map(restore, (warm, cold))
    check(a == b and retained(warm, [first]) == prior, "wallet bytes or original evidence changed")
    for local in (warm, cold):
        check((local / "public-history").read_bytes() == digest(second["history"]), "different active tip")
        for row, pair in zip((first, second), pairs):
            for field in ("history", "checkpoint"):
                objects.read(local / "objects", digest(row[field]))
            check(checked_pair(_evidence(local, row), int(row["round"])) == pair,
                  "different detached certificates")
    return [sha256(pair).hexdigest() for pair in pairs]


def recover(root, output, pin, first, second, servers, wallet, *, prefix=None, expected_first_round=None):
    from live import parse, stop
    from routed import RELAYS, VOTERS, publish
    sender, home = root / "v0", root / "reader"
    prior_round = decision_round(first, 1, expected_first_round)
    final_round = decision_round(second, 2)
    reused = prefix is not None
    if reused:
        prefix.confirm(home, pin, first, prior_round)
    else:
        one = _publish_first(root, first, prior_round)
    exported = sender / "extension"
    with Validator() as worker:
        reply = worker.command("export-suffix", sender / "registry", pin, sender / "store",
                               second["checkpoint"], first["checkpoint"], exported)
        check(parse(reply) == second, "station exported a different successor")
    target = sender / "bundle-2"
    two = bundle.index(target, 2)
    check(two["checkpoint.bin"] == second["checkpoint"], "wrong successor export")
    checked_pair(target / "1.rounds", prior_round)
    checked_pair(target / "2.rounds", final_round)
    publish(root, target)
    mirrors = [root / f"mirror-{i}/public" for i in range(2)]
    refs = pieces.pack(exported, 2, 1, CHUNK, mirrors[0])
    check(pieces.pack(exported, 2, 1, CHUNK, mirrors[1]) == refs, "different mirror inventories")
    for role in ("issuer", "source", *RELAYS, *VOTERS):
        (root / role).rename(root / f"offline-{role}")
    if not reused:
        prefix = _retain(home, pin, first, one, prior_round)
    prefix.confirm(home, pin, first, prior_round)
    token = prefix.token
    print("Reader checked height 1 independently. All writers offline.", flush=True)
    suffix, extension = restart_download(home, refs, second["checkpoint"], servers, mirrors[1])
    exact, boundary = reservation_boundary(home, refs, pin, first, second, token, suffix, servers, mirrors[1])
    full, cold = cold_fetch(home, "cold", two, second["checkpoint"], 2)
    stop(servers[1])
    check(all(proc.poll() is not None for proc in servers), "a provider is still online")
    print("Restarted within the original allowance. Both mirrors offline.", flush=True)
    prefix.confirm(home, pin, first, prior_round)
    pairs = verify(home, pin, first, second, token, exact, full, wallet, expected_first_round=prior_round)
    record = dict(schema="vertra-routed-recovery-v1", committee=pin, parent=first["checkpoint"],
                  target=second["checkpoint"], history=second["history"], state=second["state"],
                  height=2, live=int(second["live"]), spent=list(map(int, second["spent"].split(","))),
                  prefix=prefix.transfer, prefix_retained_before_successor=reused,
                  rounds=[prior_round, final_round], certificate_pair_sha256=pairs,
                  extension=extension, reservation_boundary=boundary, full=cold,
                  providers_offline=True, certificates_equal=True,
                  wallet_bit=1)
    store(output / "recovery-2.json", (json.dumps(record, indent=2) + "\n").encode(), immutable=True)
    print("Cold and resumed readers verified both payments, the same quorum pairs and wallet bit 1.")
