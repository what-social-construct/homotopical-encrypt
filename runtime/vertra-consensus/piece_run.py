"""Compare recovery from one funded Vertra history on three isolated readers.

The first payment is the two-jump exercise. The same guarded committee
certifies two more payments. Download the three alternatives over loopback
and shut off both mirrors before any checker opens the received files.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import multiprocessing
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import bundle
from dispatch import check, digest
import history
import objects
import pieces
from recovery import check_anchor, checked_reply, interrupt, retained, stamp
from validator import Validator

CHUNK = 1024
STOP = 73


def client(root, providers, i):
    """Use a distinct, initially empty cache for each recovery strategy."""
    home = root / f"client-{i}"
    trust = home / "trust"
    trust.mkdir(parents=True)
    (home / "tls").symlink_to(providers.clients[i], target_is_directory=True)
    mirrors = []
    for j, source in enumerate(providers.sources):
        mirrors.append(f"{source.host}:{source.port}")
        (trust / f"mirror-{j}.pem").write_text(source.certificate)
    (trust / "mirrors.json").write_text(json.dumps(mirrors))
    return home


def stop_download(home, inventory, checkpoint, dest, height, budget):
    """Only the test child exits. Use the real TLS client and cache writer."""
    obtain = objects.obtain
    installed = set()

    def stop_after_four(sources, identity, tls, address, cache):
        data = obtain(sources, identity, tls, address, cache)
        installed.add(address)
        if len(installed) == 4:
            os._exit(STOP)
        return data

    objects.obtain = stop_after_four
    pieces.fetch(home, 4, pieces.inventory(inventory), height, 1, checkpoint, dest, budget=budget)


def interrupt_download(home, inventory, checkpoint, dest, height, *, budget=None):
    """Inject a process exit only in the test reader, after four different pieces."""
    child = multiprocessing.get_context("spawn").Process(
        target=stop_download, args=(home, inventory, checkpoint, dest, height, budget))
    child.start()
    child.join(60)
    if child.is_alive():
        child.kill()
        child.join()
    check(child.exitcode == STOP and not os.path.lexists(dest),
          "expected a private interruption before publication")
    return cache_sizes(home / "recovery" / "objects")


def cache_sizes(directory):
    """Only complete, rechecked copies count as successful payload."""
    return {path.name: len(objects.read(directory, digest(path.name))) for path in directory.iterdir()}


def account(refs, partial, repaired, resumed):
    """Count the bytes received by both processes, including one replacement."""
    records = refs["objects"]
    order = [chunk for name in bundle.names(3, after_height=1)
             for chunk in records[name]["pieces"]]
    sizes = {}
    for record in records.values():
        for i, address in enumerate(record["pieces"]):
            length = min(CHUNK, record["size"] - i * CHUNK)
            check(0 < length <= CHUNK and sizes.setdefault(address, length) == length,
                  "inconsistent transfer lengths")
    first = list(dict.fromkeys(order))[:4]
    check(len(first) == 4 and set(partial) == set(first) and repaired in first
          and all(partial[key] == sizes[key] for key in first), "wrong interrupted prefix")
    downloaded = sum(partial.values()) + resumed["network_bytes"]
    payload = sum(sizes[d] for d in order)
    check(len(order) == resumed["pieces"] and resumed["payload_bytes"] == payload
          and resumed["metadata_bytes"] == len(pieces.encode(refs))
          and resumed["cached_bytes"] + resumed["network_bytes"] == payload
          and resumed["network_pieces"] + resumed["cached_pieces"] == len(order)
          and resumed["network_pieces"] == len(sizes) - len(first) + 1
          and downloaded == sum(sizes.values()) + sizes[repaired],
          "restart fetched an unexpected number of pieces or bytes")
    return dict(chunk_size=CHUNK, pieces=len(order), distinct_pieces=len(sizes),
                payload_bytes=payload, metadata_bytes=resumed["metadata_bytes"],
                before_exit_bytes=sum(partial.values()), resumed_bytes=resumed["network_bytes"],
                repaired_bytes=sizes[repaired], retained_bytes=sum(partial.values()) - sizes[repaired],
                network_bytes=downloaded, interrupted_exit=STOP)


def resume(root, providers, exported, checkpoint, dest, pointer):
    from live import stop
    home = client(root, providers, 4)
    refs = pieces.pack(exported, 3, 1, CHUNK, providers.paths[0])
    inventory = home / "pieces.json"
    inventory.write_bytes(pieces.encode(refs))
    cache = home / "recovery" / "objects"
    before = stamp(pointer)
    partial = interrupt_download(home, inventory, checkpoint, dest, 3)
    check(stamp(pointer) == before, "interrupted download changed the active pointer")
    stop(providers.processes[0])
    check(pieces.pack(exported, 3, 1, CHUNK, providers.paths[1]) == refs,
          "mirror inventories differ")
    # Remove a cached piece from the only surviving provider. Damage a
    # different cache entry to make sure the fresh reader rechecks both.
    saved, repaired = list(dict.fromkeys(chunk for name in bundle.names(3, after_height=1)
                                         for chunk in refs["objects"][name]["pieces"]))[:2]
    check(saved in partial and repaired in partial and saved != repaired, "missing checkpoint slices")
    (providers.paths[1] / saved).unlink()
    (cache / repaired).write_bytes(b"damaged cache")
    raw = subprocess.check_output([sys.executable, "-B", pieces.__file__, "fetch", home, "4",
                                   inventory, "3", "1", checkpoint, dest], timeout=120)
    result = json.loads(raw)
    check(result["index"] == bundle.index(exported, 3, after_height=1)
          == bundle.index(dest, 3, after_height=1), "incorrect reconstructed file set")
    check(stamp(pointer) == before, "downloading changed the active history")
    for name in refs["objects"]:
        check((exported / name).read_bytes() == (dest / name).read_bytes(), "reassembly differs")
    return account(refs, partial, repaired, result)


def ordinary(home, i, providers, plans):
    """Meter verified, unique cache installations on an initially cold reader."""
    metadata = payload = 0
    expected = {}
    for height, prior, checkpoint, exported, dest in plans:
        refs = bundle.index(exported, height, after_height=prior)
        names = bundle.names(height, after_height=prior)
        addresses = refs if prior is None else refs["objects"]
        for name in names:
            data = (exported / name).read_bytes()
            address = digest(addresses[name])
            objects.put(providers.paths[1], data, address)
            expected[address.hex()] = len(data)
            payload += len(data)
        bundle.fetch(home, i, refs, height, checkpoint, dest, after_height=prior)
        check(bundle.index(dest, height, after_height=prior) == refs, "baseline download differs")
        metadata += len((json.dumps(refs, sort_keys=True) + "\n").encode())
    check(cache_sizes(home / "recovery/objects") == expected, "incomplete baseline cache")
    return dict(network_bytes=sum(expected.values()), payload_bytes=payload, metadata_bytes=metadata)


def deliver(root, rows):
    """Fetch the long suffix first, the two short ones and then the full history."""
    from live import Providers, stop
    read = root / "received"
    read.mkdir()
    target = rows[-1]["checkpoint"]
    with TemporaryDirectory(dir=root) as temp, ExitStack() as stack:
        mirror = Path(temp)
        providers = Providers(mirror, stack)
        span = resume(mirror, providers, root / "export-span", target, read / "span",
                      root / "replica-1/public-history")
        singles = ordinary(client(mirror, providers, 1), 1, providers, [
            (h, h - 1, rows[h-1]["checkpoint"], root / f"export-{h}", read / f"step-{h}")
            for h in (2, 3)])
        full = ordinary(client(mirror, providers, 2), 2, providers, [
            (3, None, target, root / "bundle-3", read / "bundle-3")])
        stop(providers.processes[1])
        check(all(p.poll() is not None for p in providers.processes), "providers still online")
    return dict(transport="loopback-mtls", providers_offline=True,
                pieces=span, successive=singles, full=full)


def export(worker, registry, pin, sender, prior, target, dest):
    from live import parse
    reply = worker.command("export-suffix", registry, pin, sender, target["checkpoint"],
                           prior["checkpoint"], dest)
    check(parse(reply) == target, "suffix sender disagrees with the committed target")


def produce(root, setup):
    """Keep every signer and guard in place through all three heights."""
    from funded_entry import FundedEntry, audit
    active = root / "active"
    active.mkdir()
    with ExitStack() as stack:
        workers = [stack.enter_context(Validator()) for _ in range(4)]
        pin = history.provision(active, setup, workers)
        public, candidates = history.admit_candidates(active, setup, workers, pin, "genesis", 1)
        case = FundedEntry()
        case.scenario = "stair"
        stack.callback(case.doCleanups)
        reports, timing, first = case.decide(active, workers, pin, public, candidates, root / "bundle-1")
        # Capture the original targets before the next admission advances the signer.
        audit(active, reports, timing)
        rows = [first]
        registry = active / "registry"
        sender = active / "store-0"
        for h in (2, 3):
            row = history.settle(active, setup, workers, pin, rows[-1]["checkpoint"], h, root / f"bundle-{h}")
            export(workers[0], registry, pin, sender, rows[-1], row, root / f"export-{h}")
            rows.append(row)
            print("Same committee certified and exported height", h, flush=True)
        export(workers[0], registry, pin, sender, first, rows[-1], root / "export-span")
        shutil.copytree(registry, root / "registry")
    active.rename(root / "offline")
    return pin, rows, timing


def restore_steps(root, pin, rows, token):
    from live import parse
    store = root / "step-reader"
    registry = root / "registry"
    with Validator() as reader:
        for h in (2, 3):
            prior, target = rows[h-2:h]
            reply = reader.command("restore-suffix", registry, pin, store, prior["checkpoint"], token,
                                   root / f"received/step-{h}", target["checkpoint"])
            check(parse(reply) == target and (store / "public-history").read_bytes() == digest(target["history"]),
                  "single-height restore disagrees with committed payment")
            if h == 2:
                token = reader.command("anchor", registry, pin, store, target["checkpoint"])
                check_anchor(store, pin, rows[:2], token)
    return parse(reply)


def restore_span(root, pin, rows, token):
    """Stage both payments, exit before activation, and recover the entire request."""
    first, middle, target = rows
    store = root / "replica-1"
    pointer = store / "public-history"
    before = stamp(pointer)
    prefix = retained(store, [first])
    args = (root / "registry", pin, store, first["checkpoint"], token,
            root / "received/span", target["checkpoint"])
    code = interrupt("before", *args)
    check(stamp(pointer) == before and pointer.read_bytes() == digest(first["history"])
          and retained(store, [first]) == prefix, "staging changed the active prefix")
    # Even with both new checkpoint records present, the reader must
    # still see the original pointer. Check every staged file by content.
    for row in (middle, target):
        for name in ("history", "checkpoint"):
            objects.read(store / "objects", digest(row[name]))
        check((store / (row["history"] + ".rounds")).read_bytes() ==
              (root / "received/span" / (row["height"] + ".rounds")).read_bytes(),
              "incorrect staged quorum pair")
    with Validator() as reader:
        action = checked_reply(reader.command("recover-suffix", *args), target)
    check(action == "published" and pointer.read_bytes() == digest(target["history"])
          and retained(store, [first]) == prefix, "failed to activate exactly the pinned target")
    return dict(interrupted_exit=code, active_after_staging=1, active_after_retry=3, recovery=action)


def compare(root, pin, rows, timing, base, token):
    check(len(rows) == 3 and timing["schema"] == "vertra-stair-v1" and timing["committee"] == pin
          and timing["round"] == 5 and timing["jumps"] == [4, 5] and timing["slot"] == 2,
          "wrong first decision or committee")
    targets = [history.validate(row, h, expected_round=5 if h == 1 else 0)
               for h, row in enumerate(rows, 1)]
    check(all(base[k] == v for k, v in targets[0].items()), "wrong starting replica")
    store = root / "replica-1"
    check((store / "public-history").read_bytes() == digest(rows[0]["history"]),
          "wrong starting checkpoint")
    check_anchor(store, pin, rows[:1], token)
    shutil.copytree(store, root / "step-reader")
    transfers = deliver(root, rows)
    print("Verified all downloads after restart. Both mirrors offline.", flush=True)
    read = root / "received"
    shutil.copytree(root / "registry", read / "registry")

    def restore_full():
        with Validator() as worker:
            return history.replay(worker, read, pin, 3, rows[-1])

    with ThreadPoolExecutor(max_workers=3) as pool:
        genesis = pool.submit(restore_full)
        steps = pool.submit(restore_steps, root, pin, rows, token)
        span = pool.submit(restore_span, root, pin, rows, token)
        full, successive, activation = genesis.result(), steps.result(), span.result()
    check(successive == rows[-1] and all(full[k] == v for k, v in targets[-1].items()),
          "different final monetary states")
    # Every path must agree on the tip and on the exact intermediate
    # checkpoints and detached certificates. No reader borrows another's files.
    for reader in (store, root / "step-reader", read / "replica-3"):
        check((reader / "public-history").read_bytes() == digest(rows[-1]["history"]),
              "different active histories")
        for row in rows:
            for field in ("history", "checkpoint"):
                objects.read(reader / "objects", digest(row[field]))
            pair = reader / (row["history"] + ".rounds")
            check(pair.read_bytes() == (read / "bundle-3" / (row["height"] + ".rounds")).read_bytes(),
                  "different detached evidence")
    return dict(schema="vertra-pieces-v1", committee=pin, targets=targets, consensus=timing,
                transfers=transfers, activation=activation, all_checkpoints_equal=True)


def main():
    from funded_entry import funded_receipt
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("setup", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    observations = os.environ.get("VERTRA_ENTRY_REPORTS")
    if os.path.lexists(args.report) or not args.report.parent.is_dir():
        parser.error("use a new report file in an existing directory")
    if observations and (os.path.lexists(observations) or Path(observations).resolve() == args.report.resolve()):
        parser.error("use a separate new observation directory")
    if not all((args.setup / name).is_file() for name in ("params.bin", "vk.bin")):
        parser.error("expected a development setup with params.bin and vk.bin")
    with TemporaryDirectory(prefix="vertra-pieces-") as directory:
        root = Path(directory)
        pin, rows, timing = produce(root, args.setup)
        with Validator() as reader:
            base = history.replay(reader, root, pin, 1, rows[0], expected_round=5)
            token = reader.command("anchor", root / "registry", pin, root / "replica-1", rows[0]["checkpoint"])
        funded_receipt(pin, timing, base)
        result = compare(root, pin, rows, timing, base, token)
    with args.report.open("x") as output:
        json.dump(result, output, indent=2)
        output.write("\n")
    print("All three readers agree at height 3", result["targets"][-1]["checkpoint"])


if __name__ == "__main__":
    main()
