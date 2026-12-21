"""Compare a full two-height restore with a checked extension from height one.

From lean/ with VERTRA_KEYS and VERTRA_ZK set to the built executables:
lake env python3 -Bu ../runtime/vertra-consensus/continuation.py SETUP NEW_REPORT
Add --recovery for the three-height interrupted publication exercise.

The local operator holds the committee and checkpoint pins independently.
Only the operator's full local replay can supply the additional prefix token.
The sender never supplies that token. Timings are single local wall samples.
"""

import argparse
from contextlib import ExitStack, contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from time import monotonic_ns

from dispatch import check, digest
import history
import bundle as bundles
from recovery import exercise, prefix_token
from validator import Rejected, Validator


def suffix_sizes(bundle, prior_height, height, checkpoint, history_root):
    check(0 < prior_height < height, "expected a strict nonempty prefix")
    files = {path.name: path.stat().st_size for path in bundle.iterdir()}
    rounds = {f"{h}.rounds" for h in range(prior_height + 1, height + 1)}
    check(set(files) == rounds | {"history.index", "checkpoint.bin", "suffix.bucket"}
          and all(files.values()), "unexpected or incomplete suffix export")
    for name, pin in (("checkpoint.bin", checkpoint), ("history.index", history_root)):
        check(sha256((bundle / name).read_bytes()).hexdigest() == pin, f"wrong {name} digest")
    return dict(history_index=files["history.index"], suffix_bucket=files["suffix.bucket"],
                checkpoint=files["checkpoint.bin"], certificates=sum(files[name] for name in rounds),
                total=sum(files.values()))


@contextmanager
def changed(path, replacement=None):
    original = path.read_bytes()
    path.write_bytes(replacement if replacement is not None else
                     original[:-1] + bytes([original[-1] ^ 1]))
    try:
        yield
    finally:
        path.write_bytes(original)


def negatives(worker, root, pin, token, first, second):
    """Each refusal must preserve the old evidence and active history pointer."""
    store = root / "negative"
    bundle = root / "suffix"
    prefix, target = first["checkpoint"], second["checkpoint"]
    pointer = store / "public-history"
    pair = store / (first["history"] + ".rounds")
    original = pointer.stat()
    rejected = []

    def refuse(name, reason, *, prior=prefix, approved=token, expected=target):
        before = pair.read_bytes()
        try:
            worker.command("restore-suffix", root / "registry", pin, store, prior, approved,
                           bundle, expected)
        except Rejected as error:
            check(reason in str(error), f"unexpected rejection of {name}: {error}")
        else:
            raise AssertionError(f"accepted {name}")
        check(os.path.samestat(pointer.stat(), original) and pointer.read_bytes() == digest(first["history"])
              and pair.read_bytes() == before, "failed join changed the checked prefix")
        rejected.append(name)

    # A valid checkpoint with an unrelated local active history cannot start the join.
    shutil.copyfile(bundle / "checkpoint.bin", store / "objects" / target)
    refuse("wrong local predecessor", "does not match the active history", prior=target)
    wrong = ("1" if token[0] == "0" else "0") + token[1:]
    refuse("wrong prefix token", "prefix token", approved=wrong)
    with changed(pair):
        refuse("altered local certificate", "prefix token")
    # The last framed root in the one-stack index names the local manifest.
    frame = (store / "objects" / first["history"]).read_bytes()[-65:]
    check(frame[::2] == b"\x01" * 32 + b"\0", "bad local history framing")
    with changed(store / "objects" / frame[1::2].hex()):
        refuse("damaged local archive", "damaged bucket object")
    refuse("wrong target pin", "Checkpoint encoding or pin mismatch", expected=prefix)
    with changed(bundle / "history.index"):
        refuse("damaged target index", "Invalid target history index")
    with changed(bundle / "checkpoint.bin", (root / "bundle-1/checkpoint.bin").read_bytes()), \
            changed(bundle / "history.index", (store / "objects" / first["history"]).read_bytes()):
        refuse("nonextension", "strict extension", expected=prefix)
    # Give the checker a canonical two-height index with the roots reversed.
    # Bind both new digests so only the ordered prefix comparison rules it out.
    index = (bundle / "history.index").read_bytes()
    check(index[-130:-65] == frame and index[-65:] != frame, "unexpected root order")
    reordered = index[:-130] + index[-65:] + frame
    checkpoint = bytearray((bundle / "checkpoint.bin").read_bytes())
    start = len(b"HODGE_LEDGER_CHECKPOINT_V1") + 1
    check(checkpoint[start:start+64:2] == sha256(index).digest(), "unexpected history field")
    checkpoint[start:start+64:2] = sha256(reordered).digest()
    with changed(bundle / "history.index", reordered), changed(bundle / "checkpoint.bin", checkpoint):
        refuse("divergent prefix", "does not extend the checked prefix", expected=sha256(checkpoint).hexdigest())
    with changed(bundle / "suffix.bucket"):
        refuse("damaged suffix object", "Bucket object digest mismatch")
    with changed(bundle / "2.rounds", pair.read_bytes()):
        refuse("wrong-height certificate", "Ed25519 verification failed")
    return rejected


def transfer_series(plans, *, interrupt_last=False):
    """Fetch consecutive one-height suffixes from one surviving local mirror.

    Each plan is (absolute height, public export, download path, target pin).
    No reader-side prefix token enters the network fixture.
    """
    from live import Providers, stop
    check(plans and [p[0] for p in plans] == list(range(2, 2 + len(plans))),
          "expected consecutive suffixes starting at height two")
    inventory = []
    with TemporaryDirectory(dir=plans[0][2].parent) as directory, ExitStack() as stack:
        root = Path(directory)
        providers = Providers(root, stack)
        for height, exported, _, checkpoint in plans:
            refs = bundles.index(exported, height, after_height=height - 1)
            check(refs["objects"]["checkpoint.bin"] == checkpoint, "unapproved target checkpoint")
            published = providers.publish(exported)
            check({k: value.hex() for k, value in published.items()} == refs["objects"],
                  "mirror publication differs from the suffix inventory")
            inventory.append(refs)
        home = root / "reader"
        trust = home / "trust"
        trust.mkdir(parents=True)
        # Use the same local reader identity that both providers pinned.
        (home / "tls").symlink_to(providers.clients[4], target_is_directory=True)
        locations = []
        for i, source in enumerate(providers.sources):
            locations.append(f"{source.host}:{source.port}")
            (trust / f"mirror-{i}.pem").write_text(source.certificate)
        (trust / "mirrors.json").write_text(json.dumps(locations))
        # A successful direct probe proves the first provider was live. It
        # populates no download cache. Account only for the later cold fetch.
        _, first, _, pin = plans[0]
        probe = providers.sources[0].get(4, home / "tls", digest(pin))
        check(probe == (first / "checkpoint.bin").read_bytes(), "primary probe disagrees")
        stop(providers.processes[0])
        check(not (home / "recovery").exists(), "expected an empty transfer cache")
        timings = []
        for plan, refs in zip(plans, inventory):
            height, exported, received, checkpoint = plan
            start = monotonic_ns()
            if interrupt_last and height == plans[-1][0]:
                # Withhold the last file after a verified partial fetch.
                # A cache hit must survive losing its remote copy, while a
                # damaged cache hit must be replaced before use.
                resume_fetch(home, providers.paths[1], refs, height, checkpoint, received)
            else:
                bundles.fetch(home, 4, refs, height, checkpoint, received, after_height=height - 1)
            timings.append(monotonic_ns() - start)
        stop(providers.processes[1])
        check(all(proc.poll() is not None for proc in providers.processes), "mirror still running")
    results = []
    for (height, exported, received, _), refs, elapsed in zip(plans, inventory, timings):
        check(bundles.index(received, height, after_height=height - 1) == refs,
              "downloaded inventory differs")
        for name in refs["objects"]:
            check((received / name).read_bytes() == (exported / name).read_bytes(),
                  "downloaded suffix differs from export")
        results.append(dict(transport="loopback-mtls", primary_probe=True, fetched_from="mirror-1",
                            providers_offline=True, objects=refs["objects"], fetch_ns=elapsed,
                            payload_bytes=sum((received / name).stat().st_size for name in refs["objects"])))
    return results


def resume_fetch(home, mirror, refs, height, checkpoint, dest):
    """Exercise verified partial download and retry against a temporary mirror."""
    objects = refs["objects"]
    cache = home / "recovery/objects"
    last = objects[f"{height}.rounds"]
    absent = mirror / last
    pending = absent.with_suffix(".pending")
    absent.rename(pending)
    try:
        bundles.fetch(home, 4, refs, height, checkpoint, dest, after_height=height - 1)
    except FileNotFoundError as error:
        check(last in str(error), "the wrong transfer failed")
    else:
        raise AssertionError("completed a suffix without its detached pair")
    pending.rename(absent)
    check(not os.path.lexists(dest), "a partial suffix became visible")
    for address in objects.values():
        if address != last:
            check(sha256((cache / address).read_bytes()).hexdigest() == address,
                  "verified partial download missing")
    # The mirror is a disposable test fixture. Remove the checkpoint only
    # after it has been cached. Its digest must still be verified on retry.
    (mirror / checkpoint).unlink()
    index = objects["history.index"]
    (cache / index).write_bytes(b"damaged cache")
    bundles.fetch(home, 4, refs, height, checkpoint, dest, after_height=height - 1)
    check(sha256((cache / index).read_bytes()).hexdigest() == index, "cache repair failed")


def recover(root, pin, summaries, base):
    """Use a single checked replica for both interruptions, with all providers down."""
    check(len(summaries) == 3, "expected three certified heights")
    targets = [history.validate(row, h) for h, row in enumerate(summaries, 1)]
    check(all(base.get(k) == v for k, v in targets[0].items()), "wrong starting replica")
    plans = [(h, root / f"export-{h}", root / f"received-{h}", row["checkpoint"])
             for h, row in enumerate(summaries[1:], 2)]
    transfers = transfer_series(plans, interrupt_last=True)
    for (h, _, received, checkpoint), result in zip(plans, transfers):
        sizes = suffix_sizes(received, h - 1, h, checkpoint, targets[h - 1]["history"])
        check(result["payload_bytes"] == sizes["total"], "inconsistent transfer size")
        result.update(height=h, bytes=sizes, resumed=h == 3)
    print("Both checked extensions received. Mirrors offline.", flush=True)
    report = exercise(root / "registry", pin, root / "replica-1", summaries, [p[2] for p in plans])
    report.update(schema="vertra-recovery-v1", targets=targets, transfers=transfers)
    return report


def compare(root, pin, first, second):
    """Only read the caller's public registry and bundle-1, bundle-2 directories."""
    from live import parse
    history.validate(first, 1)
    history.validate(second, 2)
    digest(pin)
    with TemporaryDirectory(prefix="vertra-join-") as directory:
        work = Path(directory)
        for name in ("registry", "bundle-1", "bundle-2"):
            shutil.copytree(root / name, work / name)
        registry, prior, sender = work / "registry", work / "replica-1", work / "replica-2"
        prefix, target = first["checkpoint"], second["checkpoint"]
        suffix = work / "suffix"
        with Validator() as worker:
            full = history.replay(worker, work, pin, 2, second)
            print("Full restore from genesis checked", flush=True)
            base = history.replay(worker, work, pin, 1, first)
            # Retain this result in operator memory, outside the store and
            # transfer. Check it against the already verified local record.
            start = monotonic_ns()
            token = worker.command("anchor", registry, pin, prior, prefix)
            anchor_ns = monotonic_ns() - start
            old_pair = (prior / (first["history"] + ".rounds")).read_bytes()
            check(token == prefix_token(pin, prefix, [old_pair]), "incorrect checked prefix token")
            print("Verified and pinned the local prefix", flush=True)
            exported = work / "exported"
            reply = worker.command("export-suffix", registry, pin, sender, target, prefix, exported)
            check(parse(reply) == second, "sender disagrees with the target")
            [delivery] = transfer_series([(2, exported, suffix, target)])
            exported.rename(work / "offline-exported")
            sizes = suffix_sizes(suffix, 1, 2, target, second["history"])
            check(delivery["payload_bytes"] == sizes["total"], "inconsistent suffix byte count")
            print("Received the exact suffix from mirror 1. Both mirrors offline.", flush=True)
            check(sizes["total"] < full["bytes"]["total"], "suffix was not smaller than full export")
            shutil.copytree(prior, work / "negative")
            start = monotonic_ns()
            result = worker.command("restore-suffix", registry, pin, prior, prefix, token, suffix, target)
            elapsed = monotonic_ns() - start
            joined = history.compare_restore(2, second, parse(result), (prior / "public-history").read_bytes())
            check((prior / (first["history"] + ".rounds")).read_bytes() == old_pair,
                  "join replaced prefix evidence")
            print(f"Checked suffix in {elapsed / 1e9:.3f} s, {sizes['total']} bytes", flush=True)
            rejected = negatives(worker, work, pin, token, first, second)
        # Reopen with a new checker and no access to the bundle at its old path.
        # Ordinary status always verifies every packet and quorum from genesis.
        for name in ("bundle-1", "bundle-2", "suffix", "replica-2"):
            (work / name).rename(work / ("offline-" + name))
        with Validator() as reader:
            reader.command("pin", registry)
            start = monotonic_ns()
            reopened = reader.command("status", registry, pin, prior, target)
            status_ns = monotonic_ns() - start
            check(parse(reopened) == second, "joined history failed independent full replay")
        print(f"Fresh full replay agreed. Rejected {len(rejected)} invalid joins.", flush=True)
    return dict(committee=pin, prefix=base, full=full, transfer=delivery,
                suffix=dict(**joined, bytes=sizes, restore_ns=elapsed),
                anchor_bytes=32, anchor_ns=anchor_ns, full_status_ns=status_ns, rejected=rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("setup", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--recovery", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    if os.path.lexists(args.report) or not args.report.parent.is_dir():
        parser.error("use a new report file in an existing directory")
    if not all((args.setup / name).is_file() for name in ("params.bin", "vk.bin")):
        parser.error("expected a development setup with params.bin and vk.bin")
    with TemporaryDirectory(prefix="vertra-continuation-") as directory:
        root = Path(directory)
        with TemporaryDirectory(dir=root) as private, ExitStack() as stack:
            active = Path(private)
            workers = [stack.enter_context(Validator()) for _ in range(4)]
            pin = history.provision(active, args.setup, workers)
            summaries = []
            parent = "genesis"
            for height in range(1, 4 if args.recovery else 3):
                row = history.settle(active, args.setup, workers, pin, parent, height, root / f"bundle-{height}")
                if args.recovery and height > 1:
                    from live import parse
                    reply = workers[0].command("export-suffix", active / "registry", pin, active / "store-0",
                                               row["checkpoint"], parent, root / f"export-{height}")
                    check(parse(reply) == row, "sender disagrees with the target")
                summaries.append(row)
                parent = row["checkpoint"]
                print(f"Certified and exported height {height}", flush=True)
            shutil.copytree(active / "registry", root / "registry")
        if args.recovery:
            with Validator() as reader:
                base = history.replay(reader, root, pin, 1, summaries[0])
            result = recover(root, pin, summaries, base)
        else:
            result = compare(root, pin, *summaries)
    with args.report.open("x") as output:
        json.dump(result, output, indent=2)
        output.write("\n")


if __name__ == "__main__":
    main()
