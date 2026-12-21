"""Four guarded signers on a fixed local schedule, then fresh full-history restores.

From lean/ with VERTRA_KEYS and VERTRA_ZK set to the built executables:
lake env python3 -Bu ../runtime/vertra-consensus/history.py SETUP NEW_REPORT --heights 4

This isolates ledger replay. There is no network, timeout, or peer election.
The measured interval is a complete Lean restore into an initialized genesis
store, including verification and publication, in a warm persistent worker.
"""

import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from time import monotonic_ns

from dispatch import Context, check, digest, store
import observation
from validator import Validator


def slot_at(height):
    return 2 if height % 2 else 1


def output_at(height):
    return 0 if height == 0 else 2 * (height - 1) + slot_at(height)


def validate(summary, height, *, expected_round=0):
    """Check the funded one-resource trajectory independently of the returned roots."""
    live = output_at(height)
    spent = [output_at(i) for i in range(height)]
    check(summary["height"] == str(height) and summary["round"] == str(expected_round),
          "wrong height or round")
    check(summary["live"] == str(live), "unexpected live resource")
    check(summary["spent"] == ",".join(map(str, spent)), "unexpected spent history")
    for name in ("history", "checkpoint", "state"):
        digest(summary[name])
    # BoundedProof.checkedEvaluation checks that exactly one copy of the
    # output is live. seriesCatalog gives it a value of seven and an owner
    # determined by ID parity. These are balances derived from that marking.
    return dict(height=height, slot=slot_at(height), live=live, spent=spent,
                balances=dict(Alice=0, Bob=7 if live % 2 else 0, Carol=0 if live % 2 else 7),
                **{key: summary[key] for key in ("history", "checkpoint", "state")})


def provision(root, setup, workers):
    from live import KEYS, IDS, parallel, run
    registry = root / "registry"
    observation.init(root / "source", registry)
    shutil.copyfile(setup / "vk.bin", registry / "vk.bin")
    for i in IDS:
        node = root / f"{i}/node"
        (root / str(i)).mkdir(mode=0o700)
        node.mkdir(mode=0o700)
        (root / f"{i}/guard").mkdir(mode=0o700)
        run(KEYS, "keygen", node / "seed", registry / f"{i}.pub")

    def enroll(i):
        workers[i].command("enroll", registry, i, root / f"{i}/node/seed")
        return workers[i].command("init", root / f"store-{i}")

    check(len(set(parallel(enroll))) == 1, "different genesis histories")
    pins = parallel(lambda i: workers[i].command("pin", registry))
    check(len(set(pins)) == 1, "different pinned committees")
    digest(pins[0])
    return pins[0]


def certify(root, pin, height, slot):
    """Round zero with all four shares in both QCs. No simulated signatures."""
    from live import KEYS, IDS, parallel, run
    decision = root / f"decision-{height}"
    decision.mkdir()
    (decision / "slot").write_text(str(slot))

    def vote(i):
        node, guard = root / f"{i}/node", root / f"{i}/guard"
        share = decision / f"{phase}-{i}"
        proof = "-"
        if phase == "precommit":
            proof = node / f"lock-{height}-0-{slot}.qc"
            store(proof, (decision / "prevote.qc").read_bytes(), immutable=True)
        run(KEYS, "series-vote", node, guard, 0, phase, node / f"candidate-{slot}.target",
            proof, share)
        raw = share.read_bytes()
        check(len(raw) == 65 and raw[0] == i, "bad signer share")
        return raw

    for tag, phase in enumerate(("prevote", "precommit")):
        qc = decision / f"{phase}.qc"
        qc.write_bytes(b"VERTRA_QC_V1" + bytes(8) + bytes([tag]) + b"".join(parallel(vote)))
        node = root / "0/node"
        run(KEYS, "series-check", node / "roster", pin, height, 0, phase,
            node / f"candidate-{slot}.target", qc)
    for i in IDS:
        node = root / f"{i}/node"
        status = json.loads(run(KEYS, "series-status", node, root / f"{i}/guard", pin,
                                node / "roster", node / "candidate-1.target", node / "candidate-2.target"))
        check(status == dict(id=i, height=height, round=0, step="precommit", candidate=slot,
                             locked_round=0, locked_candidate=slot), "incorrect guarded reservation")
    return decision


def admit_candidates(root, setup, workers, pin, parent, height):
    from live import parallel, parse, payment
    public = payment(root, setup, workers[0], pin, parent, height)
    observation.sign(root / "source", Context(pin, height, parent), public)

    def admit(i):
        return workers[i].command("admit", root / "registry", pin, root / f"store-{i}",
                                  parent, public, root / f"{i}/node", root / f"{i}/guard", i)

    ready = parallel(admit)
    check(len(set(ready)) == 1 and ready[0].startswith(f"ready height={height} "),
          "validators did not admit the same candidates")
    candidates = parse(ready[0].split(" ", 1)[1])
    check(candidates["first"] != candidates["second"], "expected competing spends")
    return public, candidates


def publish(root, workers, pin, parent, height, public, candidates, decisions, bundle, *, expected_round=0):
    from live import parallel, parse
    slot = slot_at(height)

    def commit(i):
        return parse(workers[i].command("commit", root / "registry", pin, root / f"store-{i}",
                                        parent, public, decisions[i]))

    reports = parallel(commit)
    summary = reports[0]
    check(all(row == summary for row in reports), "validator histories diverged")
    check(summary["state"] == candidates["first" if slot == 1 else "second"], "wrong successor")
    validate(summary, height, expected_round=expected_round)
    exported = workers[0].command("export", root / "registry", pin, root / "store-0",
                                  summary["checkpoint"], bundle)
    check(parse(exported) == summary, "export disagrees with commit")
    return summary


def settle(root, setup, workers, pin, parent, height, bundle):
    public, candidates = admit_candidates(root, setup, workers, pin, parent, height)
    decision = certify(root, pin, height, slot_at(height))
    return publish(root, workers, pin, parent, height, public, candidates,
                   [decision] * len(workers), bundle)


def bundle_sizes(bundle, height, checkpoint):
    files = {path.name: path.stat().st_size for path in bundle.iterdir()}
    rounds = {f"{h}.rounds" for h in range(1, height + 1)}
    check(set(files) == rounds | {"history.bucket", "checkpoint.bin"} and all(files.values()),
          "unexpected or incomplete export")
    check(sha256((bundle / "checkpoint.bin").read_bytes()).hexdigest() == checkpoint,
          "exported checkpoint does not match pin")
    return dict(history_bucket=files["history.bucket"], checkpoint=files["checkpoint.bin"],
                certificates=sum(files[name] for name in rounds), total=sum(files.values()))


def compare_restore(height, committed, restored, active, *, expected_round=0):
    check(restored == committed and active.hex() == committed["history"],
          "full replay disagrees with original history")
    return validate(restored, height, expected_round=expected_round)


def replay(worker, root, pin, height, summary, *, expected_round=0):
    from live import parse
    bundle, replica = root / f"bundle-{height}", root / f"replica-{height}"
    sizes = bundle_sizes(bundle, height, summary["checkpoint"])
    genesis = worker.command("init", replica)
    check({p.name for p in (replica / "objects").iterdir()} == {genesis}, "nonempty replica")
    start = monotonic_ns()
    result = worker.command("restore", root / "registry", pin, replica, "genesis",
                            bundle, summary["checkpoint"])
    elapsed = monotonic_ns() - start
    row = compare_restore(height, summary, parse(result), (replica / "public-history").read_bytes(),
                          expected_round=expected_round)
    return dict(**row, bytes=sizes, restore_ns=elapsed)


def benchmark(root, setup, heights):
    check(type(heights) is int and heights > 0, "expected a positive number of heights")
    from live import IDS
    active = root / "active"
    active.mkdir()
    summaries = []
    with ExitStack() as stack:
        workers = [stack.enter_context(Validator()) for _ in IDS]
        pin = provision(active, setup, workers)
        parent = "genesis"
        for height in range(1, heights + 1):
            print(f"Preparing height {height} of {heights}", flush=True)
            summary = settle(active, setup, workers, pin, parent, height, root / f"bundle-{height}")
            parent = summary["checkpoint"]
            summaries.append(summary)
            print(f"Height {height} agreed and exported, live={summary['live']}", flush=True)

    # The reader has only a public registry, pins and exported bytes. Its
    # process starts after the four writers and every signer have exited.
    (active / "registry").rename(root / "registry")
    active.rename(root / "offline")
    rows = []
    with Validator() as reader:
        for height, summary in enumerate(summaries, 1):
            row = replay(reader, root, pin, height, summary)
            rows.append(row)
            print(f"Restored height {height} from genesis, {row['bytes']['total']} bytes, "
                  f"{row['restore_ns'] / 1e9:.3f} s", flush=True)
    return dict(committee=pin, heights=heights, signers=4, round=0, ticks=100,
                mode="local-scheduled-signed", replay="fresh-genesis-store-warm-worker", results=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("setup", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--heights", type=int, default=4)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    if args.heights <= 0:
        parser.error("expected a positive number of heights")
    if os.path.lexists(args.report) or not args.report.parent.is_dir():
        parser.error("use a new report file in an existing directory")
    if not all((args.setup / name).is_file() for name in ("params.bin", "vk.bin")):
        parser.error("expected a development setup with params.bin and vk.bin")
    with TemporaryDirectory(prefix="vertra-history-") as directory:
        results = benchmark(Path(directory), args.setup, args.heights)
    with args.report.open("x") as output:
        json.dump(results, output, indent=2)
        output.write("\n")


if __name__ == "__main__":
    main()
