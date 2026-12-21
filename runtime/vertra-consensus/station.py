"""Run one Vertra validator through a single proposed height on its own host."""

import argparse
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Thread
from time import monotonic_ns, sleep, time

from dispatch import SIZE, check, configured, context_args, read, store
from validator import Validator, Rejected
import objects
from network import parse_endpoint
from peer import delays, digest, endpoints, gather_ns, proposal_scope

HERE = Path(__file__).resolve().parent


def sources(home, allow_remote):
    trust = home / "trust"
    locations = json.loads(read(trust / "mirrors.json"))
    check(isinstance(locations, list) and 1 <= len(locations) <= 8, "expected 1..8 mirrors")
    result = []
    for i, address in enumerate(locations):
        host, port = parse_endpoint(address, allow_remote=allow_remote)
        result.append(objects.Source(port, (trust / f"mirror-{i}.pem").read_text(), host))
    return result


def receive_queue(route, i, listener):
    # Lost acknowledgements can be retried even while the proof checker is busy.
    while True:
        try:
            route.receive(listener, i)
        except (ValueError, OSError, EOFError) as error:
            if listener.fileno() == -1:
                return
            print("Refused handoff:", error, file=sys.stderr, flush=True)


def obtain(route, i, remote, inputs):
    path = route.queued(i)
    cache = route.home / "staging" / str(route.context.height) / "objects"
    proposal = last = None
    missing = set()
    while True:
        if proposal is None or time() >= proposal.expires:
            # Avoid re-running the verifier while waiting for a renewal.
            if not path.exists() or (raw := read(path, SIZE)) == last:
                sleep(0.2)
                continue
            proposal = route.recorded(i)
            last = raw
            if time() >= proposal.expires:
                continue
        check(proposal.issued <= time(), "submission is not yet valid")
        for name, address in proposal.refs.items():
            try:
                data = objects.obtain(remote, i, route.keys, address, cache)
            except FileNotFoundError:
                if name not in missing:
                    print(f"hold missing={name}", flush=True)
                missing.add(name)
                continue
            missing.discard(name)
            (inputs / name).write_bytes(data)
        if not missing and proposal.issued <= time() < proposal.expires:
            source = route.home / "registry" / "observation.pub"
            if "backup" in route.endpoints or os.path.lexists(source):
                # Reject a substituted pair before expensive owner verification.
                # Lean independently checks the original bytes and archives them.
                import observation
                observation.verify(source, route.context, inputs)
            if proposal.issued <= time() < proposal.expires:
                return proposal
        sleep(1)


def export_bundle(home, args, worker, result):
    dest = home / f"bundle-{args.height}"
    with TemporaryDirectory(dir=home) as directory:
        stage = Path(directory) / "bundle"
        worker.command("export", home / "registry", args.committee, home / "store",
                       result["checkpoint"], stage)
        if dest.exists():
            for item in stage.iterdir():
                check(item.read_bytes() == (dest / item.name).read_bytes(), "conflicting prior export")
        else:
            stage.rename(dest)
    store(home / f"exported-{args.height}", result["checkpoint"].encode())


def vote(args, worker, inputs, admission, intake_ns, admit_ns, report=None):
    home, height, i = args.home, args.height, args.id
    node = home / "node"
    decision = node / f"decision-{height}"
    events = home / f"events-{height}.jsonl"
    cmd = [sys.executable, "-B", HERE / "peer.py", node, args.guard, home / "registry",
           args.committee, str(i), str(height), home / "trust" / "peers.json",
           "--slot", str(args.slot), "--timeout", str(args.timeout), "--events", events]
    if args.allow_remote:
        cmd.append("--allow-remote")
    if args.measure:
        cmd.append("--measure")
    if getattr(args, "trace_retries", False):
        cmd.append("--trace-retries")
    if getattr(args, "gather_ms", None) is not None:
        cmd.extend(["--gather-ms", str(args.gather_ms)])
    if args.delay_ms is not None:
        cmd.extend(["--delay-ms", args.delay_ms])
    fds = ()
    if args.peer_fd is not None:
        cmd += ["--fd", str(args.peer_fd)]
        fds = (args.peer_fd,)
    peer = subprocess.Popen(cmd, pass_fds=fds)
    try:
        if fds:
            os.close(args.peer_fd)
        while not decision.exists():
            check(peer.poll() is None, "peer exited without a decision")
            sleep(0.05)
        start = monotonic_ns()
        resumed = report is not None
        if not resumed:
            report = worker.command("commit", home / "registry", args.committee, home / "store",
                                    args.parent, inputs, decision)
        result = dict(item.split("=", 1) for item in report.split())
        check(result["height"] == str(height), "unexpected committed height")
        targets = {n: read(node / f"candidate-{n}.target", 4096) for n in (1, 2)}
        scope = digest(proposal_scope(args.committee, height, read(node / "roster", 128), targets)).hex()
        receipt = dict(id=i, committee=args.committee, parent=args.parent, scope=scope,
                       result=result, admission=admission, intake_ns=intake_ns,
                       admission_ns=admit_ns, commit_ns=None if resumed else monotonic_ns() - start)
        path = home / f"receipt-{height}.json"
        keep = False
        if resumed and path.exists():
            try:
                prior = json.loads(read(path))
                keep = (isinstance(prior, dict) and prior.keys() == receipt.keys() and
                        all(prior[k] == receipt[k] for k in ("id", "committee", "parent", "scope", "result")))
            except ValueError:
                pass  # Rebuild a damaged receipt from the checked archive.
        if not keep:
            store(path, json.dumps(receipt).encode())
        print(report, flush=True)
        if args.export:
            export_bundle(home, args, worker, result)
        # A laggard may need this pair long after the other peers committed.
        check(peer.wait() == 0, "decision relay exited unexpectedly")
    finally:
        if peer.poll() is None:
            peer.terminate()
            try:
                peer.wait(timeout=5)
            except subprocess.TimeoutExpired:
                peer.kill()
                peer.wait()


def run(args, *, before_vote=None):
    check(before_vote is None or not args.allow_remote, "the staged exercise is loopback only")
    route = configured(args)
    home, i = args.home, args.id
    remote = sources(home, args.allow_remote)
    endpoints(home / "trust" / "peers.json", args.allow_remote)
    delays(args.delay_ms)
    # One owner of the local inbox, signer and peer at a time. Rust separately
    # serializes and authenticates the signer and its disjoint guard.
    with (home / "station.lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with route.listener(f"v{i}", args.fd) as listener, Validator() as worker, \
                TemporaryDirectory(dir=home) as directory:
            inputs = Path(directory)
            Thread(target=receive_queue, args=(route, i, listener), daemon=True).start()
            print("Accepting payment references", flush=True)
            decision = home / "node" / f"decision-{args.height}"
            if decision.exists():
                prior = worker.command("resume", home / "registry", args.committee,
                                       home / "store", args.parent, args.height, decision)
                if prior != "pending":
                    return vote(args, worker, inputs, "recovered", None, None, prior)
            start = monotonic_ns()
            while True:
                proposal = obtain(route, i, remote, inputs)
                fetched = monotonic_ns()
                try:
                    admission = worker.command("admit-at", home / "registry", args.committee,
                        home / "store", args.parent, inputs, home / "node", args.guard, i,
                        args.height, proposal.issued, proposal.expires)
                    break
                except Rejected as error:
                    if str(error) != "Outside the submission admission window.":
                        raise
                    print("Waiting for signed renewal after expiry", flush=True)
            if admission.startswith(("hold observation=Undetermined ", "reject observation=Invalid ")):
                print(admission, flush=True)
                return
            check(admission.startswith(f"ready height={args.height} "), "admission did not succeed")
            print(admission, flush=True)
            admit_ns = monotonic_ns() - fetched
            if before_vote is not None:
                # A local exercise may stagger launches after all checks.
                # Time spent waiting here is not admission or peer work.
                before_vote(args)
            vote(args, worker, inputs, admission, fetched - start, admit_ns)


def main(*, before_vote=None):
    parser = argparse.ArgumentParser(description=__doc__)
    context_args(parser)
    parser.add_argument("id", type=int, choices=range(4))
    parser.add_argument("guard", type=Path)
    parser.add_argument("--slot", type=int, choices=(1, 2), default=1)
    parser.add_argument("--timeout", type=float, default=3.0)
    parser.add_argument("--gather-ms", type=int, help="wait this many ms from entry before proposing")
    parser.add_argument("--measure", action="store_true", help="record per-link timing observations")
    if before_vote is not None:
        parser.add_argument("--trace-retries", action="store_true", help="sample local replay diagnostics")
    parser.add_argument("--delay-ms", type=Path, help="test only, JSON delays by destination ID")
    parser.add_argument("--export", action="store_true", help="export verified public bundle after committing")
    parser.add_argument("--fd", type=int)
    parser.add_argument("--peer-fd", type=int)
    args = parser.parse_args()
    try:
        gather_ns(args.timeout, args.gather_ms)
    except ValueError as error:
        parser.error(str(error))

    def shutdown(*_):
        raise SystemExit(0)
    signal.signal(signal.SIGTERM, shutdown)
    run(args, before_vote=before_vote)


if __name__ == "__main__":
    main()
