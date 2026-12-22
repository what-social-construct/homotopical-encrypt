"""Run one Vertra validator through a single proposed height on its own host."""

import argparse
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Thread
from time import monotonic_ns, sleep, time

from dispatch import SIZE, check, configured, context_args, read, store
from validator import LocalValidator, Validator, WindowExpired, station_lock
import objects
from network import parse_endpoint
from peer import check_reservation_gate, delays, digest, endpoints, gather_ns, proposal_scope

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


def export_bundle(home, args, local, checkpoint, report):
    dest = home / f"bundle-{args.height}"
    with TemporaryDirectory(dir=home) as directory:
        stage = Path(directory) / "bundle"
        check(local.export(checkpoint, stage) == report, "export differs from the committed result")
        if dest.exists():
            for item in stage.iterdir():
                check(item.read_bytes() == (dest / item.name).read_bytes(), "conflicting prior export")
        else:
            stage.rename(dest)
    store(home / f"exported-{args.height}", checkpoint.encode())


def vote(args, local, inputs, admission, intake_ns, admit_ns, report=None, *, reservation_fd=None):
    home, height, i = args.home, args.height, args.id
    node = home / "node"
    decision = local.decision
    events = home / f"events-{height}.jsonl"
    links = getattr(args, "precommit_links", None)
    cmd = [sys.executable, "-B", HERE / "peer.py", node, args.guard, home / "registry",
           args.committee, str(i), str(height), links or home / "trust" / "peers.json",
           "--slot", str(args.slot), "--timeout", str(args.timeout), "--events", events]
    if links is not None:
        cmd.append("--trace-precommits")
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
    if links is not None:
        cmd[2:3] = [HERE / "follow_station.py", "locked", inputs]
    elif reservation_fd is not None:
        # Keep the test entry point separate. Station-owned scratch is
        # removed even if the peer dies before clearing the signed share.
        mode = "handoff" if getattr(args, "after_one", False) else "voter"
        cmd[2:3] = [HERE / "follow_station.py", mode, str(reservation_fd), inputs]
        fds += (reservation_fd,)
    peer = subprocess.Popen(cmd, pass_fds=fds)
    try:
        for fd in fds:
            os.close(fd)
        if reservation_fd is not None:
            if links is not None:
                # Delivery is controlled outside the peer. Only the parent
                # station can interrupt its own still-running child.
                with socket.socket(fileno=reservation_fd) as control:
                    control.settimeout(args.timeout + 60)
                    control.sendall(str(peer.pid).encode("ascii") + b"\n")
                    check(control.recv(1) == b"K" and peer.poll() is None and
                          (node / "lock-2-1-1.qc").is_file() and not decision.exists(),
                          "expected interruption under a retained lock")
                    peer.kill()
            check(peer.wait() == -signal.SIGKILL and not decision.exists(),
                  "expected a killed peer before decision")
            return
        while not decision.exists():
            check(peer.poll() is None, "peer exited without a decision")
            sleep(0.05)
        start = monotonic_ns()
        resumed = report is not None
        if not resumed:
            report = local.commit(inputs)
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
            export_bundle(home, args, local, result["checkpoint"], report)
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
    reservation_fd = getattr(args, "reservation_fd", None)
    links = getattr(args, "precommit_links", None)
    if links is not None:
        check(before_vote is not None and args.measure and args.height == 2 and args.peer_fd is not None
              and not args.after_one and endpoints(links)[args.id] ==
              endpoints(args.home / "trust/peers.json")[args.id], "expected staged local precommit links")
    check(not getattr(args, "after_one", False) or reservation_fd is not None,
          "one delivery requires a staged interruption")
    if reservation_fd is not None:
        check(before_vote is not None and reservation_fd != args.fd, "expected a staged station")
        check_reservation_gate(args, reservation_fd, args.peer_fd)
    route = configured(args)
    home, i = args.home, args.id
    remote = sources(home, args.allow_remote)
    endpoints(home / "trust" / "peers.json", args.allow_remote)
    delays(args.delay_ms)
    # One owner of the local inbox, signer and peer at a time. Rust separately
    # serializes and authenticates the signer and its disjoint guard.
    with station_lock(home):
        decision = home / "node" / f"decision-{args.height}"
        check(reservation_fd is None or not decision.exists(), "cannot gate a published decision")
        with route.listener(f"v{i}", args.fd) as listener, Validator() as worker, \
                TemporaryDirectory(dir=home) as directory:
            inputs = Path(directory)
            local = LocalValidator(worker, home, args.guard, args.committee, i, args.height, args.parent)
            Thread(target=receive_queue, args=(route, i, listener), daemon=True).start()
            print("Accepting payment references", flush=True)
            prior = local.resume()
            if prior is not None:
                return vote(args, local, inputs, "recovered", None, None, prior)
            start = monotonic_ns()
            while True:
                proposal = obtain(route, i, remote, inputs)
                fetched = monotonic_ns()
                try:
                    admission = local.admit(inputs, proposal.issued, proposal.expires)
                    break
                except WindowExpired:
                    print("Waiting for signed renewal after expiry", flush=True)
            print(admission.text, flush=True)
            if not admission.ready:
                return
            admit_ns = monotonic_ns() - fetched
            if before_vote is not None:
                # A local exercise may stagger launches after all checks.
                # Time spent waiting here is not admission or peer work.
                before_vote(args)
            vote(args, local, inputs, admission.text, fetched - start, admit_ns,
                 reservation_fd=reservation_fd)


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
        parser.add_argument("--precommit-links", type=Path, help="staged loopback delivery ports")
        parser.add_argument("--trace-retries", action="store_true", help="sample local replay diagnostics")
        parser.add_argument("--reservation-fd", type=int, help="private test interruption socket")
        parser.add_argument("--after-one", action="store_true", help="interrupt after sending to voter one")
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
