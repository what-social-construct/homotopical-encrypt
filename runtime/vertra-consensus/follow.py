"""Carry the funded round-six decision into a second routed payment on loopback."""

import json
import os
from pathlib import Path
from select import select
import socket
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns

from dispatch import Context, check, read, store
from entry_journal import audit
from follow_report import analyze
from funded_entry import signer_snapshot
from history import validate
from live import IDS, Validator
import observation
from peer import MAX_LOG
import routed
import routed_recovery
from shared import observe_one
import stale
from test_cluster import PeerHarness


def write(path, record):
    store(path, (json.dumps(record, indent=2) + "\n").encode(), immutable=True)


class Launches(PeerHarness):
    """Release a real station after admission. Only the peers drive live clocks."""

    def __init__(self, root, pin, *, prior=None):
        super().__init__()
        self.root, self.pin, self.prior = root, pin, prior
        self.home = [root / f"v{i}" for i in IDS]
        self.gates, self.pids = {}, {}

    def guard(self, i):
        return self.root / f"guard-{i}"

    def trace(self, i):
        return self.home[i] / "events-1.jsonl"

    def current_pid(self, i):
        return self.pids[i]

    def diagnostic(self, i):
        path = self.home[i] / f"station-{self.height}.log"
        with path.open("rb") as log:
            log.seek(max(0, os.fstat(log.fileno()).st_size - 2048))
            return f"v{i}: " + log.read().decode(errors="replace")

    def station(self, stack, i, height, args, sockets):
        check(height == (1 if self.prior is None else 2) and i not in self.gates,
              "unexpected staged station")
        check(not (self.home[i] / f"events-{height}.jsonl").exists(), "expected a fresh peer log")
        control, child = socket.socketpair()
        self.gates[i] = stack.enter_context(control)
        stack.enter_context(child)
        staged = [routed.HERE / "follow_station.py", str(child.fileno()), *args[1:]]
        if height == 1:
            # The old lock would propose slot one without the newer evidence.
            staged[staged.index("--slot") + 1] = "1"
            staged[staged.index("--timeout") + 1] = "9"
            staged.extend(["--gather-ms", "3500"])
        return staged, [*sockets, child]

    def release(self, i):
        check(i in self.gates, "duplicate peer launch")
        with self.gates.pop(i) as control:
            control.sendall(b"G")

    def check_running(self):
        routed.wait_for(self.children, lambda: True)

    def start(self, i, delays=None, *, slot=1, timeout=9, gather_ms=3500):
        check((timeout, gather_ms) == (9, 3500), "wrong shared timer settings")
        store(self.home[i] / "delays.json", json.dumps(delays).encode())
        self.release(i)
        routed.wait_for(self.children, lambda: bool(self.events(i)), seconds=30)
        self.pids[i] = self.events(i)[0]["pid"]

    def stop(self, i):
        # settle owns the processes. Leave each decision relay online until
        # all stores commit and the first station finishes its checked export.
        self.check_running()
        check(self.decision(i).is_dir(), "station has no decision to relay")

    def admitted(self, height, children):
        self.children = children
        self.height = height
        # PeerHarness.wait shows one diagnostic per running station on timeout.
        self.running = {i: children[self.home[i] / f"station-{height}.log"] for i in IDS}
        check(set(self.gates) == set(IDS), "missing station gate")
        controls = list(self.gates.values())
        routed.wait_for(children, lambda: len(select(controls, [], [], 0)[0]) == len(controls))
        check(all(control.recv(1) == b"R" for control in controls), "station exited during admission")

    def begin(self, height, children, *, launch, forward):
        self.admitted(height, children)
        if height == 1:
            start = monotonic_ns()
            self.shared_after_partition(None, expired=True)
            return start, "from staged launch through rejoin"
        self.probe = stale.probe(self.root, self.pin, self.prior)
        print("Rejected both old reports, the old vote frame and the rewrapped vote. Accepted two current frames.")
        start = monotonic_ns()
        for i in (1, 2, 3):
            self.release(i)
        return start, "from release of three admitted peers"


def identity(root):
    """The guard token changes with the vote, but its directory must stay put."""
    result = []
    for i in IDS:
        home = root / f"v{i}"
        files = [home / "node", home / "node/seed", root / f"guard-{i}"]
        check(all(not path.is_symlink() for path in files), "unexpected signer link")
        result.append(tuple((s.st_dev, s.st_ino) for s in map(Path.stat, files)))
    check(len({row[2] for row in result}) == 4, "guard directories are not distinct")
    return result


def exercise(root, wallet, setup, output, pin, public, servers, receivers, peers, *,
             successor=None, rotate=None):
    original = identity(root)
    first = routed.settle(root, pin, "genesis", 1, 2, public, receivers, peers,
                          schedule=Launches(root, pin))
    validate(first, 1, expected_round=6)
    routed.report(root, output, pin, 1, "genesis", first)
    continue_payment(root, wallet, setup, output, pin, first, servers, receivers, peers, original,
                     successor, rotate=rotate)


def record_successor(root, output, pin, parent, second):
    # A later valid payment cannot demonstrate the round-one timing claim.
    # Retain the raw observations even if the requested round was missed.
    interrupted = root / "v3/interrupted-2.jsonl"
    if interrupted.exists():
        store(output / "v3" / interrupted.name, read(interrupted, MAX_LOG), immutable=True)
    routed.report(root, output, pin, 2, parent, second)
    check(second["round"] == "1",
          f"Height two decided in round {second['round']}. The exercise requires round one. "
          "Inspect summary-2.json and the peer logs before retrying with fresh signers.")
    validate(second, 2, expected_round=1)


def continue_payment(root, wallet, setup, output, pin, first, servers, receivers, peers, original,
                     successor, *, rotate=None):
    timing = observe_one(output, pin, True)
    write(output / "round-six.json", timing)
    check(timing["expiry_forced"] and timing["timeout_before_earliest_offer"]
          and timing["finish_status"] == timing["total_finish_status"] == "within_deadline",
          "unconfirmed expiry or round-six deadline")
    snapshot = signer_snapshot(root, pin, 6, stations=True)
    audit(root, output, timing, stations=True)
    captured = stale.capture(root, pin)
    prefix = routed_recovery.retain_prefix(root, pin, first, expected_round=6)
    print("Retained the independently replayed first checkpoint before preparing its successor.")
    parent = first["checkpoint"]
    with Validator() as issuer:
        public = routed.prepare_second(root, setup, pin, first, issuer)
        observation.sign(root / "source", Context(pin, 2, parent), public)
        change = rotate(root, pin, first, public, receivers) if rotate is not None else None
        routed.inspect_validators(root, pin, 2, issuer)
    check(identity(root) == original and signer_snapshot(root, pin, 6, stations=True) == snapshot,
          "signers changed before the next admission")
    launches = (Launches(root, pin, prior=captured) if successor is None else
                successor(root, pin, prior=captured, first=first))
    second = routed.settle(root, pin, parent, 2, 1, public, receivers, peers, schedule=launches)
    check(identity(root) == original and not launches.gates, "replaced signers or incomplete launch")
    record_successor(root, output, pin, parent, second)
    write(output / "stale.json", launches.probe)
    if successor is not None:
        launches.compare(output, second)
    routed.restart(root / "v0", root / "guard-0", pin, parent, second, receivers["v0"], peers[0])
    routed_recovery.recover(root, output, pin, first, second, servers, wallet,
                            prefix=prefix, expected_first_round=6)
    # Historical envelopes bind the original relay path. Recheck them
    # under those public pins without reinstalling a retired identity.
    previous = change.previous(root) if change is not None else root
    routed.delivery_report(previous, output, pin, 1, "genesis", first)
    routed.delivery_report(root, output, pin, 2, parent, second,
                           retry_station=None if successor is None else launches.receiver)
    if change is not None:
        change.report(root, output, second)
        launches.report(output, second, change)
    elif successor is None:
        write(output / "follow.json", analyze(output, pin, parent, second["checkpoint"]))
    else:
        launches.report(output, second)
    print("Verified both routed payments, the original guard directories and both offline restores.")


def run(root, wallet, setup):
    routed.check(root, wallet, setup, exercise=exercise)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-follow-") as folder:
        run(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
