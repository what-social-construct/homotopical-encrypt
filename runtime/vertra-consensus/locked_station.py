"""Deliver one funded precommit, then stop and readmit its signer on loopback."""

from hashlib import sha256
import signal
import socket
import subprocess
from time import monotonic_ns

from dispatch import check, read, store
import follow
from live import KEYS, run
import peer
from precommit_links import PrecommitLinks
from recovery import stamp
from rejoin_report import expected_state
from restart_station import ACTIVE, RestartSchedule, compare_stores
import routed
import stale


class LockedStation(PrecommitLinks, RestartSchedule):
    expected = expected_state(3)
    timeout = 30

    def station(self, stack, i, height, args, sockets):
        staged, inherited = super().station(stack, i, height, args, sockets)
        filename = "precommit-links.json"
        if not hasattr(self, "links"):
            # Only the test process sees these next hops. Peers keep their
            # provisioned listener and the entire approved trust directory.
            endpoints = peer.endpoints(self.local / "trust/peers.json")
            self.setup_gates(endpoints, self.root / "frames", stack.callback, filename)
        staged.extend(["--precommit-links", self.home[i] / filename,
                       "--gather-ms", "15000" if i == 0 else "0"])
        staged[staged.index("--timeout") + 1] = str(self.timeout)
        if i == self.receiver and not hasattr(self, "control"):
            parent, child = socket.socketpair()
            self.control = stack.enter_context(parent)
            inherited.append(stack.enter_context(child))
            staged.extend(["--reservation-fd", str(child.fileno())])
        return staged, inherited

    def until(self, i, event, **fields):
        def observed():
            return [e for e in routed.events(self.home[i], 2)
                    if e["event"] == event and all(e.get(k) == v for k, v in fields.items())]
        routed.wait_for(self.children, observed, 20)
        row, = observed()
        return row

    def sent(self, i, phases):
        for j in peer.PEERS:
            if i != j:
                self.until(i, "send", peer=j, phases=phases)

    def lock_snapshot(self, node):
        lock = node / "lock-2-1-1.qc"
        check(read(lock, peer.QC_SIZE) == self.lock, "different retained prevotes")
        return tuple(stamp(path) for path in (lock, node / "decision-1/prevote.qc",
                                               node / "decision-1/precommit.qc"))

    def pending(self):
        check(not any((home / "node/decision-2").exists() for home in self.home),
              "early decision during the precommit interruption")

    def interrupt(self, launch, forward):
        initial = self.deliver(3, 1, "precommit-3")
        check(initial["before"] == [1] and initial["after"] == [1, 3] and initial["retained"]
              and not any(e["event"] == "precommit_support" for e in routed.events(self.home[2], 2)),
              "expected only voter 1 to apply the original precommit")
        self.pending()
        node, guard = self.local / "node", self.guard(3)
        lock, cache = node / "lock-2-1-1.qc", node / "valid-2.qc"
        self.lock = read(lock, peer.QC_SIZE)
        run(KEYS, "series-check", node / "roster", self.pin, 2, 1, "prevote", node / "candidate-1.target", lock)
        check(read(cache) == b"\x01" + self.lock, "different cached certificate")
        captured = self.capture()
        rows = routed.events(self.local, 2)
        self.prevote, = [e for e in rows if e["event"] == "prevote"]
        self.share = read(self.frames / "precommit-3", peer.MAX_FRAME)[-129:-64]
        check(len(self.share) == 65 and self.share[0] == 3 and
              sha256(self.share).hexdigest() == initial["ballot_digest"], "wrong precommit share")
        with self.control as channel:
            channel.settimeout(10)
            with channel.makefile("rb") as stream:
                check(stream.readline(24) == f'{rows[0]["pid"]}\n'.encode(), "wrong child peer")
                channel.sendall(b"K")
                check(captured[0].wait(timeout=20) == 0 and stream.read(1) == b"",
                      "station failed to confirm its peer exit")
        (self.local / "events-2.jsonl").rename(self.local / "interrupted-2.jsonl")
        check(self.snapshot() == self.original, "peer exit changed the lock")
        # Force the replacement to recover from the immutable justification.
        cache.unlink()
        print("Voter 1 applied the precommit. Stopped voter 3 and removed the replaceable cache.", flush=True)
        self.readmit(captured, launch, forward)
        other = self.local / "conflicting.share"
        attempt = subprocess.run([KEYS, "series-vote", node, guard, "1", "precommit",
                                  node / "candidate-2.target", lock, other], capture_output=True, timeout=10)
        check(attempt.returncode != 0 and b"conflicting vote" in attempt.stderr and not other.exists(),
              "competing precommit did not fail at the occupied step")
        self.release(3)
        retry = self.until(3, "precommit", round=1, slot=1)
        self.sent(3, ["valid", "precommit"])
        duplicate = self.deliver(3, 1, "retry")
        first = self.deliver(3, 2, "retry")
        check(duplicate["before"] == duplicate["after"] == [1, 3] and duplicate["unchanged"] is True
              and first["before"] == [2] and first["after"] == [2, 3] and first["unchanged"] is False
              and all(e["ballot_digest"] == initial["ballot_digest"] for e in (retry, duplicate, first))
              and read(self.frames / "retry")[-129:-64] == self.share, "wrong recovered support")
        check(not cache.exists() and self.snapshot() == self.original, "readmission changed lock or guard")
        self.pending()
        self.restart.update(schema="vertra-station-precommit-v1", interrupted_pid=rows[0]["pid"],
                            resumed_pid=retry["pid"], peer_signal=int(signal.SIGKILL), cursor=self.expected,
                            reserved_digest=initial["ballot_digest"], prevote_qc=sha256(self.lock).hexdigest(),
                            conflict_refused=True, cache_removed=True, unchanged_reservation=True)
        print("Same lock and precommit. Voter 1 retained two votes and voter 2 gained one.", flush=True)

    def begin(self, height, children, *, launch, forward):
        self.admitted(height, children)
        self.probe = stale.probe(self.root, self.pin, self.prior)
        start = monotonic_ns()
        for i in ACTIVE:
            self.block(i, [j for j in peer.PEERS if j != i])
            self.release(i)
        # Each signer closes round zero under its own normal timer.
        routed.wait_for(children, lambda: all(any(e["round"] == 1 and e["event"] == (
            "prevote" if i == 1 else "enter") for e in routed.events(self.home[i], 2)) for i in ACTIVE),
            self.timeout + 20)
        for i in ACTIVE:
            self.block(i, [])
        for i in ACTIVE:
            self.sent(i, ["propose", "prevote"] if i == 1 else [])
        for i in ACTIVE:
            for j in ACTIVE:
                if i != j:
                    self.deliver(i, j, f"prevote-{i}")
        for i in ACTIVE:
            phases = ["valid", "prevote", "precommit"]
            self.sent(i, ["propose", *phases] if i == 1 else phases)
        # A long admission can outlast queued TCP connections. In particular,
        # once 2 receives 1's share it can switch to relaying the decision.
        # Save each directed send now, but deliver none until after the retry.
        remaining = ((1, 3), (2, 3), (1, 2), (2, 1))
        for i, j in remaining:
            self.hold(i, j, f"precommit-{i}")
        self.interrupt(launch, forward)
        for i, j in remaining:
            self.deliver(i, j, f"precommit-{i}")
        return start, "from isolated launch through locked restart"

    def release(self, i):
        if i == 0:
            # Drain earlier sends before the late proposer's clock starts.
            self.hold(1, 0, "decide")
        super().release(i)
        if i == 0:
            self.sent(0, [])
            self.deliver(1, 0, "decide")
            for j in peer.PEERS:
                self.sent(j, ["decide"])

    def compare(self, output, second):
        records = compare_stores(self.root, self.pin, self.first, second, interrupted_prevote=self.prevote)
        node = self.local / "node"
        check(read(node / "decision-2/prevote.qc") == self.lock and
              read(node / "decision-2/precommit.qc")[-65:] == self.share,
              "published decision differs from interrupted precommit")
        follow.write(output / "reservations.json", records)
        follow.write(output / "restart.json", self.restart)
        evidence = output / "locked"
        for slot in (1, 2):
            name = f"candidate-{slot}.target"
            store(evidence / f"1-{name}", self.prior.targets[slot-1], immutable=True)
            store(evidence / f"2-{name}", read(node / name, 4096), immutable=True)
        for height in (1, 2):
            for phase in peer.PHASES:
                store(evidence / f"{height}-{phase}.qc", read(node / f"decision-{height}/{phase}.qc"),
                      immutable=True)
        store(evidence / "lock.qc", self.lock, immutable=True)
        for path in self.frames.iterdir():
            store(evidence / "frames" / path.name, read(path, peer.MAX_FRAME), immutable=True)

    def report(self, output, second, change):
        from funded_precommit_report import analyze
        record = analyze(output, self.pin, self.first["checkpoint"], second["checkpoint"],
                         change.before_backup, change.after_backup, change.before_configuration,
                         change.approval_sha256)
        follow.write(output / "funded-precommit.json", record)
        print("Verified the controller restarts, signed precommit recovery and both offline reads.")
