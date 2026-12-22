"""Recover a funded prevote lost after reservation and before its first broadcast."""

from hashlib import sha256
import json
from pathlib import Path
from select import select
import signal
import socket
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns

from dispatch import check, crypt, read, store
import follow
from live import KEYS
from peer import PREVOTE, QC_SIZE, ROUND, proposal_scope, u64
from resend_report import analyze
from restart_station import RestartSchedule
import routed
import stale


def refused(node, guard, dest):
    """Require the admitted alternative to fail specifically at the occupied step."""
    check(not dest.exists(), "expected a new output for the competing vote")
    attempt = subprocess.run([KEYS, "series-vote", node, guard, "1", "prevote",
                              node / "candidate-2.target", "-", dest], capture_output=True, timeout=10)
    check(attempt.returncode != 0 and b"conflicting vote" in attempt.stderr and not dest.exists(),
          "competing prevote was not refused by the reservation")


def first_frame(home, committee, share):
    """Reconstruct the deterministic envelope and compare its digest with both links."""
    node = home / "node"
    targets = {k: read(node / f"candidate-{k}.target", 4096) for k in (1, 2)}
    check(len(share) == 65 and share[0] == 3, "expected voter 3's signed share")
    key = home / "registry/3.pub"
    crypt("verify", key, ROUND + u64(1) + b"\x00" + targets[1], share[1:])
    scope = proposal_scope(committee, 2, read(node / "roster", 128), targets)
    body = scope + b"\x03" + u64(1) + struct.pack(">BBH", PREVOTE, 1, len(share)) + share
    signature = crypt("sign", node / "seed", body)
    crypt("verify", key, body, signature)
    return sha256(body + signature).hexdigest()


class Resend(RestartSchedule):
    expected = dict(id=3, height=2, round=1, step="prevote", candidate=1,
                    locked_round=None, locked_candidate=None)
    # A second Lean admission runs while 1 and 2 keep their original timers.
    timeout = 120
    after_one = False
    restart_schema = "vertra-station-resend-v1"

    def station(self, stack, i, height, args, sockets):
        staged, inherited = super().station(stack, i, height, args, sockets)
        if i in (1, 2, 3):
            staged[staged.index("--timeout") + 1] = str(self.timeout)
        if i == self.receiver and not hasattr(self, "gate"):
            controller, voter = socket.socketpair()
            self.gate = stack.enter_context(controller)
            inherited.append(stack.enter_context(voter))
            staged.extend(["--reservation-fd", str(voter.fileno())])
            if self.after_one:
                staged.append("--after-one")
                return staged, inherited
            # A heartbeat attempted while the proposal is in flight must not
            # be delivered by the dying process. The retry uses normal delays.
            path = self.local / "interrupt-delays.json"
            store(path, json.dumps([0, 10000, 10000, 0]).encode(), immutable=True)
            staged[staged.index("--delay-ms") + 1] = path
        return staged, inherited

    def before_stop(self, rows):
        check(rows[0]["event"] == "context" and not any(
            e["event"] in ("prevote", "precommit", "decide") or
            (e["event"] == "send" and e["phases"]) for e in rows), "premature ballot")
        for j in (1, 2):
            self.block(j, [0, self.receiver])

    def interrupt(self, launch, forward):
        i = self.receiver
        routed.wait_for(self.children, lambda: bool(select([self.gate], [], [], 0)[0]), 15)
        with self.gate as control:
            control.settimeout(5)
            self.share = control.recv(65, socket.MSG_WAITALL)
            check(len(self.share) == 65 and self.share[0] == i, "lost reservation evidence")
            captured = self.capture()
            rows = routed.events(self.local, 2)
            self.before_stop(rows)
            control.sendall(b"K")
            check(captured[0].wait(timeout=20) == 0 and control.recv(1) == b"",
                  "station did not confirm the peer interruption")
        interrupted = self.local / "interrupted-2.jsonl"
        check(not interrupted.exists(), "interrupted trace already present")
        (self.local / "events-2.jsonl").rename(interrupted)
        check(self.snapshot() == self.original, "interruption changed the prevote")
        print("Stopped peer 3 after the first durable prevote. Reopening the original station.")
        self.readmit(captured, launch, forward)
        node = self.local / "node"
        refused(node, self.guard(i), self.local / "conflicting.share")
        check(self.snapshot() == self.original, "vote refusal changed the reservation")
        self.restart.update(schema=self.restart_schema, interrupted_pid=rows[0]["pid"],
                            peer_signal=int(signal.SIGKILL), cursor=self.expected,
                            reserved_digest=sha256(self.share).hexdigest(),
                            conflict_refused=True, unchanged_reservation=True)
        print("Same guarded prevote after readmission. The other admitted slot was refused.")

    def begin(self, height, children, *, launch, forward):
        self.admitted(height, children)
        self.probe = stale.probe(self.root, self.pin, self.prior)
        start = monotonic_ns()
        for i in (1, 2, 3):
            self.block(i, [j for j in range(4) if j != i])
            self.release(i)
        # Each peer must time out independently. Keep the proposer isolated
        # until it has actually chosen its payment in the next round.
        def ready():
            return all(any(e["round"] == 1 and e["event"] == ("prevote" if i == 1 else "enter")
                           for e in routed.events(self.home[i], 2)) for i in (1, 2, 3))
        routed.wait_for(children, ready, self.timeout + 20)
        self.connect_first()
        self.interrupt(launch, forward)
        self.reconnect()
        return start, "from isolated release through prevote recovery"

    def connect_first(self):
        self.block(2, [0, 3])
        self.block(3, [0, 2])
        self.block(1, [0])

    def reconnect(self):
        for i in (1, 2, 3):
            self.block(i, [0])
        self.release(3)

    def compare(self, output, second):
        qc = read(self.local / "node/decision-2/prevote.qc", QC_SIZE)
        check(qc[-65:] == self.share, "published prevote differs from the interrupted share")
        self.restart.update(prevote_qc=sha256(qc).hexdigest(),
                            broadcast_frame=first_frame(self.local, self.pin, self.share))
        super().compare(output, second)

    def report(self, output, second):
        report = analyze(output, self.pin, self.first["checkpoint"], second["checkpoint"])
        follow.write(output / "resend.json", report)
        print("The reserved share matched both first deliveries, the final quorum and both offline reads.")


def exercise(*args):
    follow.exercise(*args, successor=Resend)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-resend-") as folder:
        routed.check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None,
                     exercise=exercise)
