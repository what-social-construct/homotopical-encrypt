"""Loopback station restart test. Keep the signed inbox and signer in place."""

from hashlib import sha256
import json
from select import select
import signal
import socket
from time import monotonic_ns

from dispatch import Context, Route, SIZE, check, read
import follow
from live import KEYS, run
from peer import CERT, MAX_FRAME, MAX_LOG, PEERS, PHASES, QC_SIZE, endpoints, proposal_scope, u64
from rejoin_report import ACTIVE, analyze, ballot_hashes, expected_state, messages, record
from routed_recovery import checked_pair
from recovery import retained, stamp
import routed
import stale


def status(home, guard, pin):
    node = home / "node"
    return json.loads(run(KEYS, "series-status", node, guard, pin, node / "roster",
                          node / "candidate-1.target", node / "candidate-2.target"))


def compare_stores(root, pin, first, second, *, interrupted_prevote=None):
    """Check the original private stores before shutdown. Emit only public evidence."""

    comparison, pairs = [], []
    for i in PEERS:
        home = root / f"v{i}"
        ledger, node = home / "store", home / "node"
        tip = read(ledger / "public-history", 32).hex()
        check(tip == second["history"], "different ledger tip")
        certificates = []
        for row in (first, second):
            for field in ("history", "checkpoint"):
                key = row[field]
                check(sha256(read(ledger / "objects" / key, MAX_LOG)).hexdigest() == key,
                      "missing or damaged ledger record")
            raw = checked_pair(ledger / (row["history"] + ".rounds"), int(row["round"]))
            certificates.append(sha256(raw).hexdigest())
        check(not pairs or pairs == certificates, "stations published different certificates")
        pairs = certificates
        decision = node / "decision-2"
        check(read(decision / "slot") == b"1", "wrong decision slot")
        targets = {k: read(node / f"candidate-{k}.target") for k in (1, 2)}
        scope = sha256(proposal_scope(pin, 2, read(node / "roster", 128), targets)).hexdigest()
        qcs = []
        for index, phase in enumerate(PHASES):
            path = decision / f"{phase}.qc"
            qc = read(path, QC_SIZE)
            header = CERT + u64(1) + bytes([index])
            check(len(qc) == QC_SIZE and qc.startswith(header) and tuple(qc[len(header)::65]) == ACTIVE,
                  "wrong certificate phase or signers")
            run(KEYS, "series-check", node / "roster", pin, 2, 1, phase, node / "candidate-1.target", path)
            qcs.append(qc)
        # The detached record frames the prevote and appends the precommit.
        check(raw == b"".join(bytes([1, b]) for b in qcs[0]) + b"\x00" + qcs[1],
              "decision and archived pair differ")
        check(scope == record(home / "receipt-2.json")["scope"], "wrong admitted targets")
        if i not in ACTIVE:
            continue
        state = status(home, root / f"guard-{i}", pin)
        check(state == expected_state(i), "different guarded reservation")
        check(read(node / "lock-2-1-1.qc", QC_SIZE) == qcs[0], "different retained lock")
        start = len(header) + 65 * ACTIVE.index(i)
        shares = [sha256(qc[start:start+65]).hexdigest() for qc in qcs]
        events = messages(root, i)
        if i == 3 and interrupted_prevote is not None:
            # Only the locked precommit is emitted by the second process.
            events.insert(0, interrupted_prevote)
        check(ballot_hashes(events) == shares, "certificate differs from emitted votes")
        comparison.append(dict(status=state, ballots=shares, scope=scope, history=tip))
    return dict(schema="vertra-reservations-v1", committee=pin, active=comparison,
                certificate_pair_sha256=pairs, checkpoint=second["checkpoint"])


def send_frame(address, data):
    check(0 < len(data) <= MAX_FRAME, "invalid test frame")
    with socket.create_connection(address, timeout=3) as link:
        link.sendall(len(data).to_bytes(4, "big") + data)
        link.shutdown(socket.SHUT_WR)
        check(link.recv(1) == b"", "unexpected reply on a one-way link")


def admission(log):
    received = [line for line in log.read_text().splitlines() if line.startswith("ready height=2 ")]
    check(len(received) == 1, "expected one successful admission")
    return received[0]


class RestartSchedule(follow.Launches):
    """Preserve the same signer, queued payment and parent across a station retry."""

    receiver = 3
    expected = dict(id=3, height=2, round=None, step="idle", candidate=None,
                    locked_round=None, locked_candidate=None)

    def __init__(self, root, pin, *, prior, first):
        super().__init__(root, pin, prior=prior)
        self.first = first
        self.context = Context(pin, 2, first["checkpoint"])
        self.local = self.home[self.receiver]
        self.inbox = Route(self.local, self.context).queued(self.receiver)
        self.backup = Route(root / "backup", self.context).queued(self.receiver)
        self.attempts = self.backup.with_suffix(".attempts")

    def snapshot(self):
        i = self.receiver
        home, guard = self.local, self.guard(i)
        node, ledger = home / "node", home / "store"
        check(status(home, guard, self.pin) == self.expected, "unexpected guarded reservation")
        check(not (node / "decision-2").exists() and not (home / "receipt-2.json").exists(),
              "unexpected successor evidence")
        lock = self.lock_snapshot(node)
        check(read(ledger / "public-history").hex() == self.first["history"], "moved parent tip")
        check(read(self.inbox, SIZE) == read(self.backup, SIZE), "different queued submission")
        # Lean republishes these three public files on successful admission.
        targets = tuple(read(node / key) for key in ("roster", "candidate-1.target", "candidate-2.target"))
        stamps = tuple(stamp(p) for p in (self.inbox, node / "series.state", guard / "series.guard",
                                          ledger / "public-history"))
        return targets, stamps, retained(ledger, [self.first]), follow.identity(self.root), lock

    def lock_snapshot(self, node):
        check(not (node / "valid-2.qc").exists(), "unexpected successor evidence")

    def capture(self):
        initial = self.local / "station-2.log"
        child = self.children.pop(initial)
        ready = admission(initial)
        self.original = self.snapshot()
        before = read(self.attempts)
        message = sha256(read(self.inbox, SIZE)).digest()
        check(len(before) == 64 and before[32:] == message, "wrong first forward")
        return child, ready, before, message

    def readmit(self, captured, launch, forward):
        child, ready, before, message = captured
        i = self.receiver
        check(self.snapshot() == self.original and read(self.attempts) == before,
              "station stop changed admission or retry history")
        retry = launch(i, retry=True)
        replacement = self.children[retry]
        check(replacement.pid != child.pid, "expected a new process")
        routed.wait_for(self.children, lambda: "Accepting payment" in retry.read_text(), 90)
        forward(i)
        control = self.gates[i]
        routed.wait_for(self.children, lambda: bool(select([control], [], [], 0)[0]))
        check(control.recv(1) == b"R" and admission(retry) == ready, "different admission after restart")
        check(not (self.local / "events-2.jsonl").exists() and self.snapshot() == self.original,
              "readmission changed the reservation, inbox or parent")
        check(read(self.attempts) == before + message, "retry did not extend the original attempt log")
        self.restart = dict(committee=self.pin, receiver=i, height=2,
            parent=self.first["checkpoint"], prior_history=self.first["history"], admission=ready,
            first_pid=child.pid, restart_pid=replacement.pid,
            submission_sha256=message.hex(), attempts=[1, 2], unchanged_inbox=True, unchanged_guard=True,
            unchanged_parent=True, unchanged_targets=True)

    def release(self, i):
        # A reserved listener may still have a kernel backlog from height
        # one. Keep all current traffic off the late link until the decision.
        if i == 0:
            for active in (1, 2, 3):
                self.block(active, [])
        super().release(i)

    def compare(self, output, second):
        follow.write(output / "restart.json", self.restart)
        follow.write(output / "reservations.json", compare_stores(self.root, self.pin, self.first, second))


class Restarted(RestartSchedule):
    def station(self, stack, i, height, args, sockets):
        staged, inherited = super().station(stack, i, height, args, sockets)
        # Let 2 report first, then bring 1 online while 3 still waits in zero.
        staged[staged.index("--timeout") + 1] = str((3, 3, 8, 25)[i])
        if i == self.receiver:
            staged.append("--trace-retries")
        return staged, inherited

    def interrupt(self, launch, forward):
        captured = self.capture()
        i, child = self.receiver, captured[0]
        check(not (self.local / "events-2.jsonl").exists(), "peer already launched")
        child.kill()
        check(child.wait(timeout=10) == -signal.SIGKILL, "unexpected station exit")
        self.gates.pop(i).close()
        self.readmit(captured, launch, forward)
        self.restart.update(schema="vertra-station-restart-v1", exit_signal=int(signal.SIGKILL),
                            idle_before_launch=True)
        print("Station 3 stopped after admission. Rechecked the original inbox under the same guard.")

    def wait_for_event(self, name, *, count=1, **fields):
        def enough():
            return sum(e["event"] == name and all(e.get(k) == v for k, v in fields.items())
                       for e in routed.events(self.local, 2)) >= count
        routed.wait_for(self.children, enough, seconds=30)

    def begin(self, height, children, *, launch, forward):
        self.admitted(height, children)
        self.interrupt(launch, forward)
        self.probe = stale.probe(self.root, self.pin, self.prior)
        address = endpoints(self.local / "trust/peers.json")[self.receiver]
        for active in (1, 2, 3):
            self.block(active, [0])
        start = monotonic_ns()
        self.release(3)
        self.wait_for_event("send", peer=2, round=0)
        self.release(2)
        self.wait_for_event("ahead", peer=2, reported_round=1)
        for frame in (*self.prior.reports, self.prior.vote_frame):
            send_frame(address, frame)
            self.wait_for_event("discard", frame=sha256(frame).hexdigest(), reason="scope")
        # Wait for an actual periodic retransmission rather than manufacturing
        # a current announcement. The digest must be that of the original send.
        seen = routed.events(self.local, 2)
        high, = [e for e in seen if e["event"] == "ahead"]
        self.wait_for_event("repeat", count=1 + sum(e["event"] == "repeat" for e in seen),
                            peer=2, reported_round=1, frame=high["frame"])
        check(self.snapshot() == self.original, "stale or repeated packet advanced the signer")
        self.release(1)
        self.wait_for_event("accept", peer=1, round=0, phases=[])
        check(self.snapshot() == self.original, "ordinary heartbeat advanced the signer")
        self.wait_for_event("catchup", next_round=1)
        print("Station 3 stayed idle through old packets, retry and heartbeat. Two current senders enabled round 1.")
        return start, "from restarted peer release"

    def report(self, output, second):
        follow.write(output / "rejoin.json", analyze(output, self.pin, self.first["checkpoint"], second["checkpoint"]))
