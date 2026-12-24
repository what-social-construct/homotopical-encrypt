"""Interrupt a locked precommit after one recipient, using guarded local signers.

Each peer runs its ordinary TCP loop. The controller forwards selected signed
frames between loopback sockets and waits for verified application before
opening the next link. No peer can reach another around the controller.
"""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from time import monotonic, sleep

from dispatch import check, store
import peer
import stale
from precommit_links import PrecommitLinks
from synthetic import PIN, admit_second_height, first_height, keys
from test_cluster import HERE, KEYS, PeerHarness


ACTIVE = (1, 2, 3)


class Precommit(PrecommitLinks, PeerHarness):
    height = 2

    def guard(self, i):
        return self.root / f"guard-{i}"

    def setup_links(self, participants=peer.PEERS):
        self.bind_peers(self.root, PIN.hex(), homes=[self.root / f"v{i}" for i in peer.PEERS])
        self.setup_gates([s.getsockname() for s in self.sockets], self.output / "frames",
                         self.addCleanup, "endpoints.json")
        for i in participants:
            keys("series-timeout", self.home[i] / "node", self.guard(i), 2, 0)

    def launch(self, i):
        self.start(i, [0]*4, slot=1, timeout=120, gather_ms=0, trace_precommits=True)
        self.wait([i], "send", 1)

    def until(self, i, event, *, count=1, **fields):
        deadline = monotonic() + 20
        while monotonic() < deadline:
            self.check_running()
            seen = 0
            for e in self.events(i):
                if (e["event"] == event and e["pid"] == self.current_pid(i) and
                        all(e.get(k) == v for k, v in fields.items())):
                    seen += 1
                    if seen == count:
                        return e
            sleep(0.01)
        self.fail(f"missing {event} at {i}: {fields}\n{self.diagnostic(i)}")

    def snapshot(self):
        node = self.home[3] / "node"
        paths = [self.guard(3) / "series.guard", node / "series.state", node / "lock-2-1-1.qc",
                 node / "roster", *(node / f"candidate-{i}.target" for i in (1, 2)),
                 *(node / "decision-1" / f"{phase}.qc" for phase in peer.PHASES)]
        return {p: (p.stat().st_dev, p.stat().st_ino, p.read_bytes()) for p in paths}

    def status(self, i):
        node = self.home[i] / "node"
        result = subprocess.check_output([KEYS, "series-status", node, self.guard(i), self.pin,
                                          node / "roster", node / "candidate-1.target",
                                          node / "candidate-2.target"], timeout=10)
        return json.loads(result)

    def check_lock(self):
        home, guard = self.home[3], self.guard(3)
        node = home / "node"
        lock = node / "lock-2-1-1.qc"
        qc = lock.read_bytes()
        self.assertEqual((node / "valid-2.qc").read_bytes(), b"\x01" + qc)
        keys("series-check", node / "roster", self.pin, 2, 1, "prevote", node / "candidate-1.target", lock)
        store(self.output / "lock.qc", qc, immutable=True)
        before = self.snapshot()
        self.assertEqual(self.status(3), dict(id=3, height=2, round=1, step="precommit",
                                             candidate=1, locked_round=1, locked_candidate=1))
        # Repeat admission against the original parent and both staged alternatives.
        staged = self.root / "staged"
        staged.mkdir()
        for i in (1, 2):
            name = f"candidate-{i}.target"
            (staged / name).write_bytes((node / name).read_bytes())
        keys("series-advance", node, guard, node / "decision-1/prevote.qc",
             node / "decision-1/precommit.qc", self.root / "chosen.target", staged, 3)
        other = self.root / "conflict"
        attempt = subprocess.run([KEYS, "series-vote", node, guard, "1", "precommit",
                                  node / "candidate-2.target", lock, other], capture_output=True, timeout=10)
        self.assertNotEqual(attempt.returncode, 0)
        self.assertIn(b"conflicting vote", attempt.stderr)
        self.assertFalse(other.exists())
        self.assertEqual(self.snapshot(), before)

        # Discard the replaceable cache. Neither an absent lock nor a
        # corrupted copy may release anything. Return the original inode.
        (node / "valid-2.qc").unlink()
        saved = self.root / "saved-lock"
        lock.rename(saved)
        try:
            for invalid in (False, True):
                if invalid:
                    lock.write_bytes(qc[:-1] + bytes([qc[-1] ^ 1]))
                log = self.root / f"refused-{int(invalid)}.jsonl"
                child = subprocess.run([sys.executable, "-B", HERE / "peer.py", node, guard,
                                        home / "registry", self.pin, "3", "2", home / "endpoints.json",
                                        "--measure", "--events", log], timeout=15, capture_output=True)
                self.assertNotEqual(child.returncode, 0)
                reason = b"invalid" if invalid else b"missing"
                self.assertIn(reason + b" retained lock certificate", child.stderr)
                self.assertTrue(all(json.loads(row)["event"] == "context"
                                    for row in log.read_bytes().splitlines()))
        finally:
            saved.replace(lock)
        self.assertEqual(self.snapshot(), before)
        return before

    def stop_after_one_delivery(self):
        first = self.deliver(3, 1, "precommit-3")
        self.assertEqual((first["before"], first["after"]), ([1], [1, 3]))
        self.assertFalse(any(e["event"] == "precommit_support" for e in self.events(2)))
        self.assertFalse(any(self.decision(i).exists() for i in peer.PEERS))
        original = self.running.pop(3)
        original.kill()
        self.assertEqual(original.wait(timeout=10), -signal.SIGKILL)
        archived = self.home[3] / "interrupted.jsonl"
        self.trace(3).rename(archived)
        store(self.output / "interrupted.jsonl", archived.read_bytes(), immutable=True)
        return original.pid, first, self.check_lock()

    def interrupt(self):
        original_pid, first, before = self.stop_after_one_delivery()
        self.launch(3)
        self.assertNotEqual(original_pid, self.current_pid(3))
        self.assertEqual(self.snapshot(), before)
        self.assertFalse((self.home[3] / "node/valid-2.qc").exists())
        repeat = self.deliver(3, 1, "retry")
        fresh = self.deliver(3, 2, "retry")
        self.assertEqual((repeat["before"], repeat["after"], repeat["unchanged"]), ([1, 3], [1, 3], True))
        self.assertEqual((fresh["before"], fresh["after"], fresh["unchanged"]), ([2], [2, 3], False))
        self.assertEqual({e["ballot_digest"] for e in (first, repeat, fresh)}, {first["ballot_digest"]})
        self.assertFalse(any(self.decision(i).exists() for i in peer.PEERS))
        self.assertEqual(self.snapshot(), before)
        record = dict(interrupted_pid=original_pid, resumed_pid=self.current_pid(3), signal=int(signal.SIGKILL),
                      cursor=self.status(3), cache_removed=True, unchanged_reservation=True,
                      conflict_refused=True, missing_lock_refused=True, corrupt_lock_refused=True)
        store(self.output / "restart.json", json.dumps(record).encode(), immutable=True)

    def enroll(self, root, output, participants=peer.PEERS):
        self.root, self.output = root, output
        first_height(root)
        admit_second_height(root)
        self.setup_links(participants)
        roster = (self.home[0] / "node/roster").read_bytes()
        pin = peer.digest(roster).hex()
        print("Enrolled synthetic roster SHA-256", pin, flush=True)
        store(output / "roster", roster, immutable=True)
        return roster, pin

    def exercise(self, root, output):
        roster, pin = self.enroll(root, output)
        for i in ACTIVE:
            self.launch(i)
        for i in ACTIVE:
            for j in ACTIVE:
                if i != j:
                    self.deliver(i, j, f"prevote-{i}")
        self.wait(ACTIVE, "precommit", 1)
        self.interrupt()
        for i, j in ((1, 3), (2, 3), (1, 2), (2, 1)):
            self.deliver(i, j, f"precommit-{i}")
        self.wait(ACTIVE, "decide", 1)
        self.launch(0)
        self.deliver(1, 0, "decide")
        self.wait([0], "decide", 1)
        self.save_decisions(roster)
        return pin

    def save_decisions(self, roster):
        output = self.output
        for i in peer.PEERS:
            for j in peer.PEERS:
                if i != j:
                    self.until(i, "send", peer=j, phases=["decide"])
            self.stop(i)
            store(output / f"v{i}.jsonl", self.trace(i).read_bytes(), immutable=True)
            node = self.home[i] / "node"
            self.assertEqual((node / "roster").read_bytes(), roster)
            for height, slot in ((1, 2), (2, 1)):
                decision = node / f"decision-{height}"
                self.assertEqual((decision / "slot").read_bytes(), str(slot).encode())
                for phase in peer.PHASES:
                    name = f"{phase}.qc"
                    store(output / f"{height}-{name}", (decision / name).read_bytes(), immutable=True)


def capture(output, scenario):
    os.environ.setdefault("VERTRA_KEYS", KEYS)
    output.mkdir(mode=0o700, exist_ok=False, parents=True)
    with stale._workspace() as root:
        case = scenario()
        try:
            return case.exercise(root, output)
        finally:
            case.doCleanups()


def run(output):
    from precommit_report import analyze
    pin = capture(output, Precommit)
    record = analyze(output, pin)
    store(output / "precommit.json", (json.dumps(record, indent=2) + "\n").encode(), immutable=True)
    return record


if __name__ == "__main__":
    with stale._workspace() as scratch:
        folder = Path(os.environ.get("VERTRA_OBSERVATIONS") or scratch / "observations")
        print(json.dumps(run(folder), indent=2))
