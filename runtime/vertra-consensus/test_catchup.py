"""Offline catch-up trace regressions. All digests here stand for synthetic records."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from catchup import analyze
from measure import MS


def hash_of(text):
    return sha256(text.encode()).hexdigest()


PIN, SCOPE = hash_of("committee"), hash_of("targets")


class CatchupTest(unittest.TestCase):
    def emit(self, i, event, *, gap=1, wire=None, **fields):
        self.t[i] += gap * MS
        t = self.t[i]
        r = self.local[i] if wire is None else wire
        row = dict(event=event, id=i, height=1, pid=self.pid[i], round=r, elapsed_ns=t,
                   monotonic_ns=self.origin[i] + t, wall_ns=self.origin[i] * 2 + t, **fields)
        if event == "enter":
            self.entry[i] = t
        if event != "context" and r == self.local[i]:
            row["round_elapsed_ns"] = t - self.entry[i]
        self.rows[i].append(row)
        return row

    def start(self, i, r):
        # Even the numerical origins run backwards when peer 0 restarts.
        self.pid[i] += 1
        self.origin[i] = (1000 - self.pid[i]) * 100_000 * MS
        self.t[i] = 0
        self.local[i] = r
        self.emit(i, "context", scope=SCOPE, committee=PIN, timeout_ns=4000 * MS)
        return self.enter(i, r)

    def enter(self, i, r):
        self.local[i] = r
        retry = i == 0 and self.pid[i] == 103
        lock = 5 if retry else (0, 2, None, None)[i]
        slot = {0: 1, 2: 2, 5: 2}.get(lock)
        return self.emit(i, "enter", leader=r % 4, fresh=not retry, gather_ns=1500 * MS,
                         locked_round=lock, locked_slot=slot, valid_round=lock, valid_slot=slot,
                         valid_digest=hash_of(f"qc{lock}") if slot else None)

    def vote(self, i, phase):
        return self.emit(i, phase, cost_ns=MS, slot=2, ballot_digest=hash_of(f"{i}/{phase}"))

    def send(self, i, j, phases, k=None):
        identity = hash_of(f"{i}/{phases}/{k}")
        extra = {} if k is None else dict(valid_round=k, valid_digest=hash_of(f"qc{k}"))
        return self.emit(i, "send", peer=j, frame=identity, phases=phases, slots=[2] * len(phases),
                         local_round=5, delay_ms=0, **extra)

    def accept(self, sent):
        i, j = sent["id"], sent["peer"]
        data = {k: sent[k] for k in ("frame", "phases", "slots", "valid_round", "valid_digest")
                if k in sent}
        return self.emit(j, "accept", wire=5, peer=i, local_round=self.local[j], verify_ns=MS, **data)

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.rows = [[], [], [], []]
        self.pid = [100, 200, 300, 400]
        self.origin, self.t, self.entry, self.local = {}, {}, {}, {}
        for i in range(4):
            (self.root / f"v{i}").mkdir()
        self.start(0, 3)
        for i in (1, 2):
            self.start(i, 3)
            for r in (4, 5):
                self.emit(i, "timeout", gap=4001, next_round=r)
                self.enter(i, r)
        self.start(0, 3)
        self.first = self.send(1, 0, ["valid"], 2)
        self.second = self.send(2, 0, [])
        reports = []
        for sent in (self.first, self.second):
            self.emit(0, "ahead", peer=sent["id"], reported_round=5, frame=sent["frame"])
            reports.append([sent["id"], 5, sent["frame"]])
        self.trigger = self.accept(self.second)
        self.jump = self.emit(0, "catchup", next_round=5, reports=reports[::-1])
        self.enter(0, 5)
        self.offer = self.emit(1, "propose", gap=1500, cost_ns=MS, slot=2,
                               justification_round=2, justification_digest=hash_of("qc2"))
        self.vote(1, "prevote")
        for j in (0, 2):
            self.accept(self.send(1, j, ["propose", "valid", "prevote"], 2))
        self.vote(0, "prevote")
        self.vote(2, "prevote")
        self.last_prevote = self.accept(self.send(2, 0, ["valid", "prevote"], 2))
        self.interrupted = self.vote(0, "precommit")
        self.trapped = self.send(0, 1, ["valid", "prevote", "precommit"], 5)
        self.reopened = self.start(0, 5)
        self.retry = self.vote(0, "precommit")
        for j in (1, 2):
            self.accept(self.send(0, j, ["valid", "precommit"], 5))
            self.vote(j, "precommit")
            self.accept(self.send(j, 0, ["valid", "prevote", "precommit"], 5))
        self.emit(0, "decide", via="votes", cost_ns=MS, slot=2)
        self.start(3, 5)
        for j in (1, 2, 3):
            self.accept(self.send(0, j, ["decide"]))
            self.emit(j, "decide", via="relay", cost_ns=MS, slot=2)

    def report(self):
        for i, rows in enumerate(self.rows):
            path = self.root / f"v{i}/events-1.jsonl"
            path.write_text("".join(json.dumps(e, separators=(",", ":")) + "\n" for e in rows))
        return analyze(self.root, PIN)

    def test_restart_jumps_and_releases_one_identical_precommit(self):
        report = self.report()
        self.assertEqual(report["schema"], "vertra-catchup-v1")
        self.assertEqual(report["process_counts"], [3, 1, 1, 1])
        self.assertEqual(report["timeout_counts"], [0, 2, 2, 0])
        self.assertEqual([row[0] for row in report["reports"]], [1, 2])
        self.assertEqual((report["ballot_events"], report["distinct_ballots"]), (7, 6))
        self.assertEqual(report["repeated_precommit_digest"], self.interrupted["ballot_digest"])
        self.assertEqual(report["via"], ["votes", "relay", "relay", "relay"])
        self.assertIsNone(report["deadline_ns"])

    def test_duplicate_missing_and_unmatched_jump_witnesses(self):
        a, b = self.jump["reports"]
        for reports in ([a, a], [a], [a, [1, 4, b[2]]], [a, [True, 5, b[2]]]):
            self.jump["reports"] = reports
            with self.assertRaises(ValueError):
                self.report()
        self.jump["reports"] = [a, b]
        self.first["peer"] = 2
        with self.assertRaisesRegex(ValueError, "unmatched catch-up"):
            self.report()

    def test_receipt_must_trigger_jump_in_the_same_process(self):
        self.rows[0].remove(self.trigger)
        with self.assertRaisesRegex(ValueError, "jump-triggering"):
            self.report()

    def test_missing_prevote_cannot_explain_the_first_lock(self):
        self.rows[0].remove(self.last_prevote)
        with self.assertRaisesRegex(ValueError, "missing incoming prevotes"):
            self.report()

    def test_trapped_ballots_cannot_explain_later_receipts(self):
        arrival = next(e for e in self.rows[1] if e["event"] == "accept" and e["peer"] == 0)
        for k in ("frame", "phases", "slots"):
            arrival[k] = self.trapped[k]
        with self.assertRaisesRegex(ValueError, "interrupted process"):
            self.report()

    def test_scope_timing_and_lock_evidence(self):
        for event, field, wrong in [
            (self.rows[2][0], "committee", SCOPE), (self.rows[0][2], "scope", PIN),
            (self.rows[1][0], "timeout_ns", 5000 * MS), (self.rows[1][2], "next_round", 5),
            (self.rows[1][2], "elapsed_ns", 1), (self.offer, "justification_digest", PIN),
            (self.offer, "cost_ns", 10 * MS), (self.reopened, "fresh", True),
            (self.reopened, "locked_round", 0), (self.reopened, "valid_digest", hash_of("qc0")),
            (self.retry, "ballot_digest", PIN), (self.retry, "slot", 1),
            (self.retry, "pid", 102), (self.rows[3][-1], "via", "votes"),
        ]:
            original = event[field]
            event[field] = wrong
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()
            event[field] = original

    def test_unexpected_vote_from_late_peer(self):
        self.vote(3, "prevote")
        with self.assertRaisesRegex(ValueError, "reservation sequence"):
            self.report()


if __name__ == "__main__":
    unittest.main()
