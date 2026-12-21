"""Offline three-level restart schedules with synthetic frame and ballot digests."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import MS
from stair import ACTIVE, analyze, bounds


def tag(*x):
    return sha256(repr(x).encode()).hexdigest()


PIN, SCOPE = tag("committee"), tag("targets")


class StairTest(unittest.TestCase):
    def emit(self, i, kind, r, t, **data):
        setup = t < -1
        pid = 10 * (i + 1) + int(not setup)
        row = dict(id=i, event=kind, pid=pid, height=1, round=r, elapsed_ns=(t + 1000) * MS,
                   monotonic_ns=(100000 - 1000 * pid + t) * MS, wall_ns=(1000000 + t) * MS,
                   **data)
        self.rows[i].append(row)
        return row

    def enter(self, i, r, t, start=False):
        if start:
            self.emit(i, "context", r, t - 1, scope=SCOPE, committee=PIN,
                      timeout_ns=(200 if t < 0 or i == 1 else 500) * MS)
        lock = (0, 2, None, None)[i]
        k = 2 if (i, r) == (0, 5) else lock
        return self.emit(i, "enter", r, t, fresh=True, leader=r % 4,
                         gather_ns=(60 if t < 0 or i == 1 else 300) * MS,
                         locked_round=lock, locked_slot={0: 1, 2: 2}.get(lock),
                         valid_round=k, valid_slot={0: 1, 2: 2}.get(k),
                         valid_digest=tag(k) if k is not None else None)

    def send(self, i, j, r, t, phases, k=None, report=False):
        fields = dict(frame=tag(i, r, phases, k), phases=phases, slots=[2] * len(phases))
        if k is not None:
            fields.update(valid_round=k, valid_digest=tag(k))
        sent = self.emit(i, "send", r, t, peer=j, local_round=r, delay_ms=3, **fields)
        if report:
            self.emit(0, "ahead", 3 if t < 200 else 4, t + 4, peer=i,
                      reported_round=r, frame=sent["frame"])
            if i == 2:
                return sent
        return self.emit(j, "accept", r, t + 4 + int(report), peer=i,
                         local_round=r - int(report), verify_ns=MS, **fields)

    def vote(self, i, phase, t):
        return self.emit(i, phase, 5, t, slot=2, cost_ns=MS, ballot_digest=tag(i, phase))

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.rows = [[], [], [], []]
        for i in range(4):
            (self.root / f"v{i}").mkdir()
        for i in ACTIVE:
            self.enter(i, 3, -600, True)
            for step in range(i):
                t = -390 + step * 210
                self.emit(i, "timeout", 3 + step, t - 1, next_round=4 + step)
                self.enter(i, 4 + step, t)
            self.enter(i, 3 + i, 2 * i, True)

        self.high = self.send(2, 0, 5, 8, [], report=True)
        middle = self.send(1, 0, 4, 14, ["valid"], 2, True)
        self.first = self.emit(0, "catchup", 3, 20, next_round=4,
                               reports=[[2, 5, self.high["frame"]], [1, 4, middle["frame"]]])
        self.enter(0, 4, 21)
        self.applied = self.emit(0, "summary", 4, 22, peer=1, slot=2, valid_round=2, valid_digest=tag(2))
        self.timeout = self.emit(1, "timeout", 4, 203, next_round=5)
        self.enter(1, 5, 204)
        self.trigger = self.send(1, 0, 5, 206, ["valid"], 2, True)
        self.second = self.emit(0, "catchup", 4, 212, next_round=5,
                                reports=[[1, 5, self.trigger["frame"]], [2, 5, self.high["frame"]]])
        self.aligned = self.enter(0, 5, 213)
        self.send(0, 1, 5, 214, ["valid"], 2)
        self.summary = self.emit(1, "summary", 5, 219, peer=0, slot=2, valid_round=2, valid_digest=tag(2))
        self.offer = self.emit(1, "propose", 5, 265, slot=2, cost_ns=MS,
                               justification_round=2, justification_digest=tag(2))
        self.vote(1, "prevote", 266)
        for i in (0, 2):
            self.send(1, i, 5, 267, ["propose", "valid", "prevote"], 2)
            self.vote(i, "prevote", 272)
            for j in ACTIVE:
                if i != j:
                    self.arrival = self.send(i, j, 5, 273, ["valid", "prevote"], 2)
        for i in ACTIVE:
            self.vote(i, "precommit", 278)
            for j in ACTIVE:
                if i != j:
                    self.send(i, j, 5, 279, ["valid", "prevote", "precommit"], 5)
            self.emit(i, "decide", 5, 284, slot=2, cost_ns=MS, via="votes")
        self.enter(3, 5, 300, True)
        self.send(0, 3, 5, 302, ["decide"])
        self.late = self.emit(3, "decide", 5, 307, via="relay", slot=2, cost_ns=MS)

    def report(self, drift=1):
        for i, events in enumerate(self.rows):
            records = sorted(events, key=lambda e: (e["pid"], e["monotonic_ns"]))
            for row in records:
                if row["event"] == "context":
                    continue
                if row["event"] == "enter":
                    entry = row
                if row["round"] == entry["round"]:
                    row["round_elapsed_ns"] = row["monotonic_ns"] - entry["monotonic_ns"]
            path = self.root / f"v{i}/events-1.jsonl"
            path.write_text("".join(json.dumps(e, separators=(",", ":")) + "\n" for e in records))
        return analyze(self.root, PIN, clock_error_ms=1, timer_drift_ms=drift)

    def test_retained_sender_and_final_origin(self):
        rep = self.report()
        self.assertEqual(rep["schema"], "vertra-stair-v1")
        self.assertEqual(rep["retained_frame"], self.high["frame"])
        self.assertEqual([(e["sender"], e["round"]) for e in rep["reports"]], [(2, 5), (1, 4), (1, 5)])
        self.assertEqual(rep["jumps"], [4, 5])
        self.assertEqual(rep["elapsed_ns"], [78 * MS, 82 * MS])
        self.assertEqual(rep["total_elapsed_ns"], [282 * MS, 286 * MS])
        self.assertEqual(rep["total_deadline_ns"], 327 * MS)
        self.assertEqual(rep["total_margin_ns"], 41 * MS)
        self.assertEqual(rep["total_finish_status"], "within_deadline")
        for key, value in (("first_entry_bound_ns", 29), ("join_bound_ns", 23),
                           ("proposer_entry_bound_ns", 211), ("quiet_margin_ns", 65),
                           ("high_expiry_margin_ns", 88), ("gather_margin_ns", 24),
                           ("deadline_ns", 116), ("expiry_margin_ns", 83)):
            self.assertEqual(rep[key], value * MS, key)
        self.assertEqual(rep["finish_status"], "within_deadline")

    def test_strict_timer_margins_and_inclusive_gather(self):
        timers = [6, 13, 6, 4, 4, 8, 2, 300, 36, 200, 500, 1]
        self.assertEqual(bounds(*timers)["gather_margin_ns"], 0)
        self.assertEqual(bounds(*timers)["deadline_ns"], 92)
        for index, changed in ((7, 235), (7, 501), (8, 35), (9, 93), (10, 412)):
            bad = timers.copy()
            bad[index] = changed
            self.assertIsNone(bounds(*bad)["deadline_ns"])
        unassessed = self.report(drift=15)
        self.assertEqual(unassessed["finish_status"], "unassessed")
        self.assertEqual(unassessed["total_finish_status"], "unassessed")
        self.assertIsNone(unassessed["total_deadline_ns"])
        self.assertIsNone(unassessed["total_margin_ns"])

    def test_missing_replaced_or_duplicate_watermark(self):
        x, y = self.second["reports"]
        for claims in ([x], [x, x], [x, [2, 5, tag("new")]], [x, [2, 4, y[2]]]):
            self.second["reports"] = claims
            with self.assertRaisesRegex(ValueError, "retain"):
                self.report()
        self.second["reports"] = [x, y]
        self.rows[0].remove(self.trigger)
        with self.assertRaisesRegex(ValueError, "trigger"):
            self.report()

    def test_repeated_high_frame_before_second_jump_is_inconclusive(self):
        self.emit(0, "accept", 5, 50, local_round=4, peer=2, frame=self.high["frame"],
                  verify_ns=MS, phases=[], slots=[])
        with self.assertRaisesRegex(ValueError, "early repeat"):
            self.report()

    def test_no_stale_or_unreported_future_accept(self):
        # A late packet can reach the socket, but it cannot be logged as
        # usable round-four data after the second jump.
        late = self.emit(0, "accept", 4, 225, local_round=5, peer=1, frame=self.first["reports"][1][2],
                         verify_ns=MS, phases=["valid"], slots=[2], valid_round=2, valid_digest=tag(2))
        with self.assertRaisesRegex(ValueError, "unexpected delivery"):
            self.report()
        self.rows[0].remove(late)
        # A different accepted report from 1 at five before the recorded
        # trigger would already have enabled the second jump.
        self.emit(1, "send", 5, 205, peer=0, local_round=5, delay_ms=3,
                  frame=tag("earlier"), phases=[], slots=[])
        self.emit(0, "accept", 5, 209, local_round=4, peer=1, frame=tag("earlier"),
                  verify_ns=MS, phases=[], slots=[])
        with self.assertRaisesRegex(ValueError, "jump trigger"):
            self.report()

    def test_intermediate_gather_cannot_expire_before_the_second_jump(self):
        for row in self.rows[0]:
            if row["event"] == "enter" and row["pid"] == self.aligned["pid"]:
                row["gather_ns"] = 192 * MS
        with self.assertRaisesRegex(ValueError, "intermediate proposer"):
            self.report()

    def test_no_round_four_action_or_lock_change(self):
        self.aligned.update(locked_round=2, locked_slot=2)
        with self.assertRaisesRegex(ValueError, "lock"):
            self.report()
        self.aligned.update(locked_round=0, locked_slot=1)
        self.emit(0, "prevote", 4, 35, slot=1, cost_ns=MS, ballot_digest=tag("illegal"))
        with self.assertRaisesRegex(ValueError, "schedule"):
            self.report()

    def test_stage_and_summary_coverage(self):
        for row, why in ((self.applied, "summary"), (self.summary, "summary"), (self.arrival, "vote delivery")):
            events = self.rows[row["id"]]
            events.remove(row)
            with self.assertRaisesRegex(ValueError, why):
                self.report()
            events.append(row)

    def test_wrong_clock_source_timers_or_backing(self):
        for e, k, bad in [(self.high, "peer", 1), (self.high, "delay_ms", 18),
                          (self.first, "next_round", 5), (self.timeout, "next_round", 6),
                          (self.aligned, "valid_digest", tag(0)), (self.aligned, "fresh", False),
                          (self.rows[0][0], "scope", PIN), (self.offer, "cost_ns", 2 * MS),
                          (self.offer, "justification_digest", tag(0)), (self.late, "via", "votes"),
                          (self.offer, "wall_ns", self.offer["wall_ns"] + 3 * MS)]:
            original = e[k]
            e[k] = bad
            with self.subTest(key=k, value=bad), self.assertRaises(ValueError):
                self.report()
            e[k] = original


if __name__ == "__main__":
    unittest.main()
