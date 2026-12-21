"""Offline restart traces with independent process clocks and synthetic frame IDs."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from heal import ACTIVE, analyze, bounds
from measure import MS


def tag(value):
    return sha256(str(value).encode()).hexdigest()


PIN, SCOPE = tag("committee"), tag("candidates")


class HealTest(unittest.TestCase):
    def emit(self, i, name, t, **fields):
        # Monotonic clocks deliberately run from lower origins after restart.
        pid = self.pid[i]
        r = fields.pop("wire", self.local[i])
        row = dict(event=name, height=1, round=r, id=i, pid=pid, wall_ns=(1000000 + t) * MS,
                   elapsed_ns=(t - self.boot[i]) * MS, monotonic_ns=(100000 - 1000 * pid + t) * MS,
                   **fields)
        if name != "context" and r == self.local[i]:
            row["round_elapsed_ns"] = (t - self.entered[i]) * MS
        self.rows[i].append(row)
        return row

    def start(self, i, r, t):
        self.pid[i] += 1
        self.local[i] = r
        self.boot[i] = t - 1
        self.emit(i, "context", t - 1, committee=PIN, scope=SCOPE, timeout_ns=200 * MS)
        return self.enter(i, r, t)

    def enter(self, i, r, t):
        self.local[i], self.entered[i] = r, t
        k, slot = ((0, 1), (2, 2), (None, None), (None, None))[i]
        return self.emit(i, "enter", t, leader=r % 4, gather_ns=60 * MS, fresh=True,
                         locked_round=k, locked_slot=slot, valid_round=k, valid_slot=slot,
                         valid_digest=tag(k) if slot else None)

    def send(self, i, j, t, phases, k=None, *, deliver=True, transit=4):
        data = dict(phases=phases, slots=[1 if k == 0 else 2] * len(phases),
                    frame=tag((i, k, phases)))
        if k is not None:
            data.update(valid_round=k, valid_digest=tag(k))
        sent = self.emit(i, "send", t, peer=j, delay_ms=3, local_round=5, **data)
        if not deliver:
            return sent
        return self.emit(j, "accept", t + transit, peer=i, verify_ns=MS, local_round=self.local[j],
                         wire=5, **data)

    def vote(self, i, name, t):
        return self.emit(i, name, t, slot=2, cost_ns=MS, ballot_digest=tag((i, name)))

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.rows = [[], [], [], []]
        self.pid = [10, 20, 30, 40]
        self.local, self.boot, self.entered = {}, {}, {}
        for i in range(4):
            (self.root / f"v{i}").mkdir()
        for i in ACTIVE:
            self.start(i, 3, -600)
            if i:
                for r, t in ((4, -390), (5, -180)):
                    self.emit(i, "timeout", t - 1, next_round=r)
                    self.enter(i, r, t)
            self.start(i, 5 if i else 3, 2 * i)

        self.first = self.send(1, 0, 8, ["valid"], 2, deliver=False)
        a = self.emit(0, "ahead", 12, peer=1, reported_round=5, frame=self.first["frame"])
        self.trigger = self.send(2, 0, 14, [], transit=5)
        b = self.emit(0, "ahead", 18, peer=2, reported_round=5, frame=self.trigger["frame"])
        self.jump = self.emit(0, "catchup", 20, next_round=5,
                              reports=[[e["peer"], 5, e["frame"]] for e in (b, a)])
        self.aligned = self.enter(0, 5, 21)
        self.send(0, 1, 22, ["valid"], 0)
        self.applied = self.emit(1, "summary", 27, valid_round=0, valid_digest=tag(0), slot=1, peer=0)
        self.proposal = self.emit(1, "propose", 63, cost_ns=MS, slot=2,
                                  justification_round=2, justification_digest=tag(2))
        self.vote(1, "prevote", 64)
        for i in (0, 2):
            self.send(1, i, 65, ["propose", "valid", "prevote"], 2)
            self.vote(i, "prevote", 70)
        for i in (0, 2):
            for j in ACTIVE:
                if i != j:
                    self.prevote = self.send(i, j, 71, ["valid", "prevote"], 2)
        for i in ACTIVE:
            self.ballot = self.vote(i, "precommit", 76)
            for j in ACTIVE:
                if i != j:
                    self.send(i, j, 77, ["valid", "prevote", "precommit"], 5)
            self.emit(i, "decide", 82, via="votes", cost_ns=MS, slot=2)
        self.start(3, 5, 100)
        self.send(0, 3, 102, ["decide"])
        self.late = self.emit(3, "decide", 107, via="relay", cost_ns=MS, slot=2)

    def report(self, drift=1):
        for i, rows in enumerate(self.rows):
            path = self.root / f"v{i}/events-1.jsonl"
            ordered = sorted(rows, key=lambda e: (e["pid"], e["monotonic_ns"]))
            path.write_text("".join(json.dumps(e, separators=(",", ":")) + "\n" for e in ordered))
        return analyze(self.root, PIN, clock_error_ms=1, timer_drift_ms=drift)

    def test_charge_reopens_and_all_durations_once(self):
        result = self.report()
        self.assertEqual(result["fresh_rounds"], [3, 5, 5])
        self.assertEqual(result["via"], ["votes"] * 3 + ["relay"])
        self.assertEqual([r["sender"] for r in result["reports"]], [1, 2])
        self.assertEqual(result["elapsed_ns"], [80 * MS, 84 * MS])
        self.assertEqual(result["reopen_skew_ns"], [2 * MS, 6 * MS])
        for name, value in (("max_report_wait_ns", 11), ("max_report_delivery_ns", 6),
                            ("advance_ns", 4), ("entry_bound_ns", 27), ("max_summary_work_ns", 4),
                            ("max_delivery_ns", 8), ("max_stage_ns", 2), ("required_gather_ns", 39),
                            ("gather_margin_ns", 20), ("deadline_ns", 120), ("expiry_margin_ns", 79)):
            self.assertEqual(result[name], value * MS, name)
        self.assertEqual(result["finish_status"], "within_deadline")

    def test_strict_expiry_and_inclusive_gather(self):
        # B = 10, A+D = 3. Drift consumes one tick at each timer boundary.
        self.assertEqual(bounds(1, 2, 3, 4, 1, 2, 1, 14, 37, 1)["deadline_ns"], 35)
        self.assertIsNone(bounds(1, 2, 3, 4, 1, 2, 1, 14, 36, 1)["deadline_ns"])
        self.assertIsNone(bounds(1, 2, 3, 4, 1, 2, 1, 13, 37, 1)["deadline_ns"])
        report = self.report(drift=12)
        self.assertLess(report["gather_margin_ns"], 0)
        self.assertIsNone(report["deadline_ns"])
        self.assertEqual(report["finish_status"], "unassessed")

    def test_distinct_signed_frames_and_same_process_trigger_required(self):
        a, b = self.jump["reports"]
        for wrong in ([a], [b, b], [a, [1, 6, b[2]]], [a, [1, 5, tag("unknown")]]):
            self.jump["reports"] = wrong
            with self.assertRaisesRegex(ValueError, "two distinct"):
                self.report()
        self.jump["reports"] = [a, b]
        self.rows[0].remove(self.trigger)
        with self.assertRaisesRegex(ValueError, "triggering receipt"):
            self.report()

    def test_incomplete_phase_and_applied_evidence(self):
        self.rows[1].remove(self.applied)
        with self.assertRaisesRegex(ValueError, "timely applied"):
            self.report()
        self.rows[1].append(self.applied)
        self.rows[self.prevote["id"]].remove(self.prevote)
        with self.assertRaisesRegex(ValueError, "individual phase"):
            self.report()

    def test_bad_restart_context_clock_lock_or_vote(self):
        for event, key, bad in [
            (self.rows[1][0], "scope", PIN), (self.rows[0][0], "committee", SCOPE),
            (self.rows[2][2], "next_round", 5), (self.rows[2][2], "elapsed_ns", 1),
            (self.first, "peer", 2), (self.first, "delay_ms", 15),
            (self.first, "wall_ns", self.first["wall_ns"] + 3 * MS),
            (self.aligned, "fresh", False), (self.aligned, "locked_round", 1),
            (self.proposal, "cost_ns", 2 * MS), (self.proposal, "justification_digest", tag(0)),
            (self.applied, "valid_digest", tag(2)), (self.ballot, "slot", 1),
            (self.ballot, "ballot_digest", tag((1, "precommit"))), (self.late, "via", "votes"),
        ]:
            original = event[key]
            event[key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                self.report()
            event[key] = original

    def test_setup_cannot_be_dropped_or_used_as_the_final_process(self):
        self.rows[0] = self.rows[0][2:]
        with self.assertRaisesRegex(ValueError, "restart sequence"):
            self.report()

    def test_one_frame_digest_cannot_stand_for_two_senders(self):
        second = next(e for e in self.rows[2] if e["event"] == "send" and not e["phases"])
        second["frame"] = self.first["frame"]
        with self.assertRaisesRegex(ValueError, "changed signed frame"):
            self.report()

    def test_late_peer_requires_a_separate_observed_interval(self):
        # Keep all local durations intact but move the late clock until
        # its earliest possible entry overlaps the last decision interval.
        for e in self.rows[3]:
            e["wall_ns"] -= 17 * MS
        with self.assertRaisesRegex(ValueError, "late peer"):
            self.report()


if __name__ == "__main__":
    unittest.main()
