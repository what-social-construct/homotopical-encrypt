"""A complete timeout, gather and two-phase schedule on independent local clocks."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from entry import analyze, bounds, finish_status
from measure import MS


PIN, SCOPE = "11" * 32, "22" * 32
OLD, NEW = "aa" * 32, "bb" * 32


class EntryTest(unittest.TestCase):
    def emit(self, i, kind, t, r=4, **fields):
        e = dict(event=kind, id=i, height=1, pid=40 + i, round=r,
                 elapsed_ns=t * MS, monotonic_ns=(10000 * (i + 1) + t) * MS,
                 wall_ns=(1_800_000_000_000 + t) * MS, **fields)
        self.rows[i].append(e)
        return e

    def send(self, i, j, phase, t, **fields):
        data = dict(frame=sha256(f"{i}-{phase}".encode()).hexdigest(), local_round=4,
                    phases=[phase], slots=[2], **fields)
        self.emit(i, "send", t, peer=j, delay_ms=2, **data)
        return self.emit(j, "accept", t + 3, peer=i, verify_ns=MS, **data)

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.rows = [[], [], []]
        for i, (k, slot, proof) in enumerate(((0, 1, OLD), (2, 2, NEW), (None, None, None))):
            (self.root / f"v{i}").mkdir()
            self.emit(i, "context", 0, 3, scope=SCOPE, committee=PIN, timeout_ns=100 * MS)
            state = dict(fresh=True, locked_round=k, locked_slot=slot,
                         valid_round=k, valid_slot=slot, valid_digest=proof, gather_ns=25 * MS)
            self.emit(i, "enter", i, 3, leader=3, **state)
            self.emit(i, "timeout", 102 + i, 3, next_round=4)
            self.emit(i, "enter", 103 + i, leader=0, **state)
        self.notice = self.send(1, 0, "valid", 106, valid_round=2, valid_digest=NEW)
        self.applied = self.emit(0, "summary", 110, peer=1, slot=2, valid_round=2, valid_digest=NEW)
        self.offer = self.emit(0, "propose", 130, slot=2, cost_ns=MS,
                               justification_round=2, justification_digest=NEW)
        for i in range(3):
            if i:
                self.send(0, i, "propose", 131)
            for phase, t in (("prevote", 137), ("precommit", 144)):
                self.emit(i, phase, t, slot=2, cost_ns=MS)
                for j in range(3):
                    if i != j:
                        self.send(i, j, phase, t + 1)
            self.emit(i, "decide", 151, slot=2, via="votes", cost_ns=MS, round_elapsed_ns=(48 - i) * MS)

    def report(self):
        for i, rows in enumerate(self.rows):
            events = sorted(rows, key=lambda e: e["monotonic_ns"])
            path = self.root / f"v{i}/events-1.jsonl"
            path.write_text("".join(json.dumps(e) + "\n" for e in events))
        return analyze(self.root, PIN, 1, 4, 2, 1)

    def test_gather_is_charged_once(self):
        report = self.report()
        self.assertEqual(report["missed_proposer"], 3)
        self.assertEqual(report["finish_status"], "within_deadline")
        self.assertEqual(report["entry_bound_ns"], 7 * MS)
        self.assertEqual(report["max_summary_work_ns"], 3 * MS)
        self.assertEqual(report["max_delivery_ns"], 6 * MS)
        # The proposer can start its own prevote at emission (130), so
        # local work through 137 costs seven ticks, with no self-link.
        self.assertEqual(report["max_stage_ns"], 7 * MS)
        self.assertEqual(report["required_gather_ns"], 16 * MS)
        self.assertEqual(report["round_bound_ns"], 78 * MS)
        self.assertEqual(report["deadline_ns"], 178 * MS)
        self.assertEqual(report["elapsed_ns"], [149 * MS, 153 * MS])

    def test_lean_cutoffs_are_inclusive_then_strict(self):
        self.assertEqual(bounds(2, 1, 2, 5, 10, 3, 41)["deadline_ns"], 81)
        self.assertIsNone(bounds(2, 1, 2, 5, 9, 3, 41)["deadline_ns"])
        self.assertIsNone(bounds(2, 1, 2, 5, 10, 3, 40)["deadline_ns"])

    def test_finish_interval_straddling_the_deadline_is_inconclusive(self):
        self.assertEqual(finish_status([35, 40], 40), "within_deadline")
        self.assertEqual(finish_status([39, 41], 40), "overlaps_deadline")
        self.assertEqual(finish_status([40, 41], 40), "overlaps_deadline")
        with self.assertRaisesRegex(ValueError, "contradicts schedule"):
            finish_status([41, 42], 40)

    def test_proposal_buffered_before_entry_rules_out_a_silent_turn(self):
        # Peer 2 entered round 3 at 2 ms. It already had the proposal.
        self.emit(2, "accept", 1, r=3, peer=3, local_round=2, frame="55" * 32,
                  phases=["propose"], slots=[1], verify_ns=MS)
        with self.assertRaisesRegex(ValueError, "silent turn"):
            self.report()

    def test_successor_summary_can_arrive_before_local_entry(self):
        # Sender 1 enters at 100 ms. The leader accepts the summary at
        # 102 ms, enters at 103 ms, then applies it at 110 ms.
        sender = self.rows[1]
        sent = next(e for e in sender if e["event"] == "send" and "valid" in e["phases"])
        for event, shift in [(sender[1], 1), (sender[2], 3), (sender[3], 4),
                             (sent, 6), (self.notice, 7)]:
            for field in ("monotonic_ns", "elapsed_ns", "wall_ns"):
                event[field] -= shift * MS
        decision = next(e for e in sender if e["event"] == "decide")
        decision["round_elapsed_ns"] = 51 * MS
        sent["delay_ms"] = 1
        self.notice["local_round"] = 3
        report = self.report()
        self.assertEqual(report["finish_status"], "within_deadline")
        self.assertEqual(report["max_summary_work_ns"], 7 * MS)

    def test_three_silent_responders_cannot_supply_a_fresh_certificate(self):
        self.rows[2][3].update(valid_round=3, valid_slot=2, valid_digest=NEW)
        with self.assertRaisesRegex(ValueError, "certificate from the silent turn"):
            self.report()

    def test_conflicting_vote_cannot_be_hidden_by_the_chosen_slot(self):
        self.emit(2, "prevote", 135, slot=1, cost_ns=MS)
        with self.assertRaisesRegex(ValueError, "duplicate local action"):
            self.report()

    def test_nonproposer_cannot_create_an_extra_offer(self):
        self.emit(1, "propose", 131, slot=2, cost_ns=MS)
        with self.assertRaisesRegex(ValueError, "wrong proposer"):
            self.report()

    def test_extra_evidence_needs_a_matching_receipt(self):
        # An additional summary with the same round and target but a
        # different proof must be traceable to that sender's frame.
        extra = "44" * 32
        self.emit(0, "summary", 120, peer=2, valid_round=2, slot=2, valid_digest=extra)
        self.offer["justification_digest"] = extra
        with self.assertRaisesRegex(ValueError, "no matching authenticated receipt"):
            self.report()
        self.send(2, 0, "valid", 115, valid_round=2, valid_digest=extra)
        self.assertEqual(self.report()["finish_status"], "within_deadline")

    def test_relay_decision_preserves_only_evidence_timing(self):
        self.rows[2][-1]["via"] = "relay"
        report = self.report()
        self.assertIsNone(report["deadline_ns"])
        self.assertEqual(report["finish_status"], "unassessed")
        self.assertEqual(report["evidence_margin_ns"], 10 * MS)
        self.assertNotIn("max_stage_ns", report)

    def test_accepted_but_unapplied_announcement_is_not_enough(self):
        self.rows[0].remove(self.applied)
        report = self.report()
        self.assertIsNone(report["deadline_ns"])
        self.assertIn("summary from validator 1", report["incomplete"])
        self.rows[0].append(self.applied)
        for name in ("monotonic_ns", "elapsed_ns", "wall_ns"):
            self.applied[name] += 19 * MS  # before signing, after the gather cutoff
        self.assertIsNone(self.report()["deadline_ns"])

    def test_unmatched_or_inconsistent_certificate(self):
        self.notice["valid_digest"] = OLD
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.report()
        self.notice["valid_digest"] = NEW
        self.rows[0].remove(self.notice)
        self.assertIsNone(self.report()["deadline_ns"])

    def test_wrong_history_clock_or_proposal_fails_closed(self):
        for record, key, replacement in [
            (self.rows[2][0], "scope", "33" * 32),
            (self.rows[1][0], "timeout_ns", 80 * MS),
            (self.rows[0][3], "fresh", False),
            (self.rows[0][3], "gather_ns", 27 * MS),
            (self.rows[1][3], "valid_round", 1),
            (self.offer, "justification_digest", OLD),
            (self.offer, "justification_round", 0),
        ]:
            original = record[key]
            record[key] = replacement
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.report()
            record[key] = original
        self.emit(1, "prevote", 70, 3, slot=1, cost_ns=MS)
        with self.assertRaisesRegex(ValueError, "silent"):
            self.report()


if __name__ == "__main__":
    unittest.main()
