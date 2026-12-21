"""Offline shared-timer scenarios. Digests stand for the real peers' observations."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import MS
from shared import ACTIVE, analyze, bounds, combine, observe_one, obstruction, recovery_bounds


def tag(*parts):
    return sha256(repr(parts).encode()).hexdigest()


PIN = tag("committee")


class Schedule:
    def emit(self, i, kind, r, t, **fields):
        e = dict(id=i, event=kind, pid=10 + i, height=1, round=r, elapsed_ns=(t + 100) * MS,
                 monotonic_ns=(10000 + i * 100 + t) * MS, wall_ns=(100000 + t) * MS, **fields)
        self.rows[i].append(e)
        return e

    def enter(self, i, r, t):
        if not self.rows[i]:
            self.emit(i, "context", r, t - 1, committee=PIN, scope=tag(self.final), timeout_ns=240 * MS)
        lock = (0, 2, None, None)[i]
        k = None if i == 3 else 0 if i == 0 and r < 5 else 2
        return self.emit(i, "enter", r, t, fresh=True, leader=r % 4, locked_round=lock,
                         locked_slot={0: 1, 2: 2}.get(lock), gather_ns=90 * MS,
                         valid_round=k, valid_slot={0: 1, 2: 2}.get(k),
                         valid_digest=None if k is None else tag(k))

    def send(self, i, j, r, t, *phases, local=None, report=False):
        fields = dict(phases=list(phases), slots=[2] * len(phases), frame=tag(i, r, phases))
        if "valid" in phases:
            k = r if "precommit" in phases else 2
            fields.update(valid_round=k, valid_digest=tag(k))
        self.emit(i, "send", r, t, peer=j, local_round=r, delay_ms=3, **fields)
        if report:
            self.emit(j, "ahead", local, t + 4, peer=i, reported_round=r, frame=fields["frame"])
            if r > local + 1:
                return fields["frame"]
        self.emit(j, "accept", r, t + 4 + int(report), peer=i, local_round=local or r,
                  verify_ns=MS, **fields)
        return fields["frame"]

    def offer(self, i, r, t):
        self.emit(i, "propose", r, t, slot=2, cost_ns=MS,
                  justification_round=2, justification_digest=tag(2))
        self.vote(i, r, "prevote", t + 1)

    def vote(self, i, r, phase, t):
        self.emit(i, phase, r, t, slot=2, cost_ns=MS, ballot_digest=tag(i, r, phase))

    def __init__(self, final):
        self.final = final
        self.rows = [[], [], [], []]
        self.enter(1, 4, 0)
        self.high_entry = self.enter(2, 5, 165 if final == 5 else -12)
        self.enter(0, 3, 170)
        high = self.send(2, 0, 5, 174, "valid", local=3, report=True)
        self.send(2, 1, 5, 174, "valid", local=4, report=True)
        middle = self.send(1, 0, 4, 180, "valid", local=3, report=True)
        self.emit(0, "catchup", 3, 186, next_round=4, reports=[[2, 5, high], [1, 4, middle]])
        self.enter(0, 4, 187)
        self.emit(0, "summary", 4, 188, peer=1, slot=2, valid_round=2, valid_digest=tag(2))
        self.emit(1, "timeout", 4, 241, next_round=5)
        self.enter(1, 5, 242)
        self.summary = self.emit(1, "summary", 5, 243, peer=2, slot=2, valid_round=2, valid_digest=tag(2))
        trigger = self.send(1, 0, 5, 244, "valid", local=4, report=True)
        self.jump = self.emit(0, "catchup", 4, 250, next_round=5, reports=[[1, 5, trigger], [2, 5, high]])
        self.aligned = self.enter(0, 5, 251)
        self.offer(1, 5, 333)
        if final == 5:
            self.send(0, 1, 5, 252, "valid")
            self.emit(1, "summary", 5, 257, peer=0, slot=2, valid_round=2, valid_digest=tag(2))
            for i in (0, 2):
                self.send(1, i, 5, 335, "propose", "valid", "prevote")
                self.vote(i, 5, "prevote", 340)
                for j in ACTIVE:
                    if j != i:
                        self.send(i, j, 5, 341, "valid", "prevote")
            commit = 346
        else:
            self.timeout = self.emit(2, "timeout", 5, 229, next_round=6)
            self.enter(2, 6, 230)
            self.offer(2, 6, 321)
            for i in (0, 1):
                later = self.send(2, i, 6, 253, "valid", local=5, report=True)
                self.send(2, i, 6, 323, "propose", "valid", "prevote", local=5)
            self.emit(0, "timeout", 5, 492, next_round=6)
            self.enter(0, 6, 493)
            self.vote(0, 6, "prevote", 494)
            self.send(0, 2, 6, 495, "valid", "prevote")
            last = self.send(0, 1, 6, 495, "valid", "prevote", local=5, report=True)
            self.recovery = self.emit(1, "catchup", 5, 501, next_round=6,
                                      reports=[[2, 6, later], [0, 6, last]])
            self.enter(1, 6, 502)
            self.vote(1, 6, "prevote", 503)
            for i in (0, 2):
                self.send(1, i, 6, 504, "valid", "prevote")
            commit = 509
        for i in ACTIVE:
            self.vote(i, final, "precommit", commit)
            for j in ACTIVE:
                if j != i:
                    proposal = ["propose"] if i == final % 4 else []
                    self.send(i, j, final, commit + 1, *proposal, "valid", "prevote", "precommit")
            self.emit(i, "decide", final, commit + 6, via="votes", slot=2, cost_ns=MS)
        self.enter(3, final, commit + 20)
        self.send(0, 3, final, commit + 22, "decide")
        self.late = self.emit(3, "decide", final, commit + 27, via="relay", slot=2, cost_ns=MS)

    def write(self, directory):
        for i, events in enumerate(self.rows):
            records = sorted(events, key=lambda e: e["monotonic_ns"])
            for row in records:
                if row["event"] == "context":
                    continue
                if row["event"] == "enter":
                    start = row
                if row["round"] == start["round"]:
                    row["round_elapsed_ns"] = row["monotonic_ns"] - start["monotonic_ns"]
            path = directory / f"v{i}/events-1.jsonl"
            path.parent.mkdir(parents=True)
            path.write_text("".join(json.dumps(e, separators=(",", ":")) + "\n" for e in records))


class SharedTest(unittest.TestCase):
    def setUp(self):
        self.good, self.late = Schedule(5), Schedule(6)

    def report(self, drift=1):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            self.good.write(root / "feasible")
            self.late.write(root / "expired")
            return analyze(root, PIN, clock_error_ms=1, timer_drift_ms=drift)

    def test_original_high_timer_and_later_recovery(self):
        pair = self.report()
        self.assertEqual(pair["schema"], "vertra-shared-v1")
        good, late = pair["feasible"], pair["expired"]
        self.assertEqual((good["round"], late["round"]), (5, 6))
        self.assertEqual((good["ballot_events"], late["ballot_events"]), (6, 7))
        self.assertEqual(good["finish_status"], "within_deadline")
        self.assertEqual(good["total_finish_status"], "within_deadline")
        self.assertEqual(good["high_remaining_ns"], 160 * MS)
        self.assertEqual(good["elapsed_ns"], [108 * MS, 112 * MS])
        self.assertEqual(good["total_elapsed_ns"], [350 * MS, 354 * MS])
        self.assertEqual(good["high_lower_ns"], 163 * MS)
        self.assertGreater(good["high_expiry_margin_ns"], 0)
        self.assertTrue(late["expiry_forced"])
        self.assertEqual(late["obstruction_margin_ns"], 97 * MS)
        self.assertTrue(late["timeout_before_earliest_offer"])
        self.assertEqual(late["timeout_completion_margin_ns"], 100 * MS)
        self.assertEqual(late["timeout_to_proposal_ns"], [102 * MS, 106 * MS])
        self.assertEqual(late["elapsed_ns"], [283 * MS, 287 * MS])
        self.assertEqual(late["total_elapsed_ns"], [525 * MS, 529 * MS])
        self.assertEqual(late["finish_status"], "within_deadline")
        self.assertEqual(late["total_finish_status"], "within_deadline")
        self.assertTrue(late["leader_original_expires"] and late["lone_original_expires"])
        self.assertEqual(late["recovery_reports"], self.late.recovery["reports"])
        self.assertEqual([item["recipient"] for item in late["buffered"]], [0, 1])
        for field, value in (("earliest_a6_ns", 258), ("latest_a6_ns", 268), ("latest_b6_ns", 281),
                             ("offer_vote_bound_ns", 105), ("deadline_ns", 318), ("total_deadline_ns", 563),
                             ("leader_reset_margin_ns", 10), ("lone_reset_margin_ns", 57),
                             ("advance_ns", 4), ("max_stage_ns", 7), ("max_delivery_ns", 8)):
            self.assertEqual(late[field], value * MS, field)

    def test_alarm_and_duration_errors_are_independent(self):
        ordinary = self.report(1)["feasible"]
        self.assertEqual(ordinary["advance_ns"], 4 * MS)
        self.assertEqual(ordinary["max_stage_ns"], 3 * MS)
        # Two milliseconds each for duration and early timeout or gather.
        wider = self.report(2)["feasible"]
        self.assertEqual(wider["advance_ns"], 6 * MS)
        self.assertEqual(wider["max_stage_ns"], 5 * MS)
        self.assertEqual(wider["finish_status"], "unassessed")

    def test_recovery_requires_strict_fit_in_renewed_timer(self):
        args = [[19, 23], [10, 14], 4, 3, 6, 7, 8, 240, 90, 1]
        self.assertEqual(recovery_bounds(*args)["leader_reset_margin_ns"], 10)
        # Five extra ticks in each of the two voting deliveries consume all
        # the slack. A tie is too late even with a valid buffered offer.
        args[6] = 13
        tie = recovery_bounds(*args)
        self.assertEqual(tie["leader_reset_margin_ns"], 0)
        self.assertIsNone(tie["deadline_ns"])
        self.assertIsNone(tie["total_deadline_ns"])
        large_error = self.report(10)["expired"]
        self.assertTrue(large_error["expiry_forced"])
        self.assertEqual(large_error["finish_status"], "unassessed")
        self.assertEqual(large_error["total_finish_status"], "unassessed")

    def test_distinct_pins_and_single_case_reports(self):
        other = tag("second committee")
        for rows in self.late.rows:
            rows[0]["committee"] = other
        with TemporaryDirectory() as directory:
            root = Path(directory)
            self.good.write(root / "feasible")
            self.late.write(root / "expired")
            with self.assertRaisesRegex(ValueError, "committee"):
                analyze(root, PIN)
            good = observe_one(root / "feasible", PIN, False, timer_drift_ms=1)
            late = observe_one(root / "expired", other, True, timer_drift_ms=1)
            pair = analyze(root, PIN, timer_drift_ms=1, expired_committee=other)
            self.assertEqual(pair, combine(good, late))
            self.assertEqual((pair["committee"], pair["expired_committee"]), (PIN, other))
            self.assertEqual(pair["expired"]["committee"], other)
            for changed in (dict(scope=good["scope"]), dict(height=2), dict(clock_error_ms=0),
                            dict(timer_drift_ms=2), dict(gather_ns=0), dict(round=5)):
                with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "distinct"):
                    combine(good, dict(late, **changed))

    def test_offer_without_buffered_prevote_is_insufficient(self):
        for rows in self.late.rows:
            for e in rows:
                if e.get("phases") == ["propose", "valid", "prevote"]:
                    e["phases"].pop()
                    e["slots"].pop()
        # Both receivers still see the missing share after their entry.
        # That would support a quorum, but misses the buffered schedule.
        for receiver in (0, 1):
            self.late.send(2, receiver, 6, 503, "valid", "prevote")
        with self.assertRaisesRegex(ValueError, "buffered offer and prevote"):
            self.report()

    def test_renewal_cannot_precede_the_signed_proposal(self):
        for voter, turn in ((1, 5), (2, 6)):
            cast = next(e for e in self.late.rows[voter] if e["event"] == "prevote" and e["round"] == turn)
            cast["cost_ns"] = 2 * MS
            with self.subTest(voter=voter), self.assertRaisesRegex(ValueError, "before proposal"):
                self.report()
            cast["cost_ns"] = MS

    def test_strict_and_nonstrict_bounds(self):
        # The high timer starts before the proposer's final turn.
        args = [170, 187, 170, 10, 5, 4, 60, 10, 2, 240, 90, 1]
        good = bounds(*args)
        self.assertEqual(good["gather_margin_ns"], 0)
        self.assertEqual(good["deadline_ns"], 148)
        for index, change in [(0, 220), (1, 175), (2, 154), (6, 61)]:
            bad = args.copy()
            bad[index] = change
            self.assertIsNone(bounds(*bad)["deadline_ns"])
        self.assertTrue(obstruction(0, 240, 90, 30)["expiry_forced"])
        self.assertFalse(obstruction(0, 240, 90, 31)["expiry_forced"])
        self.assertEqual(self.report(10)["feasible"]["finish_status"], "unassessed")

    def test_common_settings_and_origin(self):
        for row, field, change in [(self.good.high_entry, "gather_ns", 89 * MS),
                                   (self.late.rows[3][0], "timeout_ns", 250 * MS),
                                   (self.late.rows[1][0], "scope", PIN),
                                   (self.good.aligned, "locked_round", 2),
                                   (self.late.high_entry, "valid_digest", tag(1)),
                                   (self.late.timeout, "next_round", 7),
                                   (self.late.late, "via", "votes")]:
            old = row[field]
            row[field] = change
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()
            row[field] = old

    def test_repeat_requires_the_current_observed_high_water_mark(self):
        event = self.late.emit(0, "repeat", 5, 272, peer=2, reported_round=6,
                               frame=tag(2, 6, ("valid",)))
        self.assertEqual(self.report()["expired"]["finish_status"], "within_deadline")
        event["frame"] = tag("different")
        with self.assertRaisesRegex(ValueError, "unmatched repeated report"):
            self.report()

    def test_retain_exact_frame_on_both_jumps(self):
        for jump in (self.good.jump, self.late.jump, self.late.recovery):
            original = jump["reports"]
            first, second = original
            for changed in ([first, first], [first, [*second[:2], tag("replacement")]], [second]):
                jump["reports"] = changed
                with self.assertRaisesRegex(ValueError, "jump witnesses"):
                    self.report()
            jump["reports"] = original

    def test_require_applied_qc_and_delivered_offers(self):
        for case in (self.good, self.late):
            case.rows[1].remove(case.summary)
            with self.assertRaisesRegex(ValueError, "applied"):
                self.report()
            case.rows[1].append(case.summary)
        self.late.rows[0] = [e for e in self.late.rows[0] if "propose" not in e.get("phases", [])]
        with self.assertRaisesRegex(ValueError, "missing proposal"):
            self.report()

    def test_no_earlier_replacement_report_or_failed_turn_votes(self):
        self.good.send(2, 0, 5, 190, "valid", local=4)
        self.good.rows[2].pop()
        with self.assertRaisesRegex(ValueError, "repeated high"):
            self.report()
        self.good = Schedule(5)
        self.late.vote(0, 5, "prevote", 340)
        with self.assertRaisesRegex(ValueError, "schedule"):
            self.report()

    def test_no_unmatched_trigger_or_local_precommit_without_votes(self):
        self.good.rows[0] = [e for e in self.good.rows[0]
                             if not (e["event"] == "accept" and e["local_round"] == 4)]
        with self.assertRaisesRegex(ValueError, "trigger"):
            self.report()
        self.good = Schedule(5)
        self.late.rows[2] = [e for e in self.late.rows[2] if e.get("phases") != ["valid", "prevote"]]
        with self.assertRaisesRegex(ValueError, "before precommit"):
            self.report()


if __name__ == "__main__":
    unittest.main()
