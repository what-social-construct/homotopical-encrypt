"""Exercise the one-recipient boundary with five independent process logs."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import handoff_report
import resend_trace
import rotation_report
import test_resend_report as reports
from test_resend_trace import OLD, PIN, RESERVED, tag


class HandoffTest(unittest.TestCase):
    def setUp(self):
        self.example = sample = reports.ResendEvidence()
        sample.setUp()
        sample.restart["schema"] = "vertra-station-handoff-v1"
        self.rows = sample.events
        old, one, two = (self.rows[i] for i in (OLD, 1, 2))
        trace = sample.exchange
        # The old process delivers once, after it hears the proposal.
        old.remove(trace.beat)
        one.remove(trace.heard)
        self.vote = dict(trace.retry, pid=old[0]["pid"])
        self.initial = dict(trace.send_retry, pid=old[0]["pid"])
        old.extend([self.vote, self.initial])
        self.duplicate = dict(id=1, height=2, round=1, pid=one[0]["pid"], event="duplicate_prevote",
                              frame=trace.send_retry["frame"], peer=3, slot=1,
                              ballot_digest=RESERVED, voters=[1, 3], unchanged=True)
        # Do not connect the proposer and voter two until after retry.
        one.remove(trace.send_offer)
        one.remove(trace.heard_retry)
        start = next(n for n, e in enumerate(one) if e["event"] == "send")
        one[start:start] = [trace.send_offer, trace.heard_retry, self.duplicate]
        self.fresh = next(e for e in two if e["event"] == "accept" and e["peer"] == 3)
        two.remove(self.fresh)
        two.insert(4, self.fresh)
        self.pins = (tag("prior leaf"), tag("new leaf"))

    def report(self, *, old_profile=False):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            self.example.write(root)
            if old_profile:
                return resend_trace.analyze(root, PIN, RESERVED)
            # The real signed configuration and delivery checks are exercised
            # separately in test_rotation, and the chain in test_follow.
            data = self.example.example
            change = dict(before_configuration=tag("config1"), after_configuration=tag("config2"))
            args = root, PIN, data.first, data.second
            with patch.object(rotation_report, "analyze", return_value=change) as verify, \
                    patch.object(handoff_report.follow_report, "analyze", return_value=data.chain) as chain:
                result = handoff_report.analyze(*args, *self.pins, change["before_configuration"])
                verify.assert_called_once_with(*args, before_backup=self.pins[0], after_backup=self.pins[1],
                                               before_configuration=change["before_configuration"])
                chain.assert_called_once_with(*args, retry_station=3, rotation=change)
                return result

    def test_original_and_duplicate_have_distinct_causes(self):
        report = self.report()
        self.assertEqual(report["schema"], "vertra-funded-handoff-v1")
        self.assertEqual(report["broadcast"]["before_interruption"], [1])
        self.assertEqual(report["broadcast"]["first_receipt_after_restart"], [2])
        self.assertEqual(report["broadcast"]["unchanged_support"], [1, 3])
        self.assertEqual(report["trace"]["ballot_events"], 6)
        with self.assertRaises(ValueError):
            self.report(old_profile=True)

    def test_missing_receipts_and_same_vote_from_wrong_process(self):
        for i, row in [(1, self.duplicate), (OLD, self.initial), (2, self.fresh),
                       (3, self.example.exchange.send_retry), (1, self.example.exchange.heard_retry)]:
            pos = self.rows[i].index(row)
            self.rows[i].pop(pos)
            with self.subTest(i=i, row=row), self.assertRaises(ValueError):
                self.report()
            self.rows[i].insert(pos, row)
        self.initial["peer"] = 2
        with self.assertRaisesRegex(ValueError, "initial delivery"):
            self.report()

    def test_guarded_ballot_and_unchanged_support(self):
        for row, key, other in ((self.vote, "ballot_digest", tag("different")),
                                (self.duplicate, "frame", tag("other frame")),
                                (self.duplicate, "voters", [1, 3, 3]),
                                (self.duplicate, "voters", [True, 3]),
                                (self.duplicate, "unchanged", 1),
                                (self.duplicate, "peer", 2),
                                (self.duplicate, "ballot_digest", tag("different"))):
            old = row[key]
            row[key] = other
            with self.subTest(key=key, other=other), self.assertRaises(ValueError):
                self.report()
            row[key] = old

    def test_two_cannot_be_reached_before_duplicate(self):
        rows = self.rows[3]
        one = rows.index(self.example.exchange.send_retry)
        rows[one], rows[one+1] = rows[one+1], rows[one]
        with self.assertRaisesRegex(ValueError, "impossible send"):
            self.report()

    def test_delayed_first_delivery_cannot_be_explained_by_a_later_quorum(self):
        two = self.rows[2]
        two.remove(self.fresh)
        two.insert(next(i for i, e in enumerate(two) if e["event"] == "prevote") + 1, self.fresh)
        with self.assertRaises(ValueError):
            self.report()

    def test_pins_must_be_distinct_and_profile_specific(self):
        with self.assertRaisesRegex(ValueError, "different backup"):
            self.pins = (self.pins[0], self.pins[0])
            self.report()
        self.pins = (tag("old"), tag("new"))
        self.example.restart["schema"] = "vertra-station-resend-v1"
        with self.assertRaisesRegex(ValueError, "interruption"):
            self.report()


if __name__ == "__main__":
    unittest.main()
