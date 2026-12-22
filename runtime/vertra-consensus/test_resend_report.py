"""Offline receipt and delivery checks for the interrupted funded signer."""

from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import resend_report
import test_rejoin as readmission
import test_resend_trace as fixture


class ResendEvidence(unittest.TestCase):
    def setUp(self):
        self.example = readmission.RejoinEvidence()
        self.example.setUp()
        self.exchange = fixture.ResendTest()
        self.exchange.setUp()
        self.events = self.exchange.rows
        info = self.example.restart
        del info["exit_signal"], info["idle_before_launch"]
        info.update(schema="vertra-station-resend-v1", interrupted_pid=self.events[fixture.OLD][0]["pid"],
                    peer_signal=9, reserved_digest=fixture.RESERVED, broadcast_frame=self.exchange.send_retry["frame"],
                    prevote_qc=fixture.tag("prevote QC"), conflict_refused=True, unchanged_reservation=True,
                    cursor=dict(id=3, height=2, round=1, step="prevote", candidate=1,
                                locked_round=None, locked_candidate=None))
        self.restart = info
        for i, row in enumerate(self.example.comparison["active"], 1):
            row["ballots"] = [fixture.tag(i, 1, phase) for phase in ("prevote", "precommit")]

    def write(self, root):
        sample = self.example
        for i, events in self.events.items():
            home = root / f"v{3 if i == fixture.OLD else i}"
            home.mkdir(exist_ok=True)
            name = "interrupted-2.jsonl" if i == fixture.OLD else "events-2.jsonl"
            (home / name).write_text("".join(json.dumps(dict(e, monotonic_ns=100*n, elapsed_ns=100*n))
                                             + "\n" for n, e in enumerate(events)))
        for name, data in (("restart", self.restart), ("reservations", sample.comparison),
                           ("delivery-2", sample.delivery), ("v3/receipt-2", sample.receipt)):
            (root / f"{name}.json").write_text(json.dumps(data))

    def report(self):
        sample = self.example
        with TemporaryDirectory() as folder:
            root = Path(folder)
            self.write(root)
            # Only the prior funded chain and reader are outside this fixture.
            args = root, fixture.PIN, sample.first, sample.second
            with patch.object(resend_report.follow_report, "analyze", return_value=sample.chain) as chain:
                result = resend_report.analyze(*args)
                chain.assert_called_once_with(*args, retry_station=3)
                return result

    def test_both_neighbors_received_the_reserved_prevote(self):
        report = self.report()
        self.assertEqual(report["schema"], "vertra-funded-resend-v1")
        self.assertEqual(report["broadcast"], dict(sender=3, round=1, slot=1, recipients=[1, 2],
                                                   frame=self.restart["broadcast_frame"]))
        self.assertEqual(report["trace"]["resumed_digest"], fixture.RESERVED)
        self.assertEqual(report["reservation"], self.example.comparison["active"][2]["status"])
        self.assertEqual(report["uninterrupted"], [1, 2])

    def test_distinct_station_and_peer_crash_receipts(self):
        expected = self.restart
        for field, value in (("schema", "vertra-station-restart-v1"), ("exit_signal", 9),
                             ("idle_before_launch", False), ("peer_signal", 15), ("interrupted_pid", 84),
                             ("first_pid", expected["interrupted_pid"]), ("restart_pid", self.exchange.retry["pid"]),
                             ("conflict_refused", False), ("unchanged_reservation", 1),
                             ("reserved_digest", fixture.tag("other vote")),
                             ("prevote_qc", fixture.tag("other qc")), ("broadcast_frame", fixture.tag("other frame"))):
            self.restart = dict(expected, **{field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()

    def test_unlocked_prevote_is_the_only_allowed_interruption(self):
        initial = self.restart["cursor"]
        for key, value in (("id", 1), ("height", 1), ("round", True), ("candidate", 2),
                           ("step", "precommit"), ("locked_round", 1), ("locked_candidate", 1)):
            self.restart["cursor"] = dict(initial, **{key: value})
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, "interrupted reservation"):
                self.report()

    def test_qc_snapshot_does_not_replace_bare_vote_delivery(self):
        # A missing bare vote could still be supplied by a later checked QC.
        # Let 1 receive 2's QC first so the vote sequence alone is admissible.
        rows = self.events[1]
        rows.remove(self.exchange.heard_retry)
        proof = next(e for e in rows if e["event"] == "accept" and e["peer"] == 2
                     and "precommit" in e["phases"])
        rows.remove(proof)
        rows.insert(next(n for n, e in enumerate(rows) if e["event"] == "precommit"), proof)
        source = self.events[2]
        packet = next(e for e in source if e.get("frame") == proof["frame"] and e["peer"] == 1)
        source.remove(packet)
        source.insert(next(n for n, e in enumerate(source) if e["event"] == "precommit") + 1, packet)
        with self.assertRaisesRegex(ValueError, "directed acceptance"):
            self.report()

    def test_no_substitution_on_one_link_or_extra_initial_snapshot(self):
        changed = fixture.tag("different packet")
        for e in [self.exchange.send_retry, self.exchange.heard_retry]:
            e["frame"] = changed
        with self.assertRaisesRegex(ValueError, "first broadcast"):
            self.report()
        for e in [self.exchange.send_retry, self.exchange.heard_retry]:
            e["frame"] = self.restart["broadcast_frame"]
        extra = dict(self.exchange.send_retry, frame=fixture.tag("heartbeat"), phases=[], slots=[])
        rows = self.events[3]
        rows.insert(rows.index(self.exchange.send_retry), extra)
        with self.assertRaisesRegex(ValueError, "first broadcast"):
            self.report()

    def test_parent_retry_and_final_reservation_are_all_bound(self):
        initial = deepcopy(self.example.comparison)
        self.restart["unchanged_guard"] = False
        with self.assertRaisesRegex(ValueError, "preserve admission"):
            self.report()
        self.restart["unchanged_guard"] = True
        self.restart["attempts"] = [1]
        with self.assertRaisesRegex(ValueError, "retries"):
            self.report()
        self.restart["attempts"] = [1, 2]
        self.example.comparison["active"][2]["ballots"][0] = fixture.tag("other")
        with self.assertRaisesRegex(ValueError, "reservation differs"):
            self.report()
        self.example.comparison = initial
        self.example.chain["scope"] = fixture.tag("other")
        with self.assertRaisesRegex(ValueError, "different target"):
            self.report()


if __name__ == "__main__":
    unittest.main()
