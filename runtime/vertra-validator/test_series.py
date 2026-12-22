"""Exercise the standalone validator boundary without starting Lean or a peer."""

from dataclasses import replace
import fcntl
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, call, patch

import series


COMMITTEE, PARENT, CHECKPOINT = "ab" * 32, "cd" * 32, "ef" * 32
FIRST, SECOND = "13" * 32, "24" * 32
GENESIS = f"history={'00' * 32} checkpoint=genesis height=0 live=0"
PRIOR = (f"history={'56' * 32} checkpoint={PARENT} height=1 live=2 "
         f"spent=0 state={'78' * 32} round=6")
READY = f"ready height=2 first={FIRST} second={SECOND}"
COMMITTED = (f"history={'89' * 32} checkpoint={CHECKPOINT} height=2 live=3 "
             f"spent=0,2 state={FIRST} round=0")


class LocalValidatorTests(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.home = Path(root.name) / "v3"
        (self.home / "node").mkdir(parents=True)
        self.guard = Path(root.name) / "guard"
        self.inputs = self.home / "inputs"
        self.worker = Mock(spec=series.Validator)
        self.local = series.LocalValidator(self.worker, self.home, self.guard, COMMITTEE, 3, 2, PARENT)
        self.pins = (self.home / "registry", COMMITTEE, self.home / "store")

    def test_initial_pins_and_interval_checked_before_command(self):
        for fields in (dict(committee=COMMITTEE.upper()), dict(parent="genesis"), dict(height=1),
                       dict(height=0), dict(height=2**64), dict(id=True), dict(id=-1), dict(id=4)):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                replace(self.local, **fields)
        for interval in ((0, 0), (-1, 1), (4, 3), (0, 2**64), (False, 1), (0, 1.0)):
            with self.subTest(interval=interval), self.assertRaises(ValueError):
                self.local.admit(self.inputs, *interval)
        with self.assertRaises(ValueError):
            self.local.export("genesis", self.home / "export")
        self.worker.command.assert_not_called()

    def test_status_checks_genesis_and_pinned_predecessor(self):
        first = replace(self.local, height=1, parent="genesis")
        self.worker.command.side_effect = [GENESIS, PRIOR, PRIOR.replace(PARENT, CHECKPOINT), GENESIS]
        self.assertEqual(first.status(), GENESIS)
        self.assertEqual(self.local.status(), PRIOR)
        self.assertEqual(self.worker.command.call_args_list, [
            call("status", *self.pins, "genesis"), call("status", *self.pins, PARENT)])
        for reason in ("wrong pin", "wrong height"):
            with self.subTest(reason=reason), self.assertRaises(ValueError):
                self.local.status()

    def test_admit_binds_both_ordered_candidates_and_local_signer(self):
        self.worker.command.return_value = READY
        admission = self.local.admit(self.inputs, 10, 23)
        self.assertTrue(admission.ready)
        self.assertEqual(admission.text, READY)
        self.assertEqual(admission.candidates, (FIRST, SECOND))
        self.worker.command.assert_called_once_with(
            "admit-at", *self.pins, PARENT, self.inputs, self.home / "node", self.guard, 3, 2, 10, 23)

    def test_hold_and_reject_preserve_the_checked_parent(self):
        for reason in ("hold missing=cell", "hold missing=ticks", "hold missing=1.proof",
                       "hold missing=2.proof", "hold observation=Undetermined", "reject observation=Invalid"):
            with self.subTest(reason=reason):
                text = f"{reason} {PRIOR}"
                self.worker.command.return_value = text
                admission = self.local.admit(self.inputs, 1, 2)
                self.assertFalse(admission.ready)
                self.assertEqual(admission.candidates, ())
                self.assertEqual(admission.text, text)

    def test_malformed_admission_fails_closed(self):
        for reply in (READY.replace("height=2", "height=02"), READY.replace(SECOND, FIRST),
                      READY.replace(FIRST, "A" * 64), READY[:-1], READY + " extra",
                      "hold missing=ticks", f"hold missing=3.proof {PRIOR}",
                      f"reject observation=Undetermined {PRIOR}", f"hold missing=cell {COMMITTED}",
                      f"hold missing=ticks {PRIOR.replace(PARENT, CHECKPOINT)}"):
            with self.subTest(reply=reply), self.assertRaises(ValueError):
                self.worker.command.return_value = reply
                self.local.admit(self.inputs, 1, 2)

    def test_only_exact_expiry_permits_window_retry(self):
        reason = "Outside the submission admission window."
        other = series.Rejected(reason + " Bad proof.")
        self.worker.command.side_effect = [series.Rejected(reason), other]
        with self.assertRaises(series.WindowExpired):
            self.local.admit(self.inputs, 1, 2)
        with self.assertRaises(series.Rejected) as failure:
            self.local.admit(self.inputs, 1, 2)
        self.assertIs(failure.exception, other)

    def test_pending_commit_resume_and_export_use_the_right_pins(self):
        decision = self.home / "node" / "decision-2"
        dest = self.home / "export"
        self.assertIsNone(self.local.resume())
        self.worker.command.assert_not_called()
        decision.mkdir()
        self.worker.command.side_effect = ["pending", COMMITTED, COMMITTED, COMMITTED]
        self.assertIsNone(self.local.resume())
        self.assertEqual(self.local.commit(self.inputs), COMMITTED)
        self.assertEqual(self.local.resume(), COMMITTED)
        self.assertEqual(self.local.export(CHECKPOINT, dest), COMMITTED)
        resume = call("resume", *self.pins, PARENT, 2, decision)
        self.assertEqual(self.worker.command.call_args_list, [
            resume, call("commit-at", *self.pins, PARENT, 2, self.inputs, decision), resume,
            call("export-at", *self.pins, CHECKPOINT, 2, PARENT, dest)])

    def test_noncanonical_commit_wrong_resume_and_export_are_rejected(self):
        for old, new in (("live=3", "live=2"), ("spent=0,2", "spent=0,0"), ("spent=0,2", "spent=0"),
                         ("round=0", "round=00"), ("round=0", "round=0 round=0"),
                         ("history=", "history=0"), (" state=", "  state="), (FIRST, "abc"),
                         ("height=2", "height=1"), (CHECKPOINT, CHECKPOINT.upper())):
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                self.worker.command.return_value = COMMITTED.replace(old, new)
                self.local.commit(self.inputs)
        self.local.decision.mkdir()
        self.worker.command.return_value = PRIOR
        with self.assertRaises(ValueError):
            self.local.resume()
        self.worker.command.return_value = COMMITTED
        with self.assertRaises(ValueError):
            self.local.export(PARENT, self.home / "export")

    def test_standalone_command_shares_station_lock_and_releases_on_error(self):
        argv = [str(self.home), COMMITTEE, "2", PARENT, "3", str(self.guard), "resume"]
        with patch.object(series, "Validator") as factory:
            factory.return_value.__enter__.return_value = self.worker
            with (self.home / "station.lock").open("ab") as station:
                fcntl.flock(station, fcntl.LOCK_EX | fcntl.LOCK_NB)
                with patch("sys.stderr"), self.assertRaises(SystemExit) as failure:
                    series.main(argv)
                self.assertEqual(failure.exception.code, 2)
            with self.assertRaises(series.Rejected), series.station_lock(self.home):
                raise series.Rejected("failed check")
            self.assertEqual(series.main(argv), "pending")
            self.worker.command.assert_not_called()


if __name__ == "__main__":
    unittest.main()
