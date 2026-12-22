"""Station control-flow regressions without sockets, a signer or a Lean process."""

from contextlib import ExitStack
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import DEFAULT, Mock, patch

import station
from dispatch import Payment
from validator import Rejected


PARENT, CHECKPOINT = "cd" * 32, "12" * 32
FIRST, SECOND = "34" * 32, "56" * 32
READY = f"ready height=2 first={FIRST} second={SECOND}"
PRIOR = (f"history={'78' * 32} checkpoint={PARENT} height=1 live=2 "
         f"spent=0 state={'90' * 32} round=6")
REPORT = (f"history={'ef' * 32} checkpoint={CHECKPOINT} height=2 live=3 "
          f"spent=0,2 state={FIRST} round=1")


class StationTest(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.home = home = Path(stack.enter_context(TemporaryDirectory()))
        self.args = SimpleNamespace(home=home, id=2, height=2, parent=PARENT, committee="ab" * 32,
                                    guard=home / "guard", allow_remote=False, slot=1, timeout=3,
                                    fd=None, peer_fd=None, export=False, measure=False, delay_ms=None)
        self.decision = home / "node/decision-2"
        self.receipt = home / "receipt-2.json"
        mocks = stack.enter_context(patch.multiple(station, configured=DEFAULT, sources=DEFAULT,
            endpoints=DEFAULT, Thread=DEFAULT, Validator=DEFAULT, obtain=DEFAULT))
        stack.enter_context(patch.object(station, "print", create=True))
        self.route = mocks["configured"].return_value
        self.before_vote = Mock()
        self.thread = mocks["Thread"]
        self.command = mocks["Validator"].return_value.__enter__.return_value.command
        self.obtain = mocks["obtain"]
        self.obtain.side_effect = [Payment(2, 10, 20, {}), Payment(2, 20, 40, {})]
        self.launch = stack.enter_context(patch.object(station.subprocess, "Popen"))
        self.launch.side_effect = self.launch_peer

    def launch_peer(self, *args, **kwargs):
        # Emulate the peer publishing its decision or reopening it for relay.
        self.decision.mkdir(parents=True, exist_ok=True)
        (self.home / "node/roster").write_bytes(bytes(128))
        for slot in (1, 2):
            (self.home / f"node/candidate-{slot}.target").write_bytes(bytes([slot]))
        peer = self.launch.return_value
        peer.poll.return_value = peer.wait.return_value = 0
        return peer

    def run_station(self, *responses, staged=False):
        replies = iter(responses)
        self.thread.return_value.start.reset_mock()

        def respond(*args):
            # Restarts must still serve incoming retries during Lean checks.
            self.thread.return_value.start.assert_called_once_with()
            if args[0] in ("resume", "admit-at"):
                self.before_vote.assert_not_called()
            response = next(replies)
            if isinstance(response, Exception):
                raise response
            if args[0] == "export-at":
                args[-1].mkdir()
                (args[-1] / "checkpoint.bin").write_bytes(b"fixture")
            return response

        self.command.side_effect = respond
        station.run(self.args, before_vote=self.before_vote if staged else None)

    def commands(self):
        return [c.args[0] for c in self.command.call_args_list]

    def test_staged_remote_refused_before_intake_or_resume(self):
        self.args.allow_remote = True
        for published in (False, True):
            with self.subTest(published=published):
                if published:
                    self.decision.mkdir(parents=True)
                with self.assertRaisesRegex(ValueError, "loopback only"):
                    self.run_station(staged=True)
                station.configured.assert_not_called()
                self.thread.assert_not_called()
                self.command.assert_not_called()
                self.before_vote.assert_not_called()
                self.launch.assert_not_called()

    def test_standalone_worker_and_station_share_the_same_exceptions(self):
        import series
        self.assertIs(Rejected, series.Rejected)
        self.assertIs(station.LocalValidator, series.LocalValidator)
        self.assertIs(station.WindowExpired, series.WindowExpired)

    def test_expiry_during_lean_verification_retries_with_fresh_window(self):
        self.before_vote.side_effect = lambda _: self.launch.assert_not_called()
        self.run_station(Rejected("Outside the submission admission window."), READY, REPORT, staged=True)
        self.before_vote.assert_called_once_with(self.args)
        self.assertEqual(self.commands(), ["admit-at", "admit-at", "commit-at"])
        self.assertEqual(self.obtain.call_count, 2)
        self.assertEqual([c.args[-2:] for c in self.command.call_args_list[:2]], [(10, 20), (20, 40)])
        self.launch.assert_called_once()
        self.assertEqual(json.loads(self.receipt.read_text())["admission"], READY)

    def test_hard_rejection_never_retries_or_starts_peer(self):
        error = Rejected("Owner proof rejected.")
        with self.assertRaises(Rejected) as raised:
            self.run_station(error, staged=True)
        self.before_vote.assert_not_called()
        self.assertIs(raised.exception, error)
        self.assertEqual(self.commands(), ["admit-at"])
        self.obtain.assert_called_once()
        self.launch.assert_not_called()
        self.assertFalse(self.receipt.exists())

    def test_nonvalid_readings_do_not_start_any_ballot(self):
        for result in ("hold observation=Undetermined", "reject observation=Invalid"):
            with self.subTest(result=result):
                self.run_station(result + " " + PRIOR, staged=True)
                self.before_vote.assert_not_called()
                self.launch.assert_not_called()
                self.assertFalse(self.receipt.exists())
                self.assertFalse(self.decision.exists())
        self.assertEqual(self.commands(), ["admit-at", "admit-at"])

    def test_pending_decision_still_requires_admission_and_commit(self):
        self.decision.mkdir(parents=True)
        self.run_station("pending", READY, REPORT, staged=True)
        self.before_vote.assert_called_once_with(self.args)
        self.assertEqual(self.commands(), ["resume", "admit-at", "commit-at"])
        self.obtain.assert_called_once()
        self.launch.assert_called_once()
        self.assertEqual(json.loads(self.receipt.read_text())["admission"], READY)

    def test_published_decision_resumes_intake_and_relay_without_readmission(self):
        # Simulate a crash after the ledger tip changed but before the receipt.
        self.decision.mkdir(parents=True)
        self.run_station(REPORT, staged=True)
        self.before_vote.assert_not_called()
        listener = self.route.listener.return_value.__enter__.return_value
        self.thread.assert_called_once_with(target=station.receive_queue,
                                           args=(self.route, 2, listener), daemon=True)
        self.command.assert_called_once_with("resume", self.home / "registry", self.args.committee,
                                             self.home / "store", self.args.parent, 2, self.decision)
        self.obtain.assert_not_called()
        self.launch.assert_called_once()
        self.launch.return_value.wait.assert_called_once_with()
        recovered = json.loads(self.receipt.read_text())
        self.assertEqual(recovered["result"]["checkpoint"], CHECKPOINT)
        self.assertIsNone(recovered["commit_ns"])

    def test_commit_and_export_use_the_admitted_inputs_and_checkpoint(self):
        self.args.export = True
        self.run_station(READY, REPORT, REPORT)
        self.assertEqual(self.commands(), ["admit-at", "commit-at", "export-at"])
        admit, commit, export = (c.args for c in self.command.call_args_list)
        scope = (self.home / "registry", self.args.committee, self.home / "store")
        self.assertEqual(admit[1:5], (*scope, PARENT))
        self.assertEqual(admit[6:], (self.home / "node", self.args.guard, 2, 2, 10, 20))
        self.assertEqual(commit[1:], (*scope, PARENT, 2, admit[5], self.decision))
        self.assertEqual(export[1:-1], (*scope, CHECKPOINT, 2, PARENT))
        self.assertEqual((self.home / "exported-2").read_text(), CHECKPOINT)
        self.assertEqual((self.home / "bundle-2/checkpoint.bin").read_bytes(), b"fixture")

    def test_changed_export_cannot_get_a_completion_marker(self):
        self.args.export = True
        with self.assertRaises((ValueError, Rejected)):
            self.run_station(READY, REPORT, REPORT.replace("round=1", "round=2"))
        self.assertEqual(self.commands(), ["admit-at", "commit-at", "export-at"])
        self.assertTrue(self.receipt.exists())
        self.assertFalse((self.home / "bundle-2").exists())
        self.assertFalse((self.home / "exported-2").exists())

    def test_measurement_flags_and_receipt_match_the_station(self):
        self.args.allow_remote = True
        self.args.measure = True
        self.args.gather_ms = 1500
        self.args.delay_ms = self.home / "delay.json"
        self.args.delay_ms.write_text("[0, 10, 20, 30]")
        self.run_station(READY, REPORT)
        cmd = self.launch.call_args.args[0]
        self.assertIn("--allow-remote", cmd)
        self.assertIn("--measure", cmd)
        self.assertEqual(cmd[cmd.index("--gather-ms") + 1], "1500")
        self.assertEqual(cmd[cmd.index("--delay-ms") + 1], self.args.delay_ms)
        receipt = json.loads(self.receipt.read_text())
        self.assertEqual((receipt["id"], receipt["committee"], receipt["parent"]),
                         (2, self.args.committee, self.args.parent))
        self.assertEqual(len(bytes.fromhex(receipt["scope"])), 32)

    def test_unverified_prior_decision_cannot_fall_back_to_a_new_vote(self):
        self.decision.mkdir(parents=True)
        with self.assertRaises(Rejected):
            self.run_station(Rejected("Decision differs from checked history."), staged=True)
        self.before_vote.assert_not_called()
        self.assertEqual(self.commands(), ["resume"])
        self.obtain.assert_not_called()
        self.launch.assert_not_called()
        self.assertFalse(self.receipt.exists())


if __name__ == "__main__":
    unittest.main()
