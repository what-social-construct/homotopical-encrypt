"""Offline receipt and journal dispatch checks. No signers or Lean workers run."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import entry_journal
import funded_entry
from history import validate
from peer import digest, proposal_scope
from shared import observe_one
from test_shared import Schedule, tag


class FundedEntryTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def case(self, turn):
        expired = turn == 6
        path = self.root / ("expired" if expired else "feasible")
        pin = tag("registry", turn)
        events = Schedule(turn)
        for rows in events.rows:
            rows[0]["committee"] = pin
        events.write(path)
        timing = observe_one(path, pin, expired, timer_drift_ms=1)
        replay = validate(dict(height="1", round=str(turn), live="2", spent="0", state=tag("paid"),
                               history=tag("history", turn), checkpoint=tag("checkpoint", turn)),
                          1, expected_round=turn)
        return timing, funded_entry.funded_receipt(pin, timing, replay, path)

    def test_pair_keeps_both_pins_and_separate_receipts(self):
        with patch.dict(os.environ, VERTRA_ENTRY_REPORTS=str(self.root)):
            first, second = self.case(5), self.case(6)
        report = funded_entry.shared_pair(self.root, first, second)
        self.assertEqual(json.loads((self.root / "shared.json").read_text()), report)
        self.assertFalse((self.root / "funded.json").exists())
        for name, key, (timing, receipt) in (("feasible", "committee", first),
                                             ("expired", "expired_committee", second)):
            self.assertEqual(report[name], timing)
            self.assertEqual(report[key], receipt["committee"])
            self.assertEqual(receipt["balances"], dict(Alice=0, Bob=0, Carol=7))
            self.assertEqual(json.loads((self.root / name / "funded.json").read_text()), receipt)
        self.assertNotEqual(report["committee"], report["expired_committee"])

    def test_mixed_receipts_or_deadlines_fail_before_publication(self):
        first = self.case(5)
        timing, receipt = self.case(6)
        for key, value in (("scope", first[0]["scope"]), ("committee", first[0]["committee"]),
                           ("round", 5), ("height", 2), ("slot", 1),
                           ("history", first[1]["history"]), ("checkpoint", first[1]["checkpoint"]),
                           ("balances", dict(Alice=0, Bob=7, Carol=0)), ("live", 1),
                           ("spent", []), ("state", tag("wrong"))):
            with self.subTest(receipt=key), self.assertRaises(ValueError):
                funded_entry.shared_pair(self.root, first, (timing, dict(receipt, **{key: value})))
        for key, value in (("finish_status", "overlaps_deadline"), ("total_finish_status", "unassessed"),
                           ("expiry_forced", False), ("timeout_before_earliest_offer", False)):
            with self.subTest(timing=key), self.assertRaises(ValueError):
                funded_entry.shared_pair(self.root, first, (dict(timing, **{key: value}), receipt))
        same_pin = first[0]["committee"]
        with self.assertRaisesRegex(ValueError, "independently enrolled"):
            funded_entry.shared_pair(self.root, first, (dict(timing, committee=same_pin),
                                                       dict(receipt, committee=same_pin)))
        self.assertFalse((self.root / "shared.json").exists())

    def test_run_and_individual_files_are_create_only(self):
        case = funded_entry.FundedEntry()
        self.addCleanup(case.doCleanups)
        case.scenario = "shared"
        with patch.dict(os.environ, VERTRA_ENTRY_REPORTS=str(self.root)), patch.object(case, "run_case") as run:
            with self.assertRaises(FileExistsError):
                case.runTest()
            run.assert_not_called()
        timing, receipt = first = self.case(5)
        other = self.case(6)
        path = self.root / "feasible"
        prior = (path / "funded.json").read_bytes()
        with self.assertRaises(FileExistsError):
            funded_entry.funded_receipt(timing["committee"], timing, dict(height=1, slot=2), path)
        self.assertEqual((path / "funded.json").read_bytes(), prior)
        with self.assertRaisesRegex(ValueError, "receipt differs"):
            funded_entry.funded_receipt(other[1]["committee"], timing, receipt, self.root)
        self.assertFalse((self.root / "funded.json").exists())
        (self.root / "shared.json").write_bytes(b"prior")
        with self.assertRaises(FileExistsError):
            funded_entry.shared_pair(self.root, first, other)
        self.assertEqual((self.root / "shared.json").read_bytes(), b"prior")

    def test_restore_preserves_guard_paths_and_rejects_identical_replacement(self):
        timing, _ = self.case(6)
        pin = timing["committee"]
        active, reports = self.root / "active", self.root / "report"
        (active / "registry").mkdir(parents=True)
        reports.mkdir()
        for i in range(4):
            node, guard = active / str(i) / "node", active / str(i) / "guard"
            node.mkdir(parents=True)
            guard.mkdir()
            for name in ("roster", "candidate-1.target", "candidate-2.target", "series.state"):
                (node / name).write_bytes(name.encode())
            (guard / "series.guard").write_bytes(b"fixture")

        def status(args, timeout):
            _, cmd, node, guard, expected, *_ = args
            i = int(node.parent.name)
            self.assertEqual((cmd, expected, guard), ("series-status", pin, active / str(i) / "guard"))
            return json.dumps(dict(id=i, height=1, round=5 if i == 3 else 6, candidate=2,
                                   step="closed" if i == 3 else "precommit", locked_candidate=2,
                                   locked_round=None if i == 3 else 6))

        def replace(*args, **kwargs):
            path = active / "2/guard/series.guard"
            path.with_suffix(".copy").write_bytes(path.read_bytes())
            path.with_suffix(".copy").replace(path)
            return dict(height=1, slot=2)

        with patch.object(subprocess, "check_output", side_effect=status), \
                patch.object(funded_entry, "audit"), patch.object(funded_entry, "Validator"), \
                patch.object(funded_entry, "replay", side_effect=replace):
            with self.assertRaisesRegex(ValueError, "signer files changed"):
                funded_entry.FundedEntry().restore_case(self.root, pin, reports, timing, {})
        self.assertFalse((reports / "funded.json").exists())

    def test_funded_and_synthetic_modes_both_turns(self):
        active = self.root / "signers"
        for turn, flag in ((5, "--shared"), (6, "--expired")):
            timing, _ = self.case(turn)
            for funded in (True, False):
                report = self.root / f"journal-{turn}-{funded}"
                report.mkdir()
                opts = {} if funded else dict(funded=False)
                current = timing if funded else dict(timing, committee="11" * 32)
                with self.subTest(turn=turn, funded=funded), patch.object(entry_journal, "capture") as capture, \
                        patch.object(subprocess, "run") as run, patch("builtins.print"):
                    run.return_value.stdout = ""
                    entry_journal.audit(active, report, current, **opts)
                    run.assert_called_once()
                    cmd = run.call_args.args[0]
                    self.assertEqual(cmd[:2], ["lean", "--run"])
                    self.assertEqual(cmd[2].name, "Journal.lean")
                    self.assertEqual(cmd[3], flag)
                    self.assertEqual(cmd[5:], [timing["committee"]] if funded else [])
                    self.assertTrue(run.call_args.kwargs["check"])
                    capture.assert_called_once_with(active, Path(cmd[4]), current, funded=funded, stations=False)
                    path = report / "journal.json"
                    result = json.loads(path.read_text())
                    self.assertEqual(result["funded"], funded)
                    self.assertEqual(result["committee"], current["committee"])
                    self.assertEqual(result["ballots"], 15 if turn == 6 else 14)
                    with self.assertRaises(FileExistsError):
                        entry_journal.audit(active, report, current, **opts)
                    self.assertEqual(json.loads(path.read_text()), result)

    def test_wrong_pin_rejected_before_replay(self):
        timing, _ = self.case(6)
        active = self.root / "signers"
        registry = active / "registry"
        registry.mkdir(parents=True)
        keys = [bytes([i]) * 32 for i in range(4)]
        for i, key in enumerate(keys):
            (registry / f"{i}.pub").write_bytes(key)
            (registry / f"{i}.pop").write_bytes(bytes(64))
        for name in ("vk.bin", "observation.pub"):
            (registry / name).write_bytes(b"fixture")
        node = active / "0/node"
        node.mkdir(parents=True)
        targets = {1: b"first", 2: b"second"}
        for slot, raw in targets.items():
            (node / f"candidate-{slot}.target").write_bytes(raw)
        scope = proposal_scope(timing["committee"], 1, b"".join(keys), targets)
        wrong = dict(timing, committee=tag("other pin"), scope=digest(scope).hex())
        with patch.object(subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "timing scope"):
                entry_journal.audit(active, self.root, wrong)
            with self.assertRaisesRegex(ValueError, "synthetic committee"):
                entry_journal.audit(active, self.root, wrong, funded=False)
            run.assert_not_called()
        self.assertFalse((self.root / "journal.json").exists())

    def test_pinned_replay_failure_never_retries_without_pin(self):
        timing, _ = self.case(6)
        # Even the fixture pin cannot implicitly select an unpinned replay.
        timing = dict(timing, committee="11" * 32)
        with patch.object(entry_journal, "capture"), patch.object(subprocess, "run") as run:
            run.side_effect = subprocess.CalledProcessError(1, "lean")
            with self.assertRaises(subprocess.CalledProcessError):
                entry_journal.audit(self.root / "signers", self.root, timing)
            run.assert_called_once()
            self.assertEqual(run.call_args.args[0][-1], timing["committee"])
        self.assertFalse((self.root / "journal.json").exists())


if __name__ == "__main__":
    unittest.main()
