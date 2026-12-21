"""Fast checks for the history runner. No setup, sockets or Lean processes."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import continuation
import history
from test_peer import target


class HistoryTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_funded_prefix_and_balances(self):
        # Use literal IDs to catch a slot number mistaken for an output ID.
        spent = [0]
        for height, live in enumerate((2, 3, 6, 7, 10, 11), 1):
            summary = dict(height=str(height), round="0", live=str(live), state="ab"*32,
                           history="cd"*32, checkpoint="ef"*32, spent=",".join(map(str, spent)))
            row = history.validate(summary, height)
            self.assertEqual(row["spent"], spent)
            self.assertEqual(row["balances"], {"Alice": 0, "Bob": 7, "Carol": 0}
                             if height % 2 == 0 else {"Alice": 0, "Bob": 0, "Carol": 7})
            for bad in [dict(height="0"), dict(round="1"), dict(live="0"), dict(spent=""),
                        dict(spent=summary["spent"] + ",0"), dict(state="00")]:
                with self.subTest(height=height, bad=bad), self.assertRaises(ValueError):
                    history.validate({**summary, **bad}, height)
            spent.append(live)

    def test_replay_must_match_every_root_and_the_published_pointer(self):
        committed = dict(height="4", round="0", live="7", spent="0,2,3,6",
                         history="11"*32, checkpoint="22"*32, state="33"*32)
        active = bytes.fromhex(committed["history"])
        for key, value in [("checkpoint", "aa"*32), ("state", "bb"*32),
                           ("history", "cc"*32), ("live", "8"), ("spent", "0,2,3,5")]:
            restored = {**committed, key: value}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "full replay"):
                history.compare_restore(4, committed, restored, active)
        with self.assertRaisesRegex(ValueError, "full replay"):
            history.compare_restore(4, committed, committed, bytes(32))

    def test_replay_keeps_the_deciding_round_for_the_funded_missed_turn(self):
        first = dict(height="1", round="4", live="2", spent="0",
                     history="11"*32, checkpoint="22"*32, state="33"*32)
        active = bytes.fromhex(first["history"])
        row = history.compare_restore(1, first, first, active, expected_round=4)
        self.assertEqual(row["balances"], {"Alice": 0, "Bob": 0, "Carol": 7})
        with self.assertRaisesRegex(ValueError, "wrong height or round"):
            history.compare_restore(1, first, first, active)
        with self.assertRaisesRegex(ValueError, "full replay"):
            history.compare_restore(1, first, dict(first, round="0"), active, expected_round=4)

    def test_size_counts_include_every_detached_pair(self):
        bundle = self.root
        pin = sha256(b"checkpoint").hexdigest()
        (bundle / "checkpoint.bin").write_bytes(b"checkpoint")
        (bundle / "history.bucket").write_bytes(b"bucket")
        for n in (1, 2, 3, 4):
            (bundle / f"{n}.rounds").write_bytes(bytes(n))
        self.assertEqual(history.bundle_sizes(bundle, 4, pin),
                         dict(history_bucket=6, checkpoint=10, certificates=10, total=26))
        with self.assertRaisesRegex(ValueError, "checkpoint"):
            history.bundle_sizes(bundle, 4, "ab" * 32)
        (bundle / "1.rounds").rename(bundle / "5.rounds")
        with self.assertRaisesRegex(ValueError, "export"):
            history.bundle_sizes(bundle, 4, pin)

    def test_prefix_token_binds_committee_checkpoint_and_ordered_evidence(self):
        committee, checkpoint = "11" * 32, "22" * 32
        pairs = [b"first", b"second"]
        token = continuation.prefix_token(committee, checkpoint, pairs)
        for args in [(checkpoint, committee, pairs), ("33" * 32, checkpoint, pairs),
                     (committee, "44" * 32, pairs), (committee, checkpoint, pairs[::-1]),
                     (committee, checkpoint, pairs[:1]), (committee, checkpoint, [b"firstsecond"])]:
            self.assertNotEqual(token, continuation.prefix_token(*args))
        with self.assertRaisesRegex(ValueError, "nonempty"):
            continuation.prefix_token(committee, checkpoint, [])

    def test_suffix_counts_only_new_rounds_but_the_entire_target_index(self):
        for name, value in [("history.index", b"index"), ("suffix.bucket", b"new"),
                            ("checkpoint.bin", b"pin"), ("3.rounds", b"abc"), ("4.rounds", b"x")]:
            (self.root / name).write_bytes(value)
        pins = sha256(b"pin").hexdigest(), sha256(b"index").hexdigest()
        self.assertEqual(continuation.suffix_sizes(self.root, 2, 4, *pins),
                         dict(history_index=5, suffix_bucket=3, checkpoint=3, certificates=4, total=15))
        with self.assertRaisesRegex(ValueError, "strict"):
            continuation.suffix_sizes(self.root, 4, 4, *pins)
        with continuation.changed(self.root / "history.index"):
            with self.assertRaisesRegex(ValueError, "wrong history.index"):
                continuation.suffix_sizes(self.root, 2, 4, *pins)
        (self.root / "3.rounds").rename(self.root / "1.rounds")
        with self.assertRaisesRegex(ValueError, "incomplete"):
            continuation.suffix_sizes(self.root, 2, 4, *pins)

    def test_cli_accepts_positive_heights_and_protects_existing_reports(self):
        output = self.root / "report.json"
        cmd = [sys.executable, "-B", history.__file__, self.root, output]
        for count in ("0", "-1"):
            bad = subprocess.run([*cmd, "--heights", count], capture_output=True)
            self.assertEqual(bad.returncode, 2)
            self.assertIn(b"positive number of heights", bad.stderr)
        short = subprocess.run([*cmd, "--heights", "1"], capture_output=True)
        self.assertIn(b"expected a development setup", short.stderr)
        self.assertFalse(output.exists())
        output.write_bytes(b"previous run")
        join = [sys.executable, "-B", continuation.__file__, self.root, output]
        for invocation in (cmd, join, [*join, "--recovery"]):
            with self.subTest(command=invocation):
                occupied = subprocess.run(invocation, capture_output=True)
                self.assertEqual(occupied.returncode, 2)
                self.assertIn(b"new report", occupied.stderr)
                self.assertEqual(output.read_bytes(), b"previous run")

    def test_schedule_requires_four_real_guarded_signers(self):
        default = Path(__file__).resolve().parents[1] / "hcp-relay-keys/target/debug/hcp-relay-keys"
        keys = os.environ.get("VERTRA_KEYS", str(default))
        pin = bytes([17]) * 32
        for i in range(4):
            node = self.root / f"{i}/node"
            node.mkdir(parents=True)
            (self.root / f"{i}/guard").mkdir()
            subprocess.run([keys, "keygen", node / "seed", self.root / f"{i}.pub"], check=True)
        roster = b"".join((self.root / f"{i}.pub").read_bytes() for i in range(4))
        for i in range(4):
            node = self.root / f"{i}/node"
            (node / "roster").write_bytes(roster)
            for slot in (1, 2):
                (node / f"candidate-{slot}.target").write_bytes(target(pin, slot))
            subprocess.run([keys, "series-init", node, str(i), pin.hex(), node / "roster",
                            self.root / f"{i}/guard"], check=True)
        # The live helper also imports the prover path. This test calls no prover.
        with patch.dict(os.environ, VERTRA_KEYS=keys, VERTRA_ZK=os.environ.get("VERTRA_ZK", "unused")):
            decision = history.certify(self.root, pin.hex(), 1, 2)
        for phase in ("prevote", "precommit"):
            qc = decision / f"{phase}.qc"
            self.assertEqual(qc.read_bytes()[-260::65], bytes(range(4)))
            cmd = [keys, "series-check", node / "roster", pin.hex(), "1", "0", phase]
            subprocess.run([*cmd, node / "candidate-2.target", qc], check=True)
            bad = subprocess.run([*cmd, node / "candidate-1.target", qc], capture_output=True)
            self.assertNotEqual(bad.returncode, 0)
        for i in range(4):
            lock = self.root / f"{i}/node/lock-1-0-2.qc"
            self.assertEqual(lock.read_bytes(), (decision / "prevote.qc").read_bytes())
        # The rollback guard authenticates its original canonical path.
        # Moving both directories must not silently start a new signer.
        original, moved = self.root / "0", self.root / "other"
        original.rename(moved)
        check = subprocess.run([keys, "series-status", moved / "node", moved / "guard"],
                               capture_output=True)
        self.assertNotEqual(check.returncode, 0)
        self.assertIn(b"rollback guard mismatch", check.stderr)


if __name__ == "__main__":
    unittest.main()
