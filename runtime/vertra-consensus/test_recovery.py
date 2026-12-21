"""Fast driver tests. Add --lean-probe from lean/ under lake env for both real exits."""

from hashlib import sha256
from pathlib import Path
from subprocess import CompletedProcess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import recovery
from recovery import prefix_token
from validator import Rejected


PIN = "44" * 32
TARGET = dict(height="3", round="0", live="6", spent="0,2,3",
              history="11" * 32, checkpoint="22" * 32, state="33" * 32)


class RecoveryTest(unittest.TestCase):
    def test_recovery_receipt_requires_exact_fields_and_decision(self):
        status = " ".join(f"{key}={value}" for key, value in TARGET.items())
        for action in ("published", "already-active"):
            reply = f"recovery={action} {status}"
            self.assertEqual(recovery.checked_reply(reply, TARGET), action)
            with self.assertRaises(ValueError):
                recovery.checked_reply(reply, {**TARGET, "checkpoint": PIN})
            for extra in (" recovery=published", " height=3", " unexpected=yes"):
                with self.assertRaises(ValueError):
                    recovery.checked_reply(reply + extra, TARGET)
        for bad in (status, "recovery=retry " + status, "recovery=published", "truncated"):
            with self.assertRaises(ValueError):
                recovery.checked_reply(bad, TARGET)

    def test_two_publish_replies_cannot_pass_as_a_duplicate_confirmation(self):
        prior = dict(height="2", history="55" * 32, checkpoint="66" * 32)
        status = " ".join(f"{key}={value}" for key, value in TARGET.items())
        with TemporaryDirectory() as directory, patch.object(recovery, "Validator") as worker:
            source = Path(directory)
            (source / "objects").mkdir()
            (source / "public-history").write_bytes(bytes.fromhex(prior["history"]))
            for key in ("history", "checkpoint"):
                (source / "objects" / prior[key]).write_bytes(key.encode())
            (source / (prior["history"] + ".rounds")).write_bytes(b"pair")
            command = worker.return_value.__enter__.return_value.command
            command.side_effect = lambda op, *args: PIN if op == "pin" else "recovery=published " + status
            with self.assertRaisesRegex(ValueError, "publish only once"):
                recovery.duplicate_retries(source, PIN, source, prior, PIN, source, TARGET)
            self.assertEqual(sum(c.args[0] == "recover-suffix" for c in command.call_args_list), 2)

    def test_failed_command_cannot_authorize_a_second_attempt(self):
        worker = Mock()
        for error in (Rejected("corrupt target"), TimeoutError(), RuntimeError()):
            worker.reset_mock()
            worker.command.side_effect = error
            with self.assertRaises((ValueError, TimeoutError, RuntimeError)):
                recovery.refuse(worker, "prefix token", "inputs")
            worker.command.assert_called_once_with("recover-suffix", "inputs")

    def test_wrong_exit_or_normal_unwind_is_not_an_interruption(self):
        for code, stdout in [(0, ""), (1, ""), (82, ""), (81, "unwound\n")]:
            with patch("recovery.subprocess.run", return_value=CompletedProcess([], code, stdout, "")):
                with self.assertRaises(RuntimeError):
                    recovery.interrupt("before", "probe")

    def test_stale_token_and_identical_evidence_replacement(self):
        with TemporaryDirectory() as directory:
            store = Path(directory)
            (store / "objects").mkdir()
            rows, pairs = [], []
            for i in (1, 2, 3):
                row = {k: sha256(f"{k}{i}".encode()).hexdigest() for k in ("checkpoint", "history")}
                for name in row.values():
                    (store / "objects" / name).write_bytes(name.encode())
                pair = store / (row["history"] + ".rounds")
                pairs.append(f"evidence {i}".encode())
                pair.write_bytes(pairs[-1])
                rows.append(row)
            current = prefix_token(PIN, rows[1]["checkpoint"], pairs[:2])
            stale = prefix_token(PIN, rows[0]["checkpoint"], pairs[:1])
            recovery.check_anchor(store, PIN, rows[:2], current)
            with self.assertRaises(ValueError):
                recovery.check_anchor(store, PIN, rows[:2], stale)
            before = recovery.retained(store, rows)
            other = store / "replacement"
            other.write_bytes(pair.read_bytes())
            other.replace(pair)
            self.assertNotEqual(recovery.retained(store, rows), before)


if __name__ == "__main__":
    if "--lean-probe" in sys.argv:
        sys.argv.remove("--lean-probe")
        for point in ("before", "after"):
            print(f"{point} activation exited {recovery.interrupt(point, 'probe')}", flush=True)
    unittest.main()
