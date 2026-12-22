"""Replay and tamper tests over one real two-height loopback interruption."""

from contextlib import ExitStack
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import MagicMock, patch

import precommit
from precommit_report import analyze


class DirectedGate(unittest.TestCase):
    def setUp(self):
        self.gate = precommit.Precommit()
        self.gate.held = {}
        self.listener = MagicMock()
        self.gate.links = {(3, 2): self.listener}
        self.gate.until = MagicMock(return_value={"frame": sha256(b"retry").hexdigest()})

    def attempt(self, stream):
        source = MagicMock()
        source.__enter__.return_value.makefile.return_value = stream
        return source, None

    def test_expired_connections_never_supply_the_held_packet(self):
        packet = (5).to_bytes(4, "big") + b"retry"
        reset = MagicMock()
        reset.__enter__.return_value.read.side_effect = [packet[:4], packet[4:], ConnectionResetError()]
        self.listener.accept.side_effect = [
            ConnectionAbortedError(), self.attempt(BytesIO()), self.attempt(reset),
            self.attempt(BytesIO(packet[:4] + b"stale")), self.attempt(BytesIO(packet))]
        self.gate.hold(3, 2, "retry")
        self.assertEqual(self.listener.accept.call_count, 5)
        self.assertEqual(self.gate.held, {(3, 2, "retry"): b"retry"})
        with self.assertRaisesRegex(ValueError, "already held"):
            self.gate.hold(3, 2, "retry")

    def test_incomplete_or_trailing_bytes_still_fail(self):
        packet = (5).to_bytes(4, "big") + b"retry"
        for raw in (packet[:1], packet[:-2], packet + b"!"):
            self.listener.accept.return_value = self.attempt(BytesIO(raw))
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                self.gate.hold(3, 2, "retry")
            self.assertFalse(self.gate.held)


class LockedPrecommit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=precommit.KEYS))
        cls.public = Path(stack.enter_context(TemporaryDirectory())) / "evidence"
        cls.result = precommit.run(cls.public)
        cls.pin = sha256((cls.public / "roster").read_bytes()).hexdigest()

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = copytree(self.public, Path(folder.name) / "copy")

    def rejected(self, name, change):
        path = self.root / name
        original = path.read_bytes()
        try:
            path.write_bytes(change(original))
            with self.subTest(name=name), self.assertRaises(ValueError):
                analyze(self.root, self.pin)
        finally:
            path.write_bytes(original)

    def rows(self, change):
        def encode(raw):
            rows = [json.loads(line) for line in raw.splitlines()]
            change(rows)
            return b"".join((json.dumps(row, separators=(",", ":")) + "\n").encode() for row in rows)
        return encode

    def test_same_share_in_different_frames(self):
        report = self.root / "precommit.json"
        expected = report.read_bytes()
        report.unlink()  # Recompute without the answer or any private home.
        result = analyze(self.root, self.pin)
        self.assertEqual(expected, (json.dumps(result, indent=2) + "\n").encode())
        self.assertEqual(result["support_after_retry"], [[1, 3], [2, 3]])
        self.assertEqual(result["matched_receipts"], 14)
        self.assertNotEqual(result["original_frame"], result["recovered_frame"])
        a, b = [(self.root / "frames" / name).read_bytes() for name in ("precommit-3", "retry")]
        self.assertEqual(len(a) - len(b), 69)
        self.assertEqual(a[-129:-64], b[-129:-64])
        self.assertEqual(sha256(b[-129:-64]).hexdigest(), result["precommit_sha256"])
        self.assertEqual(result, self.result)
        with self.assertRaises(FileExistsError):
            precommit.run(self.root)

    def test_approval_and_both_quorum_pairs(self):
        with self.assertRaisesRegex(ValueError, "roster approval"):
            analyze(self.root, "ff" * 32)
        for name in ("roster", "lock.qc", "1-prevote.qc", "1-precommit.qc", "2-prevote.qc",
                     "2-precommit.qc", "frames/prevote-1", "frames/retry", "frames/decide"):
            self.rejected(name, lambda raw: raw[:-1] + bytes([raw[-1] ^ 1]))
        self.rejected("2-precommit.qc", lambda raw: raw[:-65] + raw[-130:-65])

    def test_envelope_or_other_share_cannot_substitute(self):
        for path in ("precommit-3", "precommit-2"):
            self.rejected("frames/retry", lambda _: (self.root / "frames" / path).read_bytes())
        self.rejected("frames/precommit-3", lambda raw: raw[:-129] + bytes(65) + raw[-64:])

    def test_missing_first_send_and_missing_retry(self):
        def remove(rows, frame):
            rows.remove(next(e for e in rows if e["event"] == "send" and e["peer"] == 1
                             and e["frame"] == self.result[frame]))
        self.rejected("interrupted.jsonl", self.rows(lambda r: remove(r, "original_frame")))
        self.rejected("v3.jsonl", self.rows(lambda r: remove(r, "recovered_frame")))
        self.rejected("v2.jsonl", self.rows(lambda r: r.remove(next(
            e for e in r if e["event"] == "accept" and e["frame"] == self.result["recovered_frame"]))))

    def test_duplicate_and_first_receipt_cannot_trade_places(self):
        def change(rows, field, value):
            event = next(e for e in rows if e["event"] == "precommit_support"
                         and e["frame"] == self.result["recovered_frame"])
            event[field] = value
        for voter, key, value in ((1, "before", [1]), (1, "after", [1, 3, 3]), (1, "before", [True, 3]),
                                  (1, "unchanged", 1), (2, "after", [1, 2, 3]), (2, "retained", False),
                                  (2, "ballot_digest", self.result["lock_sha256"])):
            self.rejected(f"v{voter}.jsonl", self.rows(lambda r: change(r, key, value)))

    def test_restart_requires_the_same_lock_and_a_new_process(self):
        self.rejected("v3.jsonl", self.rows(lambda r: r[1].update(valid_digest="55" * 32)))
        self.rejected("v3.jsonl", self.rows(lambda r: r[1].update(fresh=True)))
        self.rejected("v3.jsonl", self.rows(lambda r: r[2].update(event="prevote")))
        for key, val in (("unchanged_reservation", False), ("cache_removed", False),
                         ("conflict_refused", False), ("corrupt_lock_refused", False),
                         ("missing_lock_refused", False), ("resumed_pid", self.result["restart"]["interrupted_pid"])):
            self.rejected("restart.json", lambda raw: json.dumps({**json.loads(raw), key: val}).encode())


if __name__ == "__main__":
    unittest.main()
