"""Replay one staggered loopback capture using only its public evidence."""

from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from precommit import KEYS
import staggered
from staggered_report import analyze


class StaggeredTransport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=KEYS))
        cls.public = Path(stack.enter_context(TemporaryDirectory())) / "public"
        cls.result = staggered.run(cls.public)
        cls.pin = sha256((cls.public / "roster").read_bytes()).hexdigest()

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = copytree(self.public, Path(folder.name) / "copy")
        (self.root / "staggered.json").unlink()

    def rows(self, name):
        return [json.loads(line) for line in (self.root / name).read_bytes().splitlines()]

    def rejected(self, name, replacement):
        path = self.root / name
        original = path.read_bytes()
        try:
            path.write_bytes(replacement)
            with self.subTest(name=name), self.assertRaises(ValueError):
                analyze(self.root, self.pin)
        finally:
            path.write_bytes(original)

    def reject_rows(self, name, rows):
        self.rejected(name, b"".join((json.dumps(row, separators=(",", ":")) + "\n").encode()
                                     for row in rows))

    def test_retry_between_deadlines_then_fresh_agreement(self):
        expected = {"roster", "lock.qc", "interrupted.jsonl", "staggered.json", "frames",
                    "frames/precommit-3", "frames/retry", "frames/decide"}
        expected.update(f"v{i}.jsonl" for i in range(4))
        expected.update(f"frames/prevote-{i}" for i in (1, 2, 3))
        for phase in ("prevote", "precommit"):
            expected.update(f"{h}-{phase}.qc" for h in (1, 2))
            expected.update(f"frames/r2-{phase}-{i}" for i in (1, 2, 3))
        self.assertEqual({str(p.relative_to(self.public)) for p in self.public.rglob("*")}, expected)

        result = analyze(self.root, self.pin)
        self.assertEqual(result, self.result)
        self.assertEqual((self.public / "staggered.json").read_bytes(),
                         (json.dumps(result, indent=2) + "\n").encode())
        self.assertEqual(result["schema"], "vertra-staggered-v1")
        self.assertEqual(result["rounds"], [6, 2])
        self.assertEqual((result["matched_receipts"], result["signed_frames"]), (21, 12))
        stale = [e["round_elapsed_ns"] for e in self.rows("v1.jsonl") if e["event"] == "stale_precommit"]
        self.assertEqual(len(stale), 2)
        self.assertEqual(result["stale_after_entry_ns"], stale)
        first = [e for e in self.rows("v2.jsonl") if e["round"] == 1]
        cast, = [e for e in first if e["event"] == "precommit"]
        live, = [e for e in first if e["event"] == "precommit_support"]
        margin = cast["elapsed_ns"] - cast["cost_ns"] + 7_000_000_000 - live["elapsed_ns"]
        self.assertEqual(result["support_before_deadline_ns"], margin)
        self.assertGreater(min(*stale, margin), 0)

    def test_roster_certificates_and_signed_frames(self):
        with self.assertRaises(ValueError):
            analyze(self.root, "ff" * 32)
        for name in ("roster", "1-prevote.qc", "2-precommit.qc", "frames/retry",
                     "frames/r2-prevote-2", "frames/decide"):
            raw = (self.root / name).read_bytes()
            self.rejected(name, raw[:-1] + bytes([raw[-1] ^ 1]))
        self.rejected("2-prevote.qc", (self.root / "lock.qc").read_bytes())

    def test_round_two_prevotes_cannot_replace_precommits(self):
        (self.root / "2-precommit.qc").write_bytes((self.root / "2-prevote.qc").read_bytes())
        with self.assertRaisesRegex(ValueError, r"invalid 2-precommit\.qc"):
            analyze(self.root, self.pin)

    def test_ordinary_timer_and_strict_deadline(self):
        interrupted = self.rows("interrupted.jsonl")
        interrupted[0]["precommit_timeout_ns"] = 600_000_000_000
        self.reject_rows("interrupted.jsonl", interrupted)
        # Preserve the local clock relationships but move support exactly to the cutoff.
        rows = self.rows("v2.jsonl")
        live = next(e for e in rows if e["event"] == "precommit_support")
        for key in ("monotonic_ns", "elapsed_ns", "round_elapsed_ns", "wall_ns"):
            live[key] += self.result["support_before_deadline_ns"]
        self.reject_rows("v2.jsonl", rows)

    def test_process_clocks_and_directed_sends(self):
        rows = self.rows("v1.jsonl")
        stale = next(e for e in rows if e["event"] == "stale_precommit")
        stale["round_elapsed_ns"] += 1
        self.reject_rows("v1.jsonl", rows)
        rows = self.rows("v2.jsonl")
        cast = next(e for e in rows if e["event"] == "precommit")
        cast["cost_ns"] = cast["round_elapsed_ns"] + 1
        self.reject_rows("v2.jsonl", rows)
        rows = self.rows("v3.jsonl")
        send = next(e for e in rows if e["event"] == "send" and e["peer"] == 1)
        send["peer"] = 2
        self.reject_rows("v3.jsonl", rows)
        rows = self.rows("v0.jsonl")
        next(e for e in rows if e["event"] == "decide")["via"] = "votes"
        self.reject_rows("v0.jsonl", rows)

    def test_receivers_and_distinct_catchup_reports(self):
        rows = self.rows("v1.jsonl")
        rows.remove(next(e for e in rows if e["event"] == "stale_precommit"))
        self.reject_rows("v1.jsonl", rows)
        rows = self.rows("v2.jsonl")
        next(e for e in rows if e["event"] == "precommit_support")["after"] = [1, 2, 3]
        self.reject_rows("v2.jsonl", rows)
        rows = self.rows("v3.jsonl")
        jump = next(e for e in rows if e["event"] == "catchup")
        jump["reports"][1] = jump["reports"][0]
        self.reject_rows("v3.jsonl", rows)


if __name__ == "__main__":
    unittest.main()
