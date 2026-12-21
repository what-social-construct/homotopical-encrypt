"""Check the three-reader comparison, including a real stopped download over loopback."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import bundle
import pieces
import piece_run


class PieceRunTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        (root / "replica-1").mkdir()
        (root / "replica-1/public-history").write_bytes(b"A" * 32)
        self.rows = [{"checkpoint": "00" * 32}]
        for h, prior, name in [(2, 1, "export-2"), (3, 2, "export-3"),
                               (3, 1, "export-span"), (3, None, "bundle-3")]:
            folder = root / name
            folder.mkdir()
            for field in bundle.names(h, after_height=prior):
                data = (bytes([h]) + field.encode()) * 4
                if field == "checkpoint.bin":
                    data = bytes([h]) * 1130
                if field.endswith(".bucket"):
                    # Exercise duplicate content at nonadjacent offsets.
                    data = b"a" * 1024 + b"b" * 1024 + b"a" * 1024 + b"tail"
                (folder / field).write_bytes(data)
            if name.startswith("export-") and name != "export-span":
                refs = bundle.index(folder, h, after_height=prior)
                self.rows.append(dict(checkpoint=refs["objects"]["checkpoint.bin"]))

    def test_counts_distinct_bytes_and_one_replacement(self):
        mirror = self.root / "mirror"
        refs = pieces.pack(self.root / "export-span", 3, 1, 1024, mirror)
        sizes = piece_run.cache_sizes(mirror)
        first = refs["objects"]["checkpoint.bin"]["pieces"]
        names = first + [refs["objects"][k]["pieces"][0] for k in ("history.index", "suffix.bucket")]
        partial = {k: sizes[k] for k in names}
        network = sum(sizes.values()) - sum(partial.values()) + sizes[first[1]]
        payload = sum(v["size"] for v in refs["objects"].values())
        count = sum(len(v["pieces"]) for v in refs["objects"].values())
        resumed = dict(pieces=count, payload_bytes=payload, metadata_bytes=len(pieces.encode(refs)),
                       network_bytes=network, cached_bytes=payload-network, network_pieces=len(sizes)-3,
                       cached_pieces=count-len(sizes)+3)
        result = piece_run.account(refs, partial, first[1], resumed)
        self.assertEqual(result["network_bytes"], sum(sizes.values()) + 106)
        self.assertEqual(result["pieces"], result["distinct_pieces"] + 1)
        for field in resumed:
            with self.subTest(field=field), self.assertRaises(ValueError):
                piece_run.account(refs, partial, first[1], {**resumed, field: resumed[field]+1})
        with self.assertRaises(ValueError):
            piece_run.account(refs, {**partial, first[0]: 1}, first[1], resumed)

    def test_no_replacement_of_reports_or_observation_directories(self):
        report = self.root / "report"
        report.write_bytes(b"previous")
        cmd = [sys.executable, "-B", piece_run.__file__, self.root]
        for path, obs in [(report, ""), (self.root/"other", str(self.root)),
                          (self.root/"other", str(self.root/"other"))]:
            trial = subprocess.run([*cmd, path], env=dict(os.environ, VERTRA_ENTRY_REPORTS=obs),
                                   capture_output=True)
            self.assertEqual(trial.returncode, 2)
            self.assertIn(b"new ", trial.stderr)
        self.assertEqual(report.read_bytes(), b"previous")
        self.assertFalse((self.root / "other").exists())

    def test_wrong_committee_stops_before_mirror_or_ledger(self):
        timing = dict(schema="vertra-stair-v1", committee="ff"*32, round=5, jumps=[4, 5], slot=2)
        with self.assertRaisesRegex(ValueError, "committee"):
            piece_run.compare(self.root, "ab"*32, self.rows, timing, {}, "cd"*32)

    def test_restarted_client_and_real_mirror_loss(self):
        # These two programs are never invoked by the transfer-only test.
        defaults = {key: "unused" for key in ("VERTRA_KEYS", "VERTRA_ZK") if key not in os.environ}
        with patch.dict(os.environ, defaults):
            result = piece_run.deliver(self.root, self.rows)
        self.assertTrue(result["providers_offline"])
        counts = result["pieces"]
        self.assertEqual(counts["repaired_bytes"], 106)
        self.assertEqual(counts["before_exit_bytes"] + counts["resumed_bytes"], counts["network_bytes"])
        self.assertEqual(counts["payload_bytes"] + 106 - 1024, counts["network_bytes"])
        self.assertEqual((self.root / "replica-1/public-history").read_bytes(), b"A" * 32)
        self.assertEqual(bundle.index(self.root / "received/span", 3, after_height=1),
                         bundle.index(self.root / "export-span", 3, after_height=1))


if __name__ == "__main__":
    unittest.main()
