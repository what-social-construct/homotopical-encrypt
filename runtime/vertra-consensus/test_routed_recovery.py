"""Control the budget boundary and exercise both pinned loopback mirrors."""

from contextlib import ExitStack
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import bundle
from piece_run import client
import pieces
from recovery import prefix_token
from routed_recovery import (LIMIT, CHUNK, check_spend, checked_downloads, checked_pair,
                             checked_prefix, cold_fetch, piece_sizes, retain_prefix,
                             reservation_boundary, restart_download)


def example_pair(number, *, precommit=None, phase=1, count=3):
    """Synthetic headers and placeholder shares, used only for format and pin tests."""
    def certificate(r, tag):
        shares = b"".join(bytes([i]) + b"s" * 64 for i in range(count))
        return b"VERTRA_QC_V1" + r.to_bytes(8, "big") + bytes([tag]) + shares

    pv = certificate(number, 0)
    pc = certificate(number if precommit is None else precommit, phase)
    return b"".join(bytes((1, b)) for b in pv) + b"\x00" + pc


def example_row(height, number, checkpoint):
    return dict(history=sha256(bytes([height])).hexdigest(), round=str(number),
                checkpoint=sha256(checkpoint).hexdigest(), height=str(height),
                state="88" * 32, live=str(height + 1), spent="0" if height == 1 else "0,2")


class RoutedRecoveryTest(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(TemporaryDirectory()))
        self.export = self.root / "export"
        self.export.mkdir()
        self.originals = {
            "checkpoint.bin": b"c" * 1124, "history.index": b"i" * 162,
            "suffix.bucket": b"".join(bytes([i]) * CHUNK for i in range(6)) + b"b" * 972,
            "2.rounds": b"r" * 649,
        }
        for key, data in self.originals.items():
            (self.export / key).write_bytes(data)
        self.pin = sha256(self.originals["checkpoint.bin"]).hexdigest()

    def test_certificate_round_is_checked_in_both_phases(self):
        path = self.root / "first.rounds"
        for count in (3, 4):
            valid = example_pair(6, count=count)
            path.write_bytes(valid)
            self.assertEqual(checked_pair(path, 6), valid)
        for invalid in (example_pair(5, precommit=6), example_pair(6, precommit=5),
                        example_pair(6, phase=0), valid[:-1], b"\x02" + valid[1:]):
            path.write_bytes(invalid)
            with self.assertRaises(ValueError):
                checked_pair(path, 6)

    def test_retain_pin_and_round_before_successor(self):
        defaults = {key: "unused" for key in ("VERTRA_KEYS", "VERTRA_ZK") if key not in os.environ}
        self.stack.enter_context(patch.dict(os.environ, defaults))
        from routed import publish
        home = self.root / "reader"
        local = home / "store"
        folder = self.root / "v0/bundle-1"
        folder.mkdir(parents=True)
        pin, pair = "11" * 32, example_pair(6)
        first = example_row(1, 6, b"old")
        (folder / "1.rounds").write_bytes(pair)
        (folder / "checkpoint.bin").write_bytes(b"old")
        (folder / "history.bucket").write_bytes(b"history")
        publish(self.root, folder)  # Already available to the issuer.
        mirror = self.root / "mirror-0/public"
        source = Mock()
        source.get.side_effect = lambda client, keys, address: (mirror / address.hex()).read_bytes()
        self.stack.enter_context(patch("bundle.sources", return_value=[source]))

        # Isolate the Python checks from proof setup. The full routed exercise
        # creates these files and the receipt using the real Lean reader.
        (local / "objects").mkdir(parents=True)
        (local / "objects" / first["history"]).write_bytes(b"\x01")
        (local / "objects" / first["checkpoint"]).write_bytes(b"old")
        evidence = local / (first["history"] + ".rounds")
        evidence.write_bytes(pair)
        (local / "public-history").write_bytes(bytes.fromhex(first["history"]))
        token = prefix_token(pin, first["checkpoint"], [pair])
        result = " ".join(f"{k}={v}" for k, v in first.items())
        with patch("routed_recovery.Validator") as validator:
            worker = validator.return_value.__enter__.return_value
            worker.command.side_effect = ["", result.replace("round=6", "round=5")]
            with self.assertRaisesRegex(ValueError, "decision round"):
                checked_prefix(home, pin, first, folder, expected_round=6)
            worker.command.side_effect = ["", result, token]
            receipt = retain_prefix(self.root, pin, first)
        self.assertEqual(receipt.confirm(home, pin, first, 6), pair)
        self.assertNotIn(token, repr(receipt))
        self.assertEqual(source.get.call_count, 3)
        for committee, row in (("22" * 32, first), (pin, dict(first, round="5")),
                               (pin, dict(first, checkpoint="00" * 32))):
            with self.assertRaisesRegex(ValueError, "changed"):
                receipt.confirm(home, committee, row, 6)
        evidence.rename(local / "saved.rounds")
        evidence.write_bytes(pair)
        with self.assertRaisesRegex(ValueError, "changed"):
            receipt.confirm(home, pin, first, 6)

    def test_cold_and_warm_inputs_agree_before_activation(self):
        local, full = self.root / "store", self.root / "full"
        local.mkdir()
        full.mkdir()
        first, second = example_row(1, 6, b"old"), example_row(2, 1, self.originals["checkpoint.bin"])
        pair1, pair2 = example_pair(6), example_pair(1)
        (local / (first["history"] + ".rounds")).write_bytes(pair1)
        (full / "1.rounds").write_bytes(pair1)
        (full / "2.rounds").write_bytes(pair2)
        (full / "checkpoint.bin").write_bytes(self.originals["checkpoint.bin"])
        (self.export / "2.rounds").write_bytes(pair2)
        args = local, first, second, self.export, full
        self.assertEqual(checked_downloads(*args, expected_first_round=6), [pair1, pair2])
        self.assertEqual(checked_downloads(*args), [pair1, pair2])
        for name, wrong in (("1.rounds", example_pair(5)), ("1.rounds", pair1[:-1] + b"x"),
                            ("2.rounds", pair2[:-1] + b"x"), ("checkpoint.bin", b"wrong")):
            path = full / name
            original = path.read_bytes()
            path.write_bytes(wrong)
            with self.assertRaises(ValueError):
                checked_downloads(*args, expected_first_round=6)
            path.write_bytes(original)

    def test_one_issuance_and_one_replacement(self):
        mirror = self.root / "public"
        refs = pieces.pack(self.export, 2, 1, CHUNK, mirror)
        order = [p for rec in refs["objects"].values() for p in rec["pieces"]]
        partial = {k: (mirror / k).stat().st_size for k in order[:4]}
        raw = pieces.encode(refs)
        size = sum(map(len, self.originals.values()))
        initial = sum(partial.values())

        def state(reserved):
            return dict(limit_bytes=LIMIT, metadata_bytes=len(raw), inventory_sha256=sha256(raw).hexdigest(),
                        reserved_bytes=reserved, spent_bytes=reserved+len(raw),
                        remaining_bytes=LIMIT-reserved-len(raw))

        before = state(initial)
        stats = dict(budget=state(size+100), payload_bytes=size, network_bytes=size+100-initial,
                     network_pieces=len(order)-3, metadata_bytes=len(raw), pieces=len(order))
        result = check_spend(refs, partial, *order[:2], before, stats)
        self.assertEqual(result["repaired_bytes"], 100)
        with self.assertRaises(ValueError):
            check_spend(refs, partial, *order[:2], before, dict(stats, pieces=len(order) + 1))
        for key in stats["budget"]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                wrong = deepcopy(stats)
                wrong["budget"][key] = None
                check_spend(refs, partial, *order[:2], before, wrong)
        with self.assertRaises(ValueError):
            check_spend(refs, partial, *order[:2], state(initial-1), stats)
        with self.assertRaises(ValueError):
            check_spend(refs, partial, *order[:2], before, dict(stats, network_bytes=size))

    def test_first_request_order_counts_a_shared_piece_once(self):
        path = self.export / "suffix.bucket"
        path.write_bytes(b"c" * CHUNK + path.read_bytes())
        refs = pieces.pack(self.export, 2, 1, CHUNK, self.root / "mirror")
        sizes = piece_sizes(json.loads(pieces.encode(refs)))
        self.assertEqual(next(iter(sizes)), refs["objects"]["checkpoint.bin"]["pieces"][0])
        self.assertEqual(sum(sizes.values()), sum(map(len, self.originals.values())))

    def test_pinned_resume_and_separate_full_download(self):
        defaults = {key: "unused" for key in ("VERTRA_KEYS", "VERTRA_ZK") if key not in os.environ}
        self.stack.enter_context(patch.dict(os.environ, defaults))
        from live import Providers, stop
        servers = Providers(self.root, self.stack)
        home = client(self.root, servers, 4)
        (home / "store").mkdir()
        (home / "store/public-history").write_bytes(b"x" * 32)
        refs = [pieces.pack(self.export, 2, 1, CHUNK, directory) for directory in servers.paths]
        self.assertEqual(*refs)
        full = self.root / "full"
        full.mkdir()
        for key in bundle.names(2):
            (full / key).write_bytes(self.originals.get(key, key.encode()))
        servers.publish(full)
        dest, receipt = restart_download(home, refs[0], self.pin, servers.processes, servers.paths[1])
        self.assertEqual({p.name: p.read_bytes() for p in dest.iterdir()}, self.originals)
        self.assertEqual((home / "store/public-history").read_bytes(), b"x" * 32)
        self.assertIsNotNone(servers.processes[0].poll())
        self.assertEqual(receipt["network_bytes"], sum(map(len, self.originals.values())) + 100)
        self.assertEqual(receipt["budget"]["spent_bytes"], receipt["network_bytes"] + receipt["metadata_bytes"])
        self.assertEqual(receipt["budget"]["limit_bytes"], LIMIT)
        # The funded runner obtains these from the independently checked
        # height-one reader. Here only the receiver and mirrors are real.
        committee, evidence = "11" * 32, b"retained pair"
        first = dict(checkpoint=sha256(b"prior").hexdigest(), history=(b"x" * 32).hex())
        local = home / "store"
        (local / "objects").mkdir()
        for name, data in (("checkpoint", b"prior"), ("history", b"prior index")):
            (local / "objects" / first[name]).write_bytes(data)
        (local / (first["history"] + ".rounds")).write_bytes(evidence)
        token = prefix_token(committee, first["checkpoint"], [evidence])
        args = home, refs[0], committee, first, dict(checkpoint=self.pin)
        with self.assertRaisesRegex(ValueError, "prefix token"):
            reservation_boundary(*args, "00" * 32, dest, servers.processes, servers.paths[1])
        exact, report = reservation_boundary(*args, token, dest, servers.processes, servers.paths[1])
        self.assertEqual({p.name: p.read_bytes() for p in exact.iterdir()}, self.originals)
        self.assertFalse((home / "short/extension").exists())
        self.assertEqual((local / "public-history").read_bytes(), b"x" * 32)
        total = sum(map(len, self.originals.values()))
        required = total + len(pieces.encode(refs[0])) + CHUNK
        self.assertEqual(report["required_bytes"], required)
        self.assertEqual(report["forfeited_bytes"], CHUNK)
        self.assertTrue(report["prefix_unchanged"])
        for name, gap in (("exact", 0), ("short", 1)):
            row = report[name]
            self.assertEqual(row["cached_after_exit_bytes"], 0)
            self.assertEqual(row["after_exit"]["remaining_bytes"], total - gap)
            self.assertEqual(row["budget"]["limit_bytes"], required - gap)
            self.assertEqual(row["final_piece_requested"], gap == 0)
        self.assertEqual(report["exact"]["budget"]["remaining_bytes"], 0)
        self.assertEqual(report["short"]["budget"]["remaining_bytes"], len(self.originals["2.rounds"]) - 1)
        self.assertEqual(report["short"]["retry_provider_calls"], 0)
        self.assertTrue(report["short"]["retry_budget_unchanged"])
        cold, counts = cold_fetch(home, "cold", bundle.index(full, 2), self.pin, 2)
        stop(servers.processes[1])
        self.assertEqual(bundle.index(full, 2), bundle.index(cold, 2))
        self.assertEqual(counts["network_bytes"], sum(p.stat().st_size for p in full.iterdir()))


if __name__ == "__main__":
    unittest.main()
