"""Offline piece codec and process-restart checks. No network or proof setup."""

from copy import deepcopy
from hashlib import sha256
import json
import multiprocessing
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import bundle
import objects
import pieces


def stop_child(home, dest, mirror, refs, pin, budget=None, during_get=False):
    """Exit just after the fourth real cache installation in a fresh process."""
    original = objects.obtain
    source = Mock()
    def get(client, keys, address):
        if during_get:
            os._exit(74)
        return objects.read(mirror, address)

    source.get.side_effect = get

    def obtain(*args):
        data = original(*args)
        if source.get.call_count == 4:
            os._exit(73)
        return data

    with patch.object(pieces, "sources", return_value=[source]), patch.object(objects, "obtain", obtain):
        pieces.fetch(home, 4, refs, 3, 1, pin, dest, budget=budget)


def simultaneous(home, dest, mirror, refs, pin, budget, barrier):
    source = Mock()
    source.get.side_effect = lambda client, keys, address: objects.read(mirror, address)
    with patch.object(pieces, "sources", return_value=[source]):
        barrier.wait(10)
        result = pieces.fetch(home, 4, refs, 3, 1, pin, dest, budget=budget)
    dest.with_suffix(".stats").write_text(json.dumps(result))


class PieceTest(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.home = root = Path(scratch.name)
        self.export, self.mirror, self.dest = root / "sent", root / "mirror", root / "received"
        self.export.mkdir()
        block = bytes(range(256))
        self.files = {"checkpoint.bin": b"x"*300, "history.index": b"i"*161,
                      "suffix.bucket": block + b"y"*256 + block + b"tail",
                      "2.rounds": b"a"*300, "3.rounds": b"b"*301}
        for name, data in self.files.items():
            (self.export / name).write_bytes(data)
        self.refs = pieces.pack(self.export, 3, 1, 256, self.mirror)
        self.pin = sha256(self.files["checkpoint.bin"]).hexdigest()
        self.total = sum(map(len, self.files.values()))
        self.metadata = len(pieces.encode(self.refs))
        self.minimum = self.metadata + self.total - 256  # one repeated piece
        self.cache = root / "recovery/objects"
        self.source = Mock()
        self.source.get.side_effect = lambda client, keys, address: objects.read(self.mirror, address)
        lookup = patch.object(pieces, "sources", return_value=[self.source])
        self.lookup = lookup.start()
        self.addCleanup(lookup.stop)

    def fetch(self, refs=None, pin=None, budget=None):
        return pieces.fetch(self.home, 4, refs if refs is not None else self.refs, 3, 1,
                            pin if pin is not None else self.pin, self.dest, budget=budget)

    def status(self):
        return pieces.budget_status(self.home, 3, 1, self.pin)

    def test_index_cli_is_canonical_and_measures_metadata_separately(self):
        raw = subprocess.check_output([sys.executable, "-B", pieces.__file__, "index",
                                       self.export, "3", "1", "256", self.mirror])
        self.assertEqual(raw, pieces.encode(self.refs))
        path = self.home / "inventory"
        path.write_bytes(raw)
        stats = self.fetch(pieces.inventory(path))
        self.assertEqual(stats["metadata_bytes"], len(raw))
        self.assertEqual(stats["payload_bytes"], self.total)
        self.assertEqual(stats["pieces"], 11)
        self.assertEqual(stats["network_pieces"], 10)
        self.assertEqual(stats["cached_pieces"], 1)
        self.assertEqual(stats["network_bytes"], self.total - 256)
        self.assertEqual(stats["cached_bytes"], 256)
        self.assertEqual(stats["index"], bundle.index(self.export, 3, after_height=1))
        self.assertEqual(stats["index"], bundle.index(self.dest, 3, after_height=1))
        self.assertEqual({p.name for p in self.mirror.iterdir()},
                         {d for r in self.refs["objects"].values() for d in r["pieces"]})
        self.dest = self.home / "from-cache"
        self.source.get.reset_mock()
        retry = self.fetch()
        self.assertEqual((retry["network_bytes"], retry["cached_bytes"]), (0, self.total))
        self.source.get.assert_not_called()

    def interrupt(self, budget=None, during_get=False):
        child = multiprocessing.get_context("spawn").Process(
            target=stop_child, args=(self.home, self.dest, self.mirror, self.refs, self.pin, budget, during_get))
        child.start()
        child.join(15)
        if child.is_alive():
            child.kill()
            child.join()
            self.fail("piece worker did not reach interruption")
        self.assertEqual(child.exitcode, 74 if during_get else 73)
        self.assertFalse(self.dest.exists())

    def test_fresh_process_interrupt_then_repair_only_bad_or_missing_pieces(self):
        self.interrupt()
        self.assertEqual(len(list(self.cache.iterdir())), 4)
        # Remove a good copy from the mirror, corrupt the cached index,
        # and keep the first verified piece of the partially downloaded bucket.
        refs = self.refs["objects"]
        (self.mirror / refs["checkpoint.bin"]["pieces"][0]).unlink()
        (self.cache / refs["history.index"]["pieces"][0]).write_bytes(b"bad")
        stats = self.fetch()
        self.assertEqual(self.source.get.call_args_list[0].args[2].hex(), refs["history.index"]["sha256"])
        self.assertEqual(stats["cached_bytes"], 300 + 2*256)
        self.assertEqual(stats["network_bytes"], self.total - stats["cached_bytes"])
        self.assertEqual(stats["network_pieces"], len(self.source.get.call_args_list))
        self.assertEqual({p.name: p.read_bytes() for p in self.dest.iterdir()}, self.files)

    def test_reject_noncanonical_malformed_or_oversized_inventory(self):
        path = self.home / "inventory"
        for data in (b'{"height":2,"height":3}', json.dumps(self.refs).encode(), b"["*5000,
                     pieces.encode(self.refs) + b" ", b"x"*(pieces.MAX_METADATA+1)):
            path.write_bytes(data)
            with self.assertRaises(ValueError):
                pieces.inventory(path)
        self.lookup.assert_not_called()

    def test_validate_all_dimensions_and_pins_before_fetch(self):
        bad = [dict(self.refs, **{key: value}) for key, value in
               [("height", 4), ("height", 3.0), ("after_height", True), ("after_height", 2),
                ("chunk_size", 1), ("chunk_size", 65537), ("chunk_size", False),
                ("format", "other"), ("token", self.pin)]]
        objects_map = self.refs["objects"]
        for field in ("../outside", "1.rounds", "token", "history.bucket"):
            bad.append(dict(self.refs, objects={**objects_map, field: objects_map["2.rounds"]}))
        for key, value in [("size", -1), ("size", True), ("size", 0), ("size", 845), ("token", self.pin),
                           ("pieces", []), ("pieces", [self.pin]*3), ("sha256", "FF"*32),
                           ("pieces", [self.pin]*2), ("pieces", [self.pin, "a"])]:
            refs = deepcopy(self.refs)
            refs["objects"]["2.rounds"][key] = value
            bad.append(refs)
        for refs in bad:
            with self.subTest(refs=refs), self.assertRaises(ValueError):
                self.fetch(refs)
        with self.assertRaises(ValueError):
            self.fetch(pin="00"*32)
        for cap in ("MAX_PIECES", "MAX_METADATA"):
            with patch.object(pieces, cap, 10), self.assertRaises(ValueError):
                self.fetch()
        self.lookup.assert_not_called()
        self.assertFalse(self.dest.exists())

    def test_bad_piece_or_reordered_file_cannot_be_installed(self):
        record = self.refs["objects"]["suffix.bucket"]
        first, second = record["pieces"][:2]
        (self.mirror / second).write_bytes(b"corrupt")
        with self.assertRaises(FileNotFoundError):
            self.fetch()
        self.assertFalse(self.dest.exists())
        self.assertTrue((self.cache / first).is_file())
        self.assertFalse((self.cache / second).exists())
        pieces.pack(self.export, 3, 1, 256, self.mirror)
        record["pieces"][:2] = second, first
        with self.assertRaisesRegex(ValueError, "whole-file"):
            self.fetch()
        self.assertFalse(self.dest.exists())

    def test_strict_allowlist_bounds_and_no_clobber(self):
        with self.assertRaisesRegex(ValueError, "prefix height"):
            pieces.pack(self.export, 3, None, 256, self.mirror)
        extra = self.export / "token"
        extra.write_bytes(b"private")
        with self.assertRaises(ValueError):
            pieces.pack(self.export, 3, 1, 256, self.mirror)
        extra.unlink()
        for name, size in [("checkpoint.bin", 8193), ("3.rounds", 845), ("suffix.bucket", 1048576)]:
            path = self.export / name
            path.write_bytes(bytes(size))
            with self.assertRaises(ValueError):
                pieces.pack(self.export, 3, 1, 256, self.mirror)
            path.write_bytes(self.files[name])
        path = self.export / "3.rounds"
        path.unlink()
        path.symlink_to(self.export / "2.rounds")
        with self.assertRaises((OSError, ValueError)):
            pieces.pack(self.export, 3, 1, 256, self.mirror)
        self.dest.symlink_to(self.home / "absent")
        with self.assertRaises(ValueError):
            self.fetch()
        self.lookup.assert_not_called()
        self.assertTrue(self.dest.is_symlink())

    def test_refuse_redirected_cache_and_concurrent_destination(self):
        self.cache.parent.mkdir()
        self.cache.symlink_to(self.mirror)
        with self.assertRaisesRegex(ValueError, "cache directory"):
            self.fetch()
        self.lookup.assert_not_called()
        self.cache.unlink()

        def concurrent_publish(client, keys, address):
            if not self.dest.exists():
                self.dest.mkdir()
            return objects.read(self.mirror, address)

        self.source.get.side_effect = concurrent_publish
        with self.assertRaisesRegex(ValueError, "new destination"):
            self.fetch()
        self.assertEqual(list(self.dest.iterdir()), [])

    def test_budget_persists_across_interruption_failover_and_repair(self):
        limit = self.minimum + 161
        self.interrupt(budget=limit)
        prefix = self.status()
        self.assertEqual(prefix["spent_bytes"], self.metadata + 300 + 161 + 256)
        self.assertEqual(prefix["inventory_sha256"], sha256(pieces.encode(self.refs)).hexdigest())
        self.assertEqual(prefix["metadata_bytes"], self.metadata)
        self.assertEqual(prefix["limit_bytes"], limit)
        saved = self.refs["objects"]["checkpoint.bin"]["pieces"][0]
        (self.mirror / saved).unlink()
        (self.cache / self.refs["objects"]["history.index"]["sha256"]).write_bytes(b"bad")
        dead = Mock()
        dead.get.side_effect = ConnectionError("offline")
        self.lookup.return_value = [dead, self.source]
        result = self.fetch(budget=limit)
        self.assertEqual(dead.get.call_count, result["network_pieces"])
        self.assertEqual(result["network_bytes"], prefix["remaining_bytes"])
        self.assertEqual(result["budget"], self.status())
        self.assertEqual(self.status()["spent_bytes"], limit)
        self.assertEqual(self.status()["remaining_bytes"], 0)
        self.dest = self.home / "retry"
        self.assertEqual(self.fetch(budget=limit)["network_bytes"], 0)

    def test_interruption_during_get_does_not_refund_reserved_payload(self):
        cap = self.metadata + 256
        self.interrupt(budget=cap, during_get=True)
        self.assertEqual(self.status()["reserved_bytes"], 256)
        with self.assertRaisesRegex(ValueError, "piece budget exhausted"):
            self.fetch(budget=cap)
        self.source.get.assert_not_called()
        self.assertFalse(self.dest.exists())

    def test_failed_mirrors_consume_one_reservation_per_attempt(self):
        cap = self.metadata + 512
        self.source.get.side_effect = FileNotFoundError("absent")
        self.lookup.return_value = [self.source, self.source]
        for attempt in (1, 2):
            with self.assertRaises(FileNotFoundError):
                self.fetch(budget=cap)
            self.assertEqual(self.status()["reserved_bytes"], attempt * 256)
        with self.assertRaisesRegex(ValueError, "piece budget exhausted"):
            self.fetch(budget=cap)
        self.assertEqual(self.source.get.call_count, 4)
        self.assertFalse(self.dest.exists())

    def test_fixed_allowance_and_inventory_survive_exhaustion_and_new_requests(self):
        for invalid in (False, 0, -1, 2**63, self.metadata - 1):
            with self.assertRaises(ValueError):
                self.fetch(budget=invalid)
        self.source.get.assert_not_called()
        cap = self.metadata + 256
        with self.assertRaisesRegex(ValueError, "piece budget exhausted"):
            self.fetch(budget=cap)
        first = self.status()
        changed = deepcopy(self.refs)
        parts = changed["objects"]["suffix.bucket"]["pieces"]
        parts[0], parts[1] = parts[1], parts[0]
        for refs, budget in ((self.refs, None), (self.refs, cap + 1), (changed, cap)):
            with self.assertRaises(ValueError):
                self.fetch(refs, budget=budget)
        self.assertEqual(self.source.get.call_count, 1)
        self.assertFalse(self.dest.exists())
        # The same terminal checkpoint can also be requested from height two.
        (self.export / "2.rounds").unlink()
        later = pieces.pack(self.export, 3, 2, 256, self.mirror)
        result = pieces.fetch(self.home, 4, later, 3, 2, self.pin, self.dest, budget=self.minimum)
        self.assertEqual(result["budget"], pieces.budget_status(self.home, 3, 2, self.pin))
        self.assertEqual(first, self.status())

    def test_missing_or_corrupt_account_never_resets(self):
        self.fetch(budget=self.minimum)
        self.dest = self.home / "retry"
        self.source.get.reset_mock()
        path = next((self.home / "recovery/piece-budgets").glob("*/charges"))
        original = path.read_bytes()
        count = self.status()["reserved_bytes"]
        path.write_bytes(original.replace(f'"reserved_bytes":{count}'.encode(),
                                          f'"reserved_bytes":{count - 1}'.encode()))
        self.assertNotEqual(path.read_bytes(), original)
        with self.assertRaisesRegex(ValueError, "damaged"):
            self.fetch(budget=self.minimum)
        path.write_bytes(original)
        (path.parent / "inventory.json").unlink()
        with self.assertRaises(FileNotFoundError):
            self.fetch(budget=self.minimum)
        path.parent.rename(self.home / "lost")
        for amount in (self.minimum, None):
            with self.assertRaisesRegex(ValueError, "missing piece budget"):
                self.fetch(budget=amount)
        self.source.get.assert_not_called()
        self.assertFalse(self.dest.exists())

    def test_cli_can_reopen_without_spending_and_cannot_drop_the_limit(self):
        initial = self.fetch(budget=self.minimum)
        trust = self.home / "trust"
        trust.mkdir()
        (trust / "mirrors.json").write_text('["127.0.0.1:8443"]')
        (trust / "mirror-0.pem").write_text("unused because the cache is complete")
        refs = self.home / "inventory.json"
        refs.write_bytes(pieces.encode(self.refs))
        cmd = [sys.executable, "-B", pieces.__file__, "fetch", self.home, "4", refs, "3", "1", self.pin]
        failure = subprocess.run([*cmd, self.home / "downgrade"], capture_output=True)
        self.assertNotEqual(failure.returncode, 0)
        self.assertIn(b"piece budget required", failure.stderr)
        raw = subprocess.check_output([*cmd, self.home / "retry", "--budget", str(self.minimum)])
        stats = json.loads(raw)
        self.assertEqual(stats["budget"], initial["budget"])
        self.assertEqual(stats["network_bytes"], 0)

    def test_processes_share_one_budget_and_cache(self):
        ctx = multiprocessing.get_context("spawn")
        barrier = ctx.Barrier(2)
        destinations = [self.dest, self.home / "second"]
        children = [ctx.Process(target=simultaneous,
                                args=(self.home, dest, self.mirror, self.refs, self.pin,
                                      self.minimum, barrier)) for dest in destinations]
        for child in children:
            child.start()
        try:
            for child in children:
                child.join(15)
                self.assertEqual(child.exitcode, 0)
        finally:
            for child in children:
                if child.is_alive():
                    child.kill()
                    child.join()
        results = [json.loads(dest.with_suffix(".stats").read_text()) for dest in destinations]
        self.assertEqual(sorted(row["network_bytes"] for row in results), [0, self.total - 256])
        self.assertTrue(all(row["budget"] == self.status() for row in results))
        self.assertEqual(self.status()["spent_bytes"], self.minimum)


if __name__ == "__main__":
    unittest.main()
