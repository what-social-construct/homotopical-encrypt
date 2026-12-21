"""Exercise checkpoint inventory and interrupted downloads with a local object source."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import bundle
from continuation import resume_fetch
import objects


class BundleTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.dest = self.home / "received"
        original = self.home / "original"
        original.mkdir()
        for field in bundle.names(2):
            (original / field).write_bytes(field.encode())
        self.refs = bundle.index(original, 2)
        self.pin = self.refs["checkpoint.bin"]
        self.data = {bytes.fromhex(d): k.encode() for k, d in self.refs.items()}
        self.source = Mock()
        self.source.get.side_effect = lambda client, keys, digest: self.data[digest]
        sources = patch.object(bundle, "sources", return_value=[self.source])
        self.lookup = sources.start()
        self.addCleanup(sources.stop)

    def fetch(self, refs):
        bundle.fetch(self.home, 4, refs, 2, self.pin, self.dest)

    def test_exact_inventory_and_external_pin_before_network(self):
        for name, value in [("../outside", self.pin), ("checkpoint.bin", "00" * 32),
                            ("1.rounds", None), ("history.bucket", "EE" * 32)]:
            with self.subTest(field=name), self.assertRaises(ValueError):
                self.fetch({**self.refs, name: value})
        with self.assertRaises(ValueError):
            self.fetch({k: v for k, v in self.refs.items() if k != "1.rounds"})
        self.lookup.assert_not_called()
        self.assertFalse(self.dest.exists())

    def test_duplicate_name_cannot_shadow_a_reference(self):
        path = self.home / "index.json"
        path.write_text('{"1.rounds":"a","1.rounds":"b"}')
        with self.assertRaises(ValueError):
            bundle.inventory(path)

    def suffix(self):
        folder = self.home / "suffix"
        folder.mkdir()
        for field in ("checkpoint.bin", "history.index", "suffix.bucket", "2.rounds"):
            (folder / field).write_bytes(field.encode())
        return bundle.index(folder, 2, after_height=1)

    def test_suffix_inventory_binds_both_heights_and_never_carries_a_token(self):
        refs = self.suffix()
        self.assertEqual(set(refs), {"height", "after_height", "objects"})
        self.assertEqual(set(refs["objects"]),
                         {"checkpoint.bin", "history.index", "suffix.bucket", "2.rounds"})
        for prior in (0, -1, True, 2, 3):
            with self.assertRaises(ValueError):
                bundle.names(2, after_height=prior)
        for extra in ("token", "1.rounds", "history.bucket"):
            path = self.home / "suffix" / extra
            path.write_bytes(b"forbidden")
            with self.assertRaisesRegex(ValueError, "unexpected suffix files"):
                bundle.index(path.parent, 2, after_height=1)
            path.unlink()
        altered = [self.refs, refs["objects"], dict(refs, height=3),
                   dict(refs, after_height=True), dict(refs, after_height=0),
                   dict(refs, token=self.pin), dict(refs, objects={}),
                   dict(refs, objects={**refs["objects"], "checkpoint.bin": "00"*32})]
        for extra in ("1.rounds", "prefix", "../outside"):
            altered.append(dict(refs, objects={**refs["objects"], extra: self.pin}))
        for bad in altered:
            with self.assertRaises(ValueError):
                bundle.fetch(self.home, 4, bad, 2, self.pin, self.dest, after_height=1)
        with self.assertRaises(ValueError):
            self.fetch(refs)
        self.lookup.assert_not_called()
        self.assertFalse(self.dest.exists())

    def test_suffix_fallback_retrieves_only_the_expected_new_objects(self):
        refs = self.suffix()
        self.data = {bytes.fromhex(d): k.encode() for k, d in refs["objects"].items()}
        unavailable = Mock()
        unavailable.get.side_effect = ConnectionRefusedError()
        self.lookup.return_value = [unavailable, self.source]
        bundle.fetch(self.home, 4, refs, 2, self.pin, self.dest, after_height=1)
        self.assertEqual(bundle.index(self.dest, 2, after_height=1), refs)
        self.assertEqual(unavailable.get.call_args_list, self.source.get.call_args_list)
        self.assertEqual([call.args[2] for call in self.source.get.call_args_list], list(self.data))

    def test_interrupted_suffix_retries_only_corrupt_and_missing_objects(self):
        refs = self.suffix()
        mirror = self.home / "mirror"
        mirror.mkdir()
        for name, address in refs["objects"].items():
            (mirror / address).write_bytes(name.encode())
        self.source.get.side_effect = lambda client, keys, digest: objects.read(mirror, digest)
        resume_fetch(self.home, mirror, refs, 2, self.pin, self.dest)
        self.assertEqual(bundle.index(self.dest, 2, after_height=1), refs)
        self.assertFalse((mirror / self.pin).exists())
        expected = list(refs["objects"].values())
        expected.extend(refs["objects"][name] for name in ("history.index", "2.rounds"))
        self.assertEqual([call.args[2].hex() for call in self.source.get.call_args_list], expected)

    def test_partial_fetch_stays_private_then_reuses_only_verified_objects(self):
        last = bytes.fromhex(self.refs["2.rounds"])
        saved = self.data.pop(last)
        self.source.get.side_effect = lambda client, keys, digest: self.data.get(digest, b"bad")
        with self.assertRaises(ValueError):
            self.fetch(self.refs)
        self.assertFalse(self.dest.exists())
        cache = self.home / "recovery" / "objects"
        (cache / self.refs["1.rounds"]).write_bytes(b"damaged")
        self.data[last] = saved
        self.source.reset_mock()
        self.fetch(self.refs)
        self.assertEqual(bundle.index(self.dest, 2), self.refs)
        self.assertEqual([call.args[2] for call in self.source.get.call_args_list],
                         [bytes.fromhex(self.refs["1.rounds"]), last])
        with self.assertRaises(ValueError):
            self.fetch(self.refs)


if __name__ == "__main__":
    unittest.main()
