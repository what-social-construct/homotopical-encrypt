"""Observation wire format and fail-closed checks using the real Rust Ed25519 helper."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import dispatch as d
import observation as o

HERE = Path(__file__).resolve().parent
BINARY = HERE.parent / "hcp-relay-keys/target/debug/hcp-relay-keys"
COMMITTEE, PARENT = "ab" * 32, "cd" * 32
FIRST, SECOND = d.Context(COMMITTEE, 1, "genesis"), d.Context(COMMITTEE, 2, PARENT)
FILES = {"cell": b"opaque cell", "1.proof": b"first proof", "2.proof": b"second proof"}


class ObservationTest(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, VERTRA_KEYS=os.environ.get("VERTRA_KEYS", str(BINARY)))
        env.start()
        self.addCleanup(env.stop)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.home, self.public = self.root / "observer", self.root / "public"
        self.key = self.public / "observation.pub"
        o.init(self.home, self.public)
        self.inputs = self.root / "inputs"
        self.inputs.mkdir()
        for name, data in FILES.items():
            (self.inputs / name).write_bytes(data)
        self.ticks = self.inputs / "ticks"
        self.ticks.write_bytes(b"100")

    def issue(self, context=SECOND):
        o.sign(self.home, context, self.inputs)
        return self.ticks.read_bytes()

    def snapshot(self):
        return {p.name: (p.read_bytes(), p.stat().st_ino, p.stat().st_mtime_ns)
                for p in self.inputs.iterdir()}

    def test_new_private_home_and_separate_exchange(self):
        self.assertEqual(set(self.public.iterdir()), {self.key})
        self.assertFalse(self.key.samefile(self.home / o.PUBLIC_KEY))
        self.assertEqual(self.key.read_bytes(), (self.home / o.PUBLIC_KEY).read_bytes())
        self.assertEqual(len(self.key.read_bytes()), 32)
        for path in [self.home, self.home / o.SEED]:
            self.assertEqual(path.stat().st_mode & 0o077, 0)
        seed = (self.home / o.SEED).read_bytes()
        for home, public in [(self.home, self.root / "other"), (self.root / "other", self.public),
                             (self.root / "x", self.root / "x/pub"), (self.public / "x", self.public)]:
            with self.subTest(home=home), self.assertRaises(ValueError):
                o.init(home, public)
        self.assertFalse((self.root / "other").exists())
        self.assertEqual((self.home / o.SEED).read_bytes(), seed)

    def test_fixed_wire_format_and_nonmutating_retry(self):
        before = self.ticks.stat()
        packet = self.issue()
        self.assertFalse(os.path.samestat(before, self.ticks.stat()))
        body = (b"VERTRA_OBSERVATION_V1vertra/spectral/v1" +
                struct.pack(">QQ32s32s", 1, 2, bytes.fromhex(COMMITTEE), bytes.fromhex(PARENT)) +
                b"".join(sha256(data).digest() for data in FILES.values()) + struct.pack(">I", 100))
        self.assertEqual(len(packet), 283)
        self.assertEqual(packet[:-64], body)
        d.crypt("verify", self.key, body, packet[-64:])
        old = self.snapshot()
        self.assertEqual(set(old), set(d.FIELDS))
        self.assertEqual(o.verify(self.key, SECOND, self.inputs), b"100")
        self.assertEqual(self.issue(), packet)
        self.assertEqual(self.snapshot(), old)

    def test_concurrent_signing_and_retries(self):
        with ThreadPoolExecutor(max_workers=4) as pool:
            packets = list(pool.map(self.issue, [FIRST] * 4))
        self.assertEqual(len(set(packets)), 1)
        self.assertEqual(o.verify(self.key, FIRST, self.inputs), b"100")

    def test_reading_boundaries_leave_the_judgment_to_lean(self):
        for value in (0, 98, 99, 100, 400, 401, 402, 99_999_999):
            raw = str(value).encode()
            self.ticks.write_bytes(raw)
            self.issue()
            self.assertEqual(o.verify(self.key, SECOND, self.inputs), raw)
            if 100 <= value <= 400:
                refs = o.submission_refs(self.key, SECOND, self.inputs)
                self.assertEqual(refs["ticks"], sha256(self.ticks.read_bytes()).digest())
            else:
                reason = "hold" if value in (99, 401) else "reject"
                with self.assertRaisesRegex(ValueError, reason):
                    o.submission_refs(self.key, SECOND, self.inputs)

    def test_no_unsigned_fallback_and_noncanonical_raw_ticks(self):
        with self.assertRaises(ValueError):
            o.verify(self.key, SECOND, self.inputs)
        for raw in (b"", b"00", b"0100", b"-1", b"+100", b" 100", b"100\n", b"1_00",
                    b"1\x000", "١٠٠".encode(), b"100000000", b"1" * 1025):
            self.ticks.write_bytes(raw)
            with self.subTest(raw=raw[:12]), self.assertRaises(ValueError):
                self.issue()
            self.assertEqual(self.ticks.read_bytes(), raw)

    def test_two_heights_parent_and_committee(self):
        genesis = self.issue(FIRST)
        offset = len(o.DOMAIN) + len(o.PROFILE)
        self.assertEqual(o.HEADER.unpack_from(genesis, offset)[3], bytes(32))
        self.assertEqual(o.verify(self.key, FIRST, self.inputs), b"100")
        with self.assertRaises(ValueError):
            self.issue(SECOND)
        self.ticks.write_bytes(b"100")
        second = self.issue(SECOND)
        self.assertNotEqual(genesis, second)
        for context in (FIRST, d.Context(COMMITTEE, 3, PARENT), d.Context(COMMITTEE, 2, "00" * 32),
                        d.Context("ef" * 32, 2, PARENT)):
            with self.subTest(context=context), self.assertRaises(ValueError):
                o.verify(self.key, context, self.inputs)
        self.assertEqual(self.ticks.read_bytes(), second)

    def test_cell_and_both_owner_proofs_are_bound_in_slot_order(self):
        packet = self.issue()
        for name, data in FILES.items():
            path = self.inputs / name
            path.write_bytes(data + b"!")
            with self.subTest(name=name), self.assertRaises(ValueError):
                o.verify(self.key, SECOND, self.inputs)
            with self.assertRaises(ValueError):
                self.issue()
            self.assertEqual(self.ticks.read_bytes(), packet)
            path.write_bytes(data)
        for slot in (1, 2):
            (self.inputs / f"{slot}.proof").write_bytes(FILES[f"{3 - slot}.proof"])
        with self.assertRaises(ValueError):
            o.verify(self.key, SECOND, self.inputs)

    def test_wrong_key_and_mismatched_signing_pair(self):
        other = self.root / "other"
        o.init(other, self.root / "other-public")
        key = other / o.PUBLIC_KEY
        self.assertNotEqual(self.key.read_bytes(), key.read_bytes())
        self.issue()
        with self.assertRaises(ValueError):
            o.verify(key, SECOND, self.inputs)
        with self.assertRaises(ValueError):
            o.sign(other, SECOND, self.inputs)
        self.ticks.write_bytes(b"100")
        (self.home / o.PUBLIC_KEY).write_bytes(key.read_bytes())
        with self.assertRaises(ValueError):
            self.issue()
        self.assertEqual(self.ticks.read_bytes(), b"100")

    def test_same_verdict_substitution_and_malformed_signed_records(self):
        packet = self.issue()
        body, signature = packet[:-64], packet[-64:]
        # Both 100 and 101 satisfy the V1 window. The signature binds the exact reading.
        same_verdict = body[:-4] + struct.pack(">I", 101) + signature
        bad = [same_verdict, packet[:-1], packet + b"x", body + bytes(64)]
        offset = len(o.DOMAIN) + len(o.PROFILE)
        for pos in (0, len(o.DOMAIN), offset + 7):
            other = body[:pos] + bytes([body[pos] ^ 1]) + body[pos + 1:]
            bad.append(other + d.crypt("sign", self.home / o.SEED, other))
        other = body[:-4] + struct.pack(">I", 100_000_000)
        bad.append(other + d.crypt("sign", self.home / o.SEED, other))
        for data in bad:
            self.ticks.write_bytes(data)
            with self.subTest(packet=data[:48]), self.assertRaises(ValueError):
                o.verify(self.key, SECOND, self.inputs)
            with self.assertRaises(ValueError):
                self.issue()
            self.assertEqual(self.ticks.read_bytes(), data)

    def test_reject_oversize_and_linked_inputs_before_replacement(self):
        for name, limit in o.OBJECTS:
            path = self.inputs / name
            path.write_bytes(bytes(limit + 1))
            with self.assertRaises(ValueError):
                self.issue()
            path.unlink()
            path.symlink_to(self.key)
            with self.assertRaises((ValueError, OSError)):
                self.issue()
            path.unlink()
            path.write_bytes(FILES[name])
        self.assertEqual(self.ticks.read_bytes(), b"100")

    def test_cli(self):
        home, public = self.root / "cli-home", self.root / "cli-public"
        cmd = [sys.executable, "-B", HERE / "observation.py"]
        subprocess.run([*cmd, "init", home, public], timeout=15, check=True)
        subprocess.run([*cmd, "sign", home, COMMITTEE, "1", "genesis", self.inputs],
                       timeout=15, check=True)
        self.assertEqual(o.verify(public / o.PUBLIC_KEY, FIRST, self.inputs), b"100")


if __name__ == "__main__":
    unittest.main()
