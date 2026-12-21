"""Check independent role setup with local keys and offline public-file exchange."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from dispatch import Context, Route
from peer import endpoints
from provision import CLIENTS, MIRRORS, ROLES, ROUTED, VOTERS, init, install
from station import sources

HERE = Path(__file__).resolve().parent
CLI = [sys.executable, "-B", HERE / "provision.py"]


def names(directory):
    return {p.name for p in directory.iterdir()}


class ProvisionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.base = Path(tmp.name)
        key_tool = HERE.parent / "hcp-relay-keys/target/debug/hcp-relay-keys"
        env = patch.dict(os.environ, VERTRA_KEYS=os.environ.get("VERTRA_KEYS", str(key_tool)))
        env.start()
        cls.addClassCleanup(env.stop)
        for role in ROLES:
            init(cls.base / role, role, cls.base / "exchange", 1)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "roles"
        shutil.copytree(self.base, self.root)
        self.public = self.root / "exchange"

    def configure(self):
        def write(name, config):
            (self.public / name).write_text(json.dumps(config))
        write("route.json", {role: f"127.0.0.1:{5000+i}" for i, role in enumerate(("relay", *VOTERS))})
        write("mirrors.json", ["127.0.0.1:6000", "127.0.0.1:6001"])
        write("peers.json", [{"host": "127.0.0.1", "port": 7000 + i} for i in range(4)])
        # These tests check the exchange format. Lean verifies the actual VK and proofs.
        (self.public / "vk.bin").write_bytes(b"test-verification-key")

    def test_init_exports_only_public_files_and_refuses_collisions(self):
        self.assertEqual(names(self.public), {f"{role}.pem" for role in ROLES} |
                         {f"{i}.pub" for i in range(4)} | {"issuer.pub"})
        for role in ROLES:
            home = self.root / role
            self.assertEqual(home.stat().st_mode & 0o077, 0)
            self.assertFalse(names(home / "trust"))
            pem = self.public / f"{role}.pem"
            self.assertEqual(pem.read_bytes(), (home / "tls" / "tls.pem").read_bytes())
            self.assertFalse(pem.samefile(home / "tls" / "tls.pem"))
            self.assertNotIn(b"PRIVATE", pem.read_bytes())
        before = (self.public / "0.pub").read_bytes()
        (self.public / "v0.pem").unlink()
        with self.assertRaises(ValueError):
            init(self.root / "replacement", "v0", self.public, 1)
        self.assertEqual((self.public / "0.pub").read_bytes(), before)
        self.assertFalse((self.root / "replacement").exists())
        with self.assertRaises(ValueError):
            init(self.root / "v0", "v0", self.root / "other", 1)

    def test_role_allowlists_match_runtime_consumers(self):
        self.configure()
        (self.public / "tls.key").write_bytes(b"never import a key")
        (self.public / "seed").write_bytes(b"never import a seed")
        for role in ROLES:
            home = self.root / role
            install(home, role, self.public)
            files = set()
            if role in ROUTED:
                Route(home, Context("ab" * 32, 1, "genesis")).require_role(role)
                files.update(["issuer.pub", "route.json", *(f"{r}.pem" for r in ROUTED)])
            if role in CLIENTS:
                self.assertEqual([s.port for s in sources(home, False)], [6000, 6001])
                files.update(["mirrors.json", *(f"{r}.pem" for r in MIRRORS)])
                self.assertEqual(names(home / "registry"), {"vk.bin", *(f"{i}.pub" for i in range(4))})
            if role in VOTERS:
                self.assertEqual(len(endpoints(home / "trust" / "peers.json")), 4)
                files.add("peers.json")
            if role in MIRRORS:
                files.update(f"{r}.pem" for r in CLIENTS)
            self.assertEqual(names(home / "trust"), files)

    def test_install_again_after_enrollment_never_replaces_existing_files(self):
        self.configure()
        home = self.root / "v2"
        registry = home / "registry"
        install(home, "v2", self.public)
        for i in range(4):
            (self.public / f"{i}.pop").write_bytes(bytes([i]) * 64)
        shutil.copyfile(self.public / "2.pop", registry / "2.pop")
        before = {p: p.stat() for p in registry.iterdir()}
        subprocess.run([*CLI, "install", home, "v2", self.public], check=True)
        self.assertEqual(len(list(registry.glob("*.pop"))), 4)
        for path, prior in before.items():
            self.assertTrue(os.path.samestat(prior, path.stat()))
        (self.public / "2.pop").write_bytes(bytes(64))
        with self.assertRaisesRegex(ValueError, "conflicting installed file"):
            install(home, "v2", self.public)
        self.assertEqual((registry / "2.pop").read_bytes(), bytes([2]) * 64)

    def test_dual_route_pins_an_independent_source_before_enrollment(self):
        import observation
        self.configure()
        init(self.root / "backup", "backup", self.public, 1)
        path = self.public / "route.json"
        path.write_text(json.dumps(dict(json.loads(path.read_text()), backup="127.0.0.1:5900")))
        home = self.root / "v0"
        with self.assertRaises(FileNotFoundError):
            install(home, "v0", self.public)
        observation.init(self.root / "source", self.public)
        key = self.public / "observation.pub"
        approved = key.read_bytes()
        for other in ("issuer.pub", "0.pub", "2.pub"):
            key.write_bytes((self.public / other).read_bytes())
            with self.assertRaisesRegex(ValueError, "separate signing key"):
                install(home, "v0", self.public)
            self.assertFalse(names(home / "trust"))
        key.write_bytes(approved)
        for role in (*CLIENTS, "backup", "relay"):
            home = self.root / role
            install(home, role, self.public)
            if role in CLIENTS:
                self.assertEqual((home / "registry/observation.pub").read_bytes(), approved)
            if role != "reader":
                self.assertEqual(Route(home, Context("ab" * 32, 1, "genesis")).relays,
                                 ("relay", "backup"))
            self.assertFalse(list(home.rglob("observation.seed")))

    def test_identity_mismatches_and_bad_keys_fail_before_writes(self):
        self.configure()
        home = self.root / "v0"
        with self.assertRaisesRegex(ValueError, "wrong role"):
            install(home, "v1", self.public)
        for path, bad in [
            (self.public / "v0.pem", (self.public / "reader.pem").read_bytes()),
            (self.public / "0.pub", b"x" * 32),
            (self.public / "3.pub", b"short"),
            (self.public / "issuer.pub", (self.public / "1.pub").read_bytes()),
            (home / "node" / "seed", b"x" * 32),
            (self.public / "mirrors.json", b'["example.com:9000"]'),
            (self.public / "mirrors.json", b'["127.0.0.1:5001"]'),
            (self.public / "mirrors.json", b'["127.0.0.1:7003"]'),
            (self.public / "relay.pem", (self.root / "relay" / "tls" / "tls.key").read_bytes()),
        ]:
            with self.subTest(path=path):
                good = path.read_bytes()
                path.write_bytes(bad)
                with self.assertRaises(ValueError):
                    install(home, "v0", self.public)
                path.write_bytes(good)
                self.assertFalse(names(home / "trust"))
                self.assertEqual(names(home / "registry"), {"0.pub"})
        path = self.public / "3.pop"
        path.symlink_to(home / "node" / "seed")
        with self.assertRaises(OSError):
            install(home, "v0", self.public)
        self.assertFalse(names(home / "trust"))

    def test_cli_refuses_nested_exchange_and_uses_only_mirror_client_certs(self):
        home = self.root / "new"
        result = subprocess.run([*CLI, "init", home, "mirror-0", home / "public"], capture_output=True)
        self.assertEqual(result.returncode, 2)
        self.assertFalse(home.exists())
        exchange = self.root / "approved"
        subprocess.run([*CLI, "init", home, "mirror-0", exchange, "--days", "1"], check=True)
        for role in CLIENTS:
            name = f"{role}.pem"
            shutil.copyfile(self.public / name, exchange / name)
        subprocess.run([*CLI, "install", home, "mirror-0", exchange], check=True)
        self.assertEqual(names(home / "trust"), {f"{r}.pem" for r in CLIENTS})


if __name__ == "__main__":
    unittest.main()
