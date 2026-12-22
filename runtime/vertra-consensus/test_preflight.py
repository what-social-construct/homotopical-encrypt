"""Offline checks with real TLS and Rust keys. The Lean pin worker is stubbed here."""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import preflight
import provision
from synthetic import target

HERE = Path(__file__).resolve().parent
PIN = "11" * 32
OPTIONS = dict(host="alice-0", failure_domain="local", guard_domain="local", clock_uncertainty_ms=7)


def snapshot(root):
    return {path.relative_to(root): (path.stat().st_ino, path.stat().st_mtime_ns, path.read_bytes())
            for path in root.rglob("*") if path.is_file()}


class PreflightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base = TemporaryDirectory()
        cls.addClassCleanup(base.cleanup)
        cls.base = Path(base.name)
        default = HERE.parent / "hcp-relay-keys/target/debug/hcp-relay-keys"
        cls.keys = os.environ.get("VERTRA_KEYS", str(default))
        env = patch.dict(os.environ, VERTRA_KEYS=cls.keys)
        env.start()
        cls.addClassCleanup(env.stop)
        public = cls.base / "exchange"
        for role in (*provision.ROUTED, "mirror-0"):
            provision.init(cls.base / role, role, public, 1)
        routes = {r: f"127.0.0.1:{5000+i}" for i, r in enumerate(("relay", *provision.VOTERS))}
        (public / "route.json").write_text(json.dumps(routes))
        (public / "mirrors.json").write_text('["127.0.0.1:6000"]')
        (public / "peers.json").write_text(json.dumps([
            dict(host="127.0.0.1", port=7000+i) for i in range(4)
        ]))
        # Live enrollment and validation of the actual profile run in --routed.
        (public / "vk.bin").write_bytes(b"test-key")
        for i in range(4):
            (public / f"{i}.pop").write_bytes(bytes([i]) * 64)
        for role in ("v0", "v1"):
            provision.install(cls.base / role, role, public)

    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        self.home, self.guard = self.root / "v0", self.root / "guard"
        self.node = self.home / "node"
        shutil.copytree(self.base / "v0", self.home)
        self.guard.mkdir(mode=0o700)
        self.worker = Mock()
        self.worker.command.return_value = PIN

    def inspect(self, **overrides):
        args = dict(OPTIONS, home=self.home, guard=self.guard, committee=PIN,
                    validator_id=0, worker=self.worker)
        return preflight.inspect(**dict(args, **overrides))

    def activate(self):
        roster = b"".join((self.home / "registry" / f"{i}.pub").read_bytes() for i in range(4))
        (self.node / "roster").write_bytes(roster)
        for slot in (1, 2):
            (self.node / f"candidate-{slot}.target").write_bytes(target(bytes.fromhex(PIN), slot))
        subprocess.run([self.keys, "series-init", self.node, "0", PIN, self.node / "roster",
                        self.guard], check=True, timeout=10)

    def test_public_report_and_fresh_signer_are_read_only(self):
        before = snapshot(self.root)
        with patch("socket.create_connection", side_effect=AssertionError):
            report = self.inspect()
        self.worker.command.assert_called_once_with("pin", self.home / "registry")
        self.assertEqual(snapshot(self.root), before)
        self.assertEqual(report["schema"], preflight.SCHEMA)
        self.assertEqual(report["signer_height"], 0)
        self.assertEqual((report["peer"], report["intake"]), ("127.0.0.1:7000", "127.0.0.1:5001"))
        self.assertFalse(report["guard_distinct_device"])
        self.assertEqual(report["configuration_sha256"], preflight.configuration_digest(self.base / "v1"))
        key = (self.home / "registry" / "0.pub").read_bytes()
        self.assertEqual(report["signing_key_sha256"], sha256(key).hexdigest())
        self.assertLess(len(json.dumps(report)), preflight.MAX_REPORT)
        self.assertNotIn(str(self.root), json.dumps(report))
        self.assertNotIn((self.node / "seed").read_bytes().hex(), json.dumps(report))

    def test_checked_status_and_guard_loss_do_not_mutate_or_reinitialize(self):
        prior = preflight.configuration_digest(self.home)
        self.activate()
        before = snapshot(self.root)
        report = self.inspect()
        self.assertEqual(report["signer_height"], 1)
        self.assertEqual(report["configuration_sha256"], prior)
        self.assertEqual(snapshot(self.root), before)
        token = self.guard / "series.guard"
        for path, data in [(token, bytes(64)), (token, b"pending"), (token, None),
                           (self.node / "series.state", None), (self.node / "round.lock", None),
                           (self.node / "candidate-1.target", target(bytes.fromhex(PIN), 2))]:
            with self.subTest(path=path):
                original = path.read_bytes()
                if data is None:
                    path.unlink()
                else:
                    path.write_bytes(data)
                attempt = snapshot(self.root)
                with self.assertRaisesRegex(ValueError, "signer state"):
                    self.inspect()
                self.assertEqual(snapshot(self.root), attempt)
                path.write_bytes(original)
        (self.node / "series.state").unlink()
        token.unlink()
        with self.assertRaises(ValueError):
            self.inspect()

    def test_rejects_untrusted_role_pin_tls_and_signer(self):
        with self.assertRaises(ValueError):
            self.inspect(validator_id=1)
        with self.assertRaises(ValueError):
            self.inspect(committee="22" * 32)
        for name in ("tls/tls.pem", "tls/tls.key", "node/seed"):
            path = self.home / name
            original = path.read_bytes()
            path.write_bytes((self.base / "v1" / name).read_bytes())
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.inspect()
            path.write_bytes(original)
        with patch("preflight.time.time", return_value=0), self.assertRaisesRegex(ValueError, "TLS"):
            self.inspect()

    def test_device_and_declared_domain_policy(self):
        child = self.node / "guard"
        child.mkdir()
        for path in (self.node, child, self.home):
            with self.subTest(guard=path), self.assertRaisesRegex(ValueError, "guard placement"):
                self.inspect(guard=path)
        with self.assertRaisesRegex(ValueError, "guard placement"):
            self.inspect(require_distinct_device=True, guard_domain="other")
        with self.assertRaisesRegex(ValueError, "guard placement"):
            self.inspect(allow_remote=True, guard_domain="other")
        # No mount is created. Only the reported device ID differs in this test.
        real_stat = Path.stat
        actual_guard = self.guard.resolve()

        def distinct(path, *args, **kwargs):
            info = real_stat(path, *args, **kwargs)
            if path in (actual_guard, self.guard):
                fields = list(info)
                fields[2] += 1
                return os.stat_result(fields)
            return info

        with patch.object(Path, "stat", distinct):
            with self.assertRaisesRegex(ValueError, "guard placement"):
                self.inspect(require_distinct_device=True)
            self.assertTrue(self.inspect(require_distinct_device=True, guard_domain="backup")[
                "guard_distinct_device"])

    def test_dual_configuration_covers_both_new_identities(self):
        baseline = self.inspect()["configuration_sha256"]
        trust = self.home / "trust"
        path = trust / "route.json"
        path.write_text(json.dumps(dict(json.loads(path.read_text()), backup="127.0.0.1:5900")))
        provision.init(self.root / "backup", "backup", self.root / "exchange", 1)
        shutil.copyfile(self.root / "exchange/backup.pem", trust / "backup.pem")
        with self.assertRaisesRegex(ValueError, "approved service endpoints"):
            self.inspect()
        key = self.home / "registry/observation.pub"
        key.write_bytes((trust / "issuer.pub").read_bytes())
        with self.assertRaisesRegex(ValueError, "committee and validator key"):
            self.inspect()
        key.unlink()
        subprocess.run([self.keys, "keygen", self.root / "source.seed", key], check=True, timeout=10)
        self.assertNotEqual(self.inspect()["configuration_sha256"], baseline)
        shutil.copyfile(trust / "relay.pem", trust / "backup.pem")
        with self.assertRaisesRegex(ValueError, "TLS identity"):
            self.inspect()

    def test_remote_address_policy_and_cross_service_collisions(self):
        config = self.home / "trust" / "route.json"
        routes = json.loads(config.read_bytes())
        routes["v0"] = "192.0.2.99:5200"
        config.write_text(json.dumps(routes))
        with self.assertRaisesRegex(ValueError, "service endpoints"):
            self.inspect()
        with patch("socket.create_connection", side_effect=AssertionError):
            self.assertEqual(self.inspect(allow_remote=True)["intake"], routes["v0"])
        for address in ("localhost:123", "127.0.0.1:6000", "127.0.0.1:7002"):
            routes["v0"] = address
            config.write_text(json.dumps(routes))
            with self.assertRaises(ValueError):
                self.inspect()

    def test_report_rejects_unbounded_or_ambiguous_input(self):
        report = self.inspect()
        for field, value in [
            ("id", True), ("id", 4), ("schema", "v2"), ("host", "a" * 65),
            ("failure_domain", "../secret"), ("guard_domain", ""), ("clock_uncertainty_ms", -1),
            ("clock_uncertainty_ms", 0.5), ("checked_at_ms", False), ("guard_distinct_device", 1),
            ("signer_height", 2**64), ("configuration_sha256", "AB" * 32), ("tls_sha256", 0),
            ("intake", report["peer"]), ("peer", "host:443"), ("extra", "unexpected"),
        ]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                preflight.validate_report({**report, field: value})

    def test_cli_uses_lean_pin_and_redacts_local_errors(self):
        command = [str(HERE / "preflight.py"), str(self.home), PIN, "0", str(self.guard),
                   "--host", "validator", "--failure-domain", "rack", "--guard-domain", "rack",
                   "--clock-uncertainty-ms", "12"]
        real_run = subprocess.run

        def run(args, **kwargs):
            if args[0] != "lean":
                return real_run(args, **kwargs)
            self.assertEqual(args[1:], ["--run", HERE / "Vertra.lean", "pin", self.home / "registry"])
            return subprocess.CompletedProcess(args, 0, (PIN + "\n").encode())

        output = StringIO()
        with patch.object(sys, "argv", command), patch("subprocess.run", run), redirect_stdout(output):
            self.assertEqual(preflight.main(), 0)
        self.assertEqual(preflight.validate_report(json.loads(output.getvalue()))["id"], 0)
        self.guard.rmdir()
        failed = subprocess.run([sys.executable, "-B", *command], capture_output=True, text=True)
        self.assertNotEqual(failed.returncode, 0)
        self.assertFalse(failed.stdout)
        self.assertNotIn(str(self.root), failed.stderr)
        self.assertNotIn("Traceback", failed.stderr)


if __name__ == "__main__":
    unittest.main()
