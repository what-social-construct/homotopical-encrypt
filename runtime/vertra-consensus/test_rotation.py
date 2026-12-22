"""A stopped fixture with real leaf keys, signed references and loopback TLS.

The seeded store markers and payment objects are opaque to these transport
tests. The funded driver supplies the actual checkpoints and proofs.
"""

from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from dispatch import Context, FIELDS, MAX_ATTEMPTS, Route, store
from measure import preflights
from network import listen
import observation
import preflight
from provision import VOTERS, init, install
import rotation
import rotation_report
import backup_install


KEYS = Path(__file__).resolve().parents[1] / "hcp-relay-keys/target/debug/hcp-relay-keys"
CHECKPOINT, HISTORY = b"opaque checkpoint", b"opaque history"
PIN, PARENT, CHILD = "ab" * 32, sha256(CHECKPOINT).hexdigest(), "ef" * 32
EXIT_INSTALL = rotation.EXIT_INSTALL


def interrupted_controller(root, approval, count):
    """Test-only exit after a real atomic replacement and its directory sync."""
    def replace(path, data):
        nonlocal count
        store(path, data)
        count -= 1
        if not count:
            os._exit(EXIT_INSTALL)

    with patch.object(rotation, "store", side_effect=replace):
        backup_install.resume(root, approval)
    raise AssertionError("installer did not reach the interruption")


class RotationTest(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=os.getenv("VERTRA_KEYS", str(KEYS))))
        self.root = root = Path(stack.enter_context(TemporaryDirectory()))
        self.output = root / "output"
        exchange = root / "exchange"
        roles = [*VOTERS, "relay", "backup", "mirror-0", *(f"peer-{i}" for i in range(4))]
        self.sockets = {r: stack.enter_context(listen()) for r in roles}
        ports = {r: s.getsockname()[1] for r, s in self.sockets.items()}
        observation.init(root / "source", exchange)
        for role in (*rotation.ROLES, "mirror-0"):
            init(root / role, role, exchange, 1)
        for name, data in [
                ("route", {r: f"127.0.0.1:{ports[r]}" for r in (*VOTERS, "relay", "backup")}),
                ("mirrors", [f"127.0.0.1:{ports['mirror-0']}"]),
                ("peers", [dict(host="127.0.0.1", port=ports[f"peer-{i}"]) for i in range(4)])]:
            (exchange / f"{name}.json").write_text(json.dumps(data))
        (exchange / "vk.bin").write_bytes(b"fixture verifier key")
        for i in range(4):
            (exchange / f"{i}.pop").write_bytes(bytes([i]) * 64)
            ledger = root / f"v{i}/store"
            address = sha256(HISTORY).digest()
            store(ledger / "public-history", address)
            store(ledger / "objects" / address.hex(), HISTORY)
            store(ledger / "objects" / PARENT, CHECKPOINT)
            store(ledger / f"{address.hex()}.rounds", b"opaque archived pair")
            (root / f"v{i}/station.lock").touch()
            store(root / f"v{i}/node/decision-1/slot", b"2")
            receipt = dict(id=i, committee=PIN, parent="genesis", result=dict(
                height="1", live="2", history=address.hex(), checkpoint=PARENT))
            store(root / f"v{i}/receipt-1.json", json.dumps(receipt).encode())
            for path in (f"v{i}/node/series.state",
                         f"guard-{i}/series.guard", f"v{i}/node/decision-1/prevote.qc",
                         f"v{i}/node/decision-1/precommit.qc"):
                store(root / path, b"opaque prior bytes")
        for role in rotation.ROLES:
            install(root / role, role, exchange)
        for height, parent in ((1, "genesis"), (2, PARENT)):
            inputs = root / f"issuer/public-{height}"
            for key in FIELDS:
                store(inputs / key, b"100" if key == "ticks" else f"{height}/{key}".encode())
            observation.sign(root / "source", Context(PIN, height, parent), inputs)
        self.stage(1, "genesis", PARENT)
        self.original = preflight.configuration_digest(root / "v0")

    def inspect(self, height, routes):
        for i, role in enumerate(VOTERS):
            voter = routes[role]
            config = dict(schema=preflight.SCHEMA, id=i, host="test", failure_domain="test",
                          guard_domain="test", guard_distinct_device=False, committee=PIN,
                          clock_uncertainty_ms=1, checked_at_ms=1, signer_height=height - 1,
                          signing_key_sha256=sha256((voter.home / f"registry/{i}.pub").read_bytes()).hexdigest(),
                          configuration_sha256=preflight.configuration_digest(voter.home),
                          tls_sha256=voter.ids[role].hex(), peer="127.0.0.1:%s" %
                          self.sockets[f"peer-{i}"].getsockname()[1], intake="127.0.0.1:%s" %
                          self.sockets[role].getsockname()[1])
            store(self.output / role / f"preflight-{height}.json", json.dumps(config).encode())
        return preflights(self.output, PIN, height)

    def stage(self, height, parent, target):
        context = Context(PIN, height, parent)
        routes = {name: Route(self.root / name, context) for name in rotation.ROLES}
        self.inspect(height, routes)
        issuer = routes["issuer"]
        refs = observation.submission_refs(issuer.home / "registry/observation.pub", context,
                                           issuer.home / f"public-{height}")
        rows = []
        for i, role in enumerate(VOTERS):
            msg = issuer.issue(i, refs)
            for name in ("issuer", "relay", "backup", role):
                payment = routes[name].accept(msg, i)
            counts = dict(relay=int(i == 1 or (i == 0 and height == 1)),
                          backup=1 + int(i == 1) + int(i == 3 and height == 2))
            for name, count in counts.items():
                for _ in range(count):
                    routes[name]._reserve(name, payment, msg)
            rows.append(dict(id=i, submission_sha256=sha256(msg).hexdigest(), attempts=counts))
        row = dict(committee=PIN, height=height, parent=parent, checkpoint=target,
                   observation_sha256=refs["ticks"].hex(), attempt_limit=MAX_ATTEMPTS, recipients=rows)
        store(self.output / f"delivery-{height}.json", json.dumps(row).encode())

    def rotate(self):
        return rotation.rotate(self.root, PIN, {"checkpoint": PARENT}, self.root / "issuer/public-2",
                               self.sockets, before_configuration=self.original)

    def test_reject_unapproved_configuration_before_changing_keys(self):
        self.original = "aa" * 32
        with self.assertRaisesRegex(ValueError, "original validator configuration"):
            self.rotate()
        self.assertFalse((self.root / "next-backup").exists())
        self.assertFalse((self.root / "backup/retired-tls").exists())

    def test_resume_interrupted_public_installation(self):
        staged = ("issuer", "relay", "v0", "v1")
        lagging = ("v2", "v3", "backup")

        def interrupted(root, approval):
            def controller(*args, code=0):
                command = [sys.executable, "-B", *map(str, args)]
                result = subprocess.run(command, capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, code, result.stderr)
                return result.stdout

            def complete(pin=approval):
                output = controller(backup_install.__file__, "resume", root, pin)
                return tuple(json.loads(output)["installed"])

            def marks():
                return {r: rotation._mark(root / r / rotation.LEAF) for r in rotation.ROLES}

            record = root / backup_install.FILE
            raw = record.read_bytes()
            self.assertEqual(sha256(raw).hexdigest(), approval)
            self.assertLessEqual(len(raw), 1024)
            self.assertNotIn(str(root).encode(), raw)
            before = rotation.configuration(root / "v0")
            approved = (root / "next-exchange/backup.pem").read_bytes()
            pins = [json.loads(raw)[k] for k in backup_install.PINS]
            self.assertEqual(controller(backup_install.__file__, "approve", root, *pins).strip(), approval)
            fixed = rotation._fixed(root)
            boundary = backup_install._boundary(root, PIN, PARENT)
            controller(__file__, "--interrupt", root, approval, 4, code=EXIT_INSTALL)
            split = marks()
            self.assertEqual(rotation.pending_backup(root, before, approved), lagging)
            routes = {role: Route(root / role, Context(PIN, 2, PARENT)) for role in VOTERS}
            with self.assertRaisesRegex(ValueError, "different trust configurations"):
                self.inspect(2, routes)
            self.assertFalse((self.output / "delivery-2.json").exists())
            self.assertEqual(rotation._fixed(root), fixed)

            # A fresh caller cannot replace an interrupted approval or select
            # a different digest. All negative cases precede the next write.
            controller(backup_install.__file__, "approve", root, *pins, code=2)
            controller(backup_install.__file__, "resume", root, PIN, code=2)
            attempt = next((root / "backup/queue").glob("*.attempts"))
            for path, bad in [(record, raw + b" "), (record, bytes(8193)),
                              (root / "v3" / rotation.LEAF, before["trust/relay.pem"]),
                              (root / "backup" / rotation.LEAF, approved),
                              (root / "backup/trust/issuer.pub", b"wrong issuer"),
                              (root / "v1/registry/vk.bin", b"wrong registry"),
                              (root / "v3/store/public-history", bytes(32)),
                              (root / "v0/receipt-1.json", b"{}"),
                              (root / "v1/node/decision-1/slot", b"1"),
                              (root / "v2/node/series.state", b"other state"),
                              (root / "guard-3/series.guard", b"other guard"),
                              (root / "backup/tls/tls.key", (root / "backup/retired-tls/tls.key").read_bytes()),
                              (attempt, b"damaged attempt")]:
                original = path.read_bytes()
                path.write_bytes(bad)
                try:
                    with self.subTest(path=path):
                        controller(backup_install.__file__, "resume", root, approval, code=2)
                finally:
                    path.write_bytes(original)
                self.assertEqual(marks(), split)
            lock = root / "v3/station.lock"
            lock.touch()
            with preflight._offline(lock.parent):
                controller(backup_install.__file__, "resume", root, approval, code=2)
            self.assertEqual(marks(), split)

            controller(__file__, "--interrupt", root, approval, 1, code=EXIT_INSTALL)
            again = marks()
            self.assertTrue(all(again[r] == split[r] for r in staged))
            self.assertEqual(rotation.pending_backup(root, before, approved), lagging[1:])
            self.assertEqual(complete(), lagging[1:])
            self.assertEqual(rotation.pending_backup(root, before, approved), ())
            installed = marks()
            self.assertTrue(all(installed[r] == again[r] for r in (*staged, "v2")))
            self.assertEqual(complete(), ())
            self.assertEqual(marks(), installed)
            self.assertEqual(rotation._fixed(root), fixed)
            self.assertEqual(backup_install._boundary(root, PIN, PARENT), boundary)
            self.assertEqual(record.read_bytes(), raw)

        with patch.object(backup_install, "resume", side_effect=interrupted) as install_step:
            change = self.rotate()
        install_step.assert_called_once()
        self.stage(2, PARENT, CHILD)
        for role in rotation.ROLES:
            (self.root / role).rename(self.root / f"offline-{role}")
        change.previous(self.root)
        report = change.report(self.root, self.output, {"checkpoint": CHILD})
        self.assertEqual(rotation_report.analyze(self.output, PIN, PARENT, CHILD, change.before_backup,
                                                 change.after_backup, self.original), report)

    def test_rotation(self):
        handoff = self.rotate()
        self.assertNotEqual(handoff.before_backup, handoff.after_backup)
        self.stage(2, PARENT, CHILD)
        for role in rotation.ROLES:
            (self.root / role).rename(self.root / f"offline-{role}")
        history = handoff.previous(self.root)
        old = Route(history / "offline-issuer", Context(PIN, 1, "genesis"))
        self.assertEqual(old.ids["backup"].hex(), handoff.before_backup)
        self.assertEqual(old.recorded(3).recipient, 3)
        result = handoff.report(self.root, self.output, {"checkpoint": CHILD})
        args = (self.output, PIN, PARENT, CHILD, handoff.before_backup, handoff.after_backup, self.original)
        self.assertEqual(rotation_report.analyze(*args), result)
        self.assertNotEqual(result["before_configuration"], result["after_configuration"])
        with self.assertRaisesRegex(ValueError, "backup approval"):
            rotation_report.analyze(*args[:4], args[5], args[4], self.original)
        folder = self.output / "rotation"
        for name in ("before/backup-0.attempts", "after/3.payment", "old.payment",
                     "after/reading", "before/registry/vk.bin"):
            path = folder / name
            raw = path.read_bytes()
            path.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
            with self.subTest(name=name), self.assertRaises(ValueError):
                rotation_report.analyze(*args)
            path.write_bytes(raw)
        # Even an internally consistent second preflight must not authorize
        # other changes at this boundary.
        changed = folder / "after/registry/vk.bin"
        vk = changed.read_bytes()
        changed.write_bytes(vk + b"x")
        updated = preflight.configuration_digest(folder / "after")
        for role in VOTERS:
            filename = self.output / role / "preflight-2.json"
            raw = filename.read_text()
            filename.write_text(raw.replace(result["after_configuration"], updated))
        with self.assertRaisesRegex(ValueError, "only the backup"):
            rotation_report.analyze(*args)
        # Editing both snapshots and every accompanying configuration
        # claim can keep them consistent with each other, but not with the
        # independently retained digest from initial provisioning.
        prior = folder / "before/registry/vk.bin"
        prior.write_bytes(vk + b"x")
        replaced = preflight.configuration_digest(folder / "before")
        for role in VOTERS:
            filename = self.output / role / "preflight-1.json"
            filename.write_text(filename.read_text().replace(self.original, replaced))
        record = self.output / "rotation.json"
        original = record.read_bytes()
        forged = dict(result, before_configuration=replaced, after_configuration=updated)
        record.write_text(json.dumps(forged))
        with self.assertRaisesRegex(ValueError, "configuration approval"):
            rotation_report.analyze(*args)
        record.write_bytes(original)
        prior.write_bytes(vk)
        for role in VOTERS:
            filename = self.output / role / "preflight-1.json"
            filename.write_text(filename.read_text().replace(replaced, self.original))
        changed.write_bytes(vk)
        for role in VOTERS:
            filename = self.output / role / "preflight-2.json"
            filename.write_text(filename.read_text().replace(updated, result["after_configuration"]))
        replacement = folder / "before/registry/0.pub"
        replacement.unlink()
        replacement.symlink_to(folder / "after/registry/0.pub")
        with self.assertRaises(OSError):
            rotation_report.analyze(*args)
        entry = old.queued(3).name
        prior = self.root / "offline-v3/queue" / entry
        store(prior, prior.read_bytes())
        with self.assertRaisesRegex(ValueError, "original queue"):
            handoff.previous(self.root)

    def test_interrupted_rotation_report(self):
        change = rotation.rotate_interrupted(self.root, PIN, {"checkpoint": PARENT},
                                             self.root / "issuer/public-2", self.sockets,
                                             before_configuration=self.original)
        self.stage(2, PARENT, CHILD)
        for role in rotation.ROLES:
            (self.root / role).rename(self.root / f"offline-{role}")
        change.previous(self.root)
        expected = change.report(self.root, self.output, {"checkpoint": CHILD})
        args = (self.output, PIN, PARENT, CHILD, change.before_backup, change.after_backup, self.original)
        pin = change.approval_sha256
        self.assertEqual(rotation_report.analyze(*args, pin), expected)
        rows = expected["installation"]["controllers"]
        self.assertEqual([r["exit_code"] for r in rows], [73, 73, 0, 0])
        self.assertEqual([r["installed"] for r in rows],
                         [["issuer", "relay", "v0", "v1"], ["v2"], ["v3", "backup"], []])
        with self.assertRaisesRegex(ValueError, "independent approval"):
            rotation_report.analyze(*args)
        with self.assertRaisesRegex(ValueError, "approval digest"):
            rotation_report.analyze(*args, PIN)

        evidence = self.output / "installation.json"
        raw = evidence.read_bytes()
        for index, key, value in [(0, "exit_code", 0), (1, "pid", rows[0]["pid"]),
                                  (1, "configurations", rows[0]["configurations"]),
                                  (2, "boundary_sha256", PIN), (3, "installed", ["backup"])]:
            data = json.loads(raw)
            data["controllers"][index][key] = value
            evidence.write_bytes(backup_install._encode(data))
            with self.subTest(key=key), self.assertRaises(ValueError):
                rotation_report.analyze(*args, pin)
        evidence.write_bytes(raw)
        grant = self.output / backup_install.FILE
        body = json.loads(grant.read_bytes())
        body["checkpoint"] = CHILD
        changed = backup_install._encode(body)
        grant.write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "approval digest"):
            rotation_report.analyze(*args, pin)
        with self.assertRaisesRegex(ValueError, "differs from the checked rotation"):
            rotation_report.analyze(*args, sha256(changed).hexdigest())


if __name__ == "__main__":
    if sys.argv[1:2] == ["--interrupt"]:
        interrupted_controller(Path(sys.argv[2]), sys.argv[3], int(sys.argv[4]))
    unittest.main()
