"""Payment dispatch regressions with real Ed25519 keys and TLS certificates.

Use VERTRA_KEYS or the local debug hcp-relay-keys binary. OpenSSL generates
temporary identities. The failover test uses IPv4 loopback.
"""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, redirect_stderr
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import dispatch as d

HERE = Path(__file__).resolve().parent
BINARY = HERE.parent / "hcp-relay-keys/target/debug/hcp-relay-keys"
COMMITTEE, PARENT = "ab" * 32, "cd" * 32
NOW = 1_800_000_000
ROLES = ("issuer", "relay", "v0", "v1", "v2", "v3")
CONTEXT = d.Context(COMMITTEE, 2, PARENT)


class DispatchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        env = patch.dict(os.environ, VERTRA_KEYS=os.environ.get("VERTRA_KEYS", str(BINARY)))
        env.start()
        cls.addClassCleanup(env.stop)
        root = TemporaryDirectory()
        cls.addClassCleanup(root.cleanup)
        cls.keys = Path(root.name)
        for role in (*ROLES, "backup"):
            folder = cls.keys / role
            folder.mkdir(mode=0o700)
            subprocess.run(["openssl", "req", "-new", "-x509", "-nodes", "-newkey", "rsa:2048",
                            "-days", "1", "-sha256", "-subj", f"/CN=vertra-{role}",
                            "-keyout", folder / "tls.key", "-out", folder / "tls.pem"],
                           check=True, stderr=subprocess.PIPE, timeout=15)
        for name in ("issuer", "other"):
            subprocess.run([os.environ["VERTRA_KEYS"], "keygen", cls.keys / f"{name}.seed",
                            cls.keys / f"{name}.pub"], check=True, timeout=10)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        clock = patch.object(d, "time")
        self.clock = clock.start()
        self.addCleanup(clock.stop)
        self.clock.time.return_value = NOW
        self.issuer, self.relay, self.recipient = map(self.route, ("issuer", "relay", "v2"))
        self.refs = {name: sha256(name.encode()).digest() for name in reversed(d.FIELDS)}
        self.data = self.issuer.issue(2, self.refs, lifetime=60)

    def route(self, role):
        home = self.root / role
        trust = home / "trust"
        trust.mkdir(parents=True)
        shutil.copytree(self.keys / role, home / "tls")
        for name in ROLES:
            shutil.copyfile(self.keys / name / "tls.pem", trust / f"{name}.pem")
        shutil.copyfile(self.keys / "issuer.pub", trust / "issuer.pub")
        if role == "issuer":
            shutil.copyfile(self.keys / "issuer.seed", home / "issuer.seed")
        config = {name: f"127.0.0.1:{6000 + i}" for i, name in enumerate(ROLES[1:])}
        (trust / "route.json").write_text(json.dumps(config))
        return d.Route(home, CONTEXT)

    def signed(self, body, name="issuer"):
        return body + d.crypt("sign", self.keys / f"{name}.seed", body)

    def dual(self, listeners=None):
        backup = self.route("backup")
        roles = [self.issuer, self.relay, backup, self.recipient]
        for role in roles:
            trust = role.home / "trust"
            shutil.copyfile(self.keys / "backup/tls.pem", trust / "backup.pem")
            path = trust / "route.json"
            config = json.loads(path.read_text())
            config["backup"] = "127.0.0.1:6005"
            for name, sock in (listeners or {}).items():
                host, port = sock.getsockname()
                config[name] = f"{host}:{port}"
            path.write_text(json.dumps(config))
        self.issuer, self.relay, self.backup, self.recipient = [d.Route(r.home, CONTEXT) for r in roles]
        self.data = self.issuer.issue(2, self.refs, lifetime=60)

    def test_dual_route_binds_order_destinations_and_attempt_limit(self):
        old, single = self.data, self.recipient
        self.dual()
        self.assertEqual(len(self.data), d.SIZE)
        self.assertTrue(self.data.startswith(b"VERTRA_PAYMENT_REFS_V2"))
        self.assertEqual(self.backup.relay_role(), "backup")
        h = sha256(b"VERTRA_RELAY_SET_V2\x04" + self.issuer.ids["issuer"])
        for role in ("relay", "backup", "v2"):
            host, port, _ = self.issuer.endpoints[role]
            h.update(self.issuer.ids[role] + socket.inet_aton(host) + port.to_bytes(2, "big"))
        self.assertEqual(d.HEADER.unpack_from(self.data, len(d.DOMAIN_V2))[-1], h.digest())
        with self.assertRaises(ValueError):
            self.recipient.accept(old, 2)
        with self.assertRaises(ValueError):
            single.accept(self.data, 2)
        with patch.object(d, "MAX_ATTEMPTS", 5), self.assertRaises(ValueError):
            self.recipient.accept(self.data, 2)
        trust = self.recipient.home / "trust"
        path = trust / "route.json"
        config = json.loads(path.read_text())
        for role in ("relay", "backup", "v2"):
            path.write_text(json.dumps({**config, role: "127.0.0.1:9999"}))
            with self.subTest(role=role), self.assertRaises(ValueError):
                d.Route(self.recipient.home, CONTEXT).accept(self.data, 2)
        path.write_text(json.dumps(dict(config, backup=config["relay"])))
        with self.assertRaisesRegex(ValueError, "duplicate route endpoint"):
            d.Route(self.recipient.home, CONTEXT)
        path.write_text(json.dumps(config))
        for dst, src in (("backup", "relay"), ("relay", "backup")):
            shutil.copyfile(self.keys / src / "tls.pem", trust / f"{dst}.pem")
        with self.assertRaises(ValueError):
            d.Route(self.recipient.home, CONTEXT).accept(self.data, 2)
        (trust / "backup.pem").unlink()
        with self.assertRaisesRegex(ValueError, "backup endpoint and pin"):
            d.Route(self.recipient.home, CONTEXT)

    def test_failed_attempts_survive_restart_and_signed_renewal(self):
        self.dual()
        self.relay.accept(self.data)
        record = self.relay.queued(2).with_suffix(".attempts")
        attempts = []

        def unavailable(endpoint, keys, data, *, timeout):
            self.assertEqual(timeout, d.QUEUE_TIMEOUT)
            attempts.append(sha256(data).digest())
            self.assertEqual(record.read_bytes()[32:], b"".join(attempts))
            raise ConnectionRefusedError

        with patch.object(d.submission, "send", side_effect=unavailable) as send:
            for _ in range(2):
                with self.assertRaises(ConnectionRefusedError):
                    d.Route(self.relay.home, CONTEXT).forward(2)
            self.clock.time.return_value += 60
            renewed = self.issuer.issue(2, self.refs)
            self.relay.accept(renewed)
            self.relay.accept(renewed)
            for _ in range(2):
                with self.assertRaises(ConnectionRefusedError):
                    d.Route(self.relay.home, CONTEXT).forward(2)
            with self.assertRaisesRegex(ValueError, "relay attempt limit exhausted"):
                d.Route(self.relay.home, CONTEXT).forward(2)
            self.assertEqual(send.call_count, 4)
        record.write_bytes(b"broken")
        with patch.object(d.submission, "send") as send, self.assertRaisesRegex(ValueError, "attempt record"):
            self.relay.forward(2)
        send.assert_not_called()

    def test_concurrent_forwards_share_a_cap_per_relay_and_recipient(self):
        self.dual()
        self.relay.accept(self.data)
        self.relay.accept(self.issuer.issue(1, self.refs))
        self.backup.accept(self.data)

        def attempt(_):
            try:
                d.Route(self.relay.home, CONTEXT).forward(2)
            except ValueError as error:
                self.assertIn("relay attempt limit exhausted", str(error))
                return False
            return True

        with patch.object(d.submission, "send") as send, ThreadPoolExecutor(8) as pool:
            self.assertEqual(sum(pool.map(attempt, range(8))), 4)
            self.assertEqual(send.call_count, 4)
            self.relay.forward(1)
            self.backup.forward(2)
            self.assertEqual(send.call_count, 6)

    def test_tls_failover_and_retry_share_one_validator_queue(self):
        with ExitStack() as stack:
            listeners = {}
            for name in ("relay", "backup", "v2"):
                sock = stack.enter_context(socket.socket())
                sock.bind(("127.0.0.1", 0))
                sock.settimeout(5)
                listeners[name] = sock
            self.dual(listeners)
            pool = stack.enter_context(ThreadPoolExecutor(2))

            def queue(route):
                listener = listeners[route.relay_role()]
                for _ in range(4):
                    route.receive(listener)

            # Primary port reserved but offline. Every backup submission
            # must proceed and the issuer must report incomplete coverage.
            listeners["backup"].listen(4)
            queued = pool.submit(queue, self.backup)
            # Some kernels silently drop SYNs to a bound, non-listening
            # socket. Shorten only the test's unavailable-port deadlines.
            with patch.object(d, "QUEUE_TIMEOUT", 1), self.assertRaisesRegex(
                    OSError, "4/8 queue acknowledgements") as partial:
                self.issuer.publish(self.refs)
            queued.result(timeout=10)
            first = []
            for i in range(4):
                self.assertIn(f"relay/v{i}", str(partial.exception))
                self.assertFalse(self.relay.queued(i).exists())
                path = self.backup.queued(i)
                first.append(path.stat())
                self.assertEqual(self.issuer.queued(i).read_bytes(), path.read_bytes())
            listeners["relay"].listen(4)
            queued = [pool.submit(queue, route) for route in (self.relay, self.backup)]
            self.clock.time.return_value += 1
            self.issuer.publish(self.refs)
            for pending in queued:
                pending.result(timeout=10)
            for i in range(4):
                data = self.issuer.queued(i).read_bytes()
                self.assertEqual(self.relay.queued(i).read_bytes(), data)
                self.assertEqual(self.backup.queued(i).read_bytes(), data)
                self.assertTrue(os.path.samestat(first[i], self.backup.queued(i).stat()))
            self.issuer.home.rename(self.root / "issuer-offline")

            # The destination is reserved, but initially has no listener.
            path = self.recipient.queued(2)
            with patch.object(d, "QUEUE_TIMEOUT", 1), self.assertRaises(OSError):
                self.relay.forward(2)
            self.assertFalse(path.exists())
            validator = listeners["v2"]
            validator.listen(4)
            accept = self.recipient.accept

            def lose_ack(data, expected):
                accept(data, expected)
                raise ValueError("simulated lost acknowledgement after persistence")

            with patch.object(self.recipient, "accept", side_effect=lose_ack):
                pending = pool.submit(self.recipient.receive, validator, 2)
                with self.assertRaises((EOFError, OSError)):
                    self.backup.forward(2)
                with self.assertRaisesRegex(ValueError, "simulated lost acknowledgement"):
                    pending.result(timeout=5)
            initial = path.stat()
            for retry in (self.backup, self.relay):
                pending = pool.submit(self.recipient.receive, validator, 2)
                d.Route(retry.home, CONTEXT).forward(2)
                pending.result(timeout=5)
                self.assertTrue(os.path.samestat(initial, path.stat()))
                self.assertEqual(path.read_bytes(), self.backup.queued(2).read_bytes())

    def test_missing_ack_does_not_skip_later_recipients(self):
        self.dual()

        def deliver(endpoint, keys, data, *, timeout):
            route = self.relay if endpoint == self.issuer.endpoints["relay"] else self.backup
            payment = route.accept(data)
            if route is self.backup and payment.recipient == 1:
                raise EOFError("lost acknowledgement")

        with patch.object(d.submission, "send", side_effect=deliver) as send:
            with self.assertRaisesRegex(OSError, "7/8 queue acknowledgements, missing backup/v1"):
                self.issuer.publish(self.refs)
            self.assertEqual(send.call_count, 8)
        for i in range(4):
            self.assertEqual(self.relay.queued(i).read_bytes(), self.backup.queued(i).read_bytes())

    def test_dual_publish_cli_verifies_observation_before_queueing(self):
        import observation
        self.dual()
        inputs, observer = self.root / "inputs", self.root / "observer"
        inputs.mkdir()
        observation.init(observer, self.issuer.home / "registry")
        for name in d.FIELDS:
            (inputs / name).write_bytes(b"100" if name == "ticks" else name.encode())
        argv = ["dispatch.py", "publish", str(self.issuer.home), COMMITTEE, "2", PARENT, str(inputs)]
        with patch.object(sys, "argv", argv), patch.object(d.submission, "send") as send:
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                d.main()
            for ticks, reason in [(99, "hold observation=Undetermined"),
                                  (401, "hold observation=Undetermined"),
                                  (98, "reject observation=Invalid")]:
                (inputs / "ticks").write_bytes(str(ticks).encode())
                observation.sign(observer, CONTEXT, inputs)
                with redirect_stderr(io.StringIO()) as log, self.assertRaises(SystemExit):
                    d.main()
                self.assertIn(reason, log.getvalue())
                self.assertFalse((self.issuer.home / "queue").exists())
                send.assert_not_called()
            (inputs / "ticks").write_bytes(b"100")
            observation.sign(observer, CONTEXT, inputs)
            (inputs / "cell").write_bytes(b"changed")
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                d.main()
            self.assertFalse((self.issuer.home / "queue").exists())
            send.assert_not_called()
            (inputs / "cell").write_bytes(b"cell")
            d.main()
            self.assertEqual(send.call_count, 8)
            signed = self.issuer.recorded(2)
            self.assertEqual(signed.refs["ticks"], sha256((inputs / "ticks").read_bytes()).digest())

    def delivery_fixture(self):
        """Build the height-two offline queues with real signatures and no sockets."""
        import observation
        with patch.dict(os.environ, VERTRA_ZK=os.environ.get("VERTRA_ZK", "unused")):
            from routed import delivery_report

        self.dual()
        for name in ("v0", "v1", "v3"):
            shutil.copytree(self.recipient.home / "trust", self.root / name / "trust")
            shutil.copytree(self.keys / name, self.root / name / "tls")
        routes = {}
        for role in (*ROLES, "backup"):
            home = (self.root / role).rename(self.root / f"offline-{role}")
            routes[role] = d.Route(home, CONTEXT)
        issuer = routes["issuer"]
        source, inputs = self.root / "source", issuer.home / "public-2"
        observation.init(source, issuer.home / "registry")
        inputs.mkdir()
        for name in d.FIELDS:
            (inputs / name).write_bytes(b"100" if name == "ticks" else name.encode())
        observation.sign(source, CONTEXT, inputs)
        refs = observation.submission_refs(issuer.home / "registry/observation.pub", CONTEXT, inputs)
        with patch.object(d.submission, "send"):
            for i in range(4):
                data = issuer.issue(i, refs, lifetime=60)
                for role in ("issuer", "relay", "backup", f"v{i}"):
                    routes[role].accept(data, i)
                routes["backup"].forward(i)
            routes["relay"].forward(1)
            routes["backup"].forward(1)

        output = self.root / "reports"
        self.report = output / "delivery-2.json"

        def inspect():
            delivery_report(self.root, output, COMMITTEE, 2, PARENT, {"checkpoint": "ef" * 32})

        return routes, refs, inspect

    def test_delivery_report_requires_intact_attempt_records(self):
        routes, refs, inspect = self.delivery_fixture()
        path = routes["backup"].queued(1).with_suffix(".attempts")
        log = path.read_bytes()
        for fault, data in (("missing", None), ("lost retry", log[:-32]),
                            ("wrong scope", bytes([log[0] ^ 1]) + log[1:]),
                            ("wrong envelope", log[:-1] + bytes([log[-1] ^ 1]))):
            with self.subTest(fault=fault):
                if data is None:
                    path.unlink()
                else:
                    path.write_bytes(data)
                with self.assertRaises(AssertionError):
                    inspect()
                self.assertFalse(self.report.exists())
        path.write_bytes(log)
        inspect()
        report = json.loads(self.report.read_text())
        self.assertEqual(report["observation_sha256"], refs["ticks"].hex())
        self.assertEqual(report["recipients"][1]["attempts"], {"relay": 1, "backup": 2})

    def test_delivery_report_rejects_altered_inbox_and_matching_bad_copies(self):
        routes, refs, inspect = self.delivery_fixture()
        issuer, inbox = routes["issuer"], routes["v0"]
        # A different genuine envelope for the same references is not an exact retry.
        inbox.queued(0).write_bytes(issuer.issue(0, refs, lifetime=30))
        self.assertEqual(inbox.recorded(0).refs, refs)
        with self.assertRaises(AssertionError):
            inspect()
        self.assertFalse(self.report.exists())

        # Even byte-identical copies with a matching attempt must authenticate.
        data = issuer.queued(0).read_bytes()
        altered = data[:-1] + bytes([data[-1] ^ 1])
        for role in ("issuer", "relay", "backup", "v0"):
            routes[role].queued(0).write_bytes(altered)
        log = routes["backup"].queued(0).with_suffix(".attempts")
        log.write_bytes(log.read_bytes()[:32] + sha256(altered).digest())
        with self.assertRaisesRegex(ValueError, "verify failed"):
            inspect()
        self.assertFalse(self.report.exists())

        # A genuine issuer signature on matching queues still has to agree
        # with the original source-signed objects, independently of the log.
        changed = dict(refs, cell=sha256(b"substituted cell").digest())
        replacement = issuer.issue(0, changed, lifetime=60)
        for role in ("issuer", "relay", "backup", "v0"):
            routes[role].queued(0).write_bytes(replacement)
        log.unlink()
        with patch.object(d.submission, "send"):
            routes["backup"].forward(0)
        with self.assertRaises(AssertionError):
            inspect()
        self.assertFalse(self.report.exists())

    def test_exact_retry_and_conflicting_valid_submissions(self):
        changed = dict(self.refs, cell=sha256(b"different cell").digest())
        conflicts = [self.issuer.issue(2, changed), self.issuer.issue(2, self.refs, lifetime=59)]
        for route, expected in [(self.relay, None), (self.recipient, 2)]:
            first = route.accept(self.data, expected)
            self.assertEqual(first, d.Payment(2, NOW, NOW + 60, self.refs))
            path = route.queued(2)
            original = path.stat()
            self.assertEqual(route.accept(self.data, expected), first)
            for other in conflicts:
                route.verify(other, expected)
                with self.assertRaises(ValueError):
                    route.accept(other, expected)
            self.assertTrue(os.path.samestat(original, path.stat()))
            self.assertEqual(path.read_bytes(), self.data)

    def test_context_and_recipient(self):
        for context in [d.Context("ef" * 32, 2, PARENT), d.Context(COMMITTEE, 3, PARENT),
                        d.Context(COMMITTEE, 2, "de" * 32), d.Context(COMMITTEE, 1, "genesis")]:
            route = d.Route(self.recipient.home, context)
            with self.subTest(context=context), self.assertRaises(ValueError):
                route.accept(self.data, 2)
            self.assertFalse(route.queued(2).exists())
        with self.assertRaises(ValueError):
            self.recipient.accept(self.issuer.issue(1, self.refs), 2)
        self.assertFalse(self.recipient.queued(1).exists())
        self.assertFalse(self.recipient.queued(2).exists())
        for args in [(COMMITTEE, 1, PARENT), (COMMITTEE, 2, "genesis"),
                     (COMMITTEE, 0, PARENT), (COMMITTEE, 2**64, PARENT),
                     (COMMITTEE.upper(), 2, PARENT), (COMMITTEE, 2, PARENT[:-2])]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                d.Context(*args)

    def test_trusted_issuer_and_signed_object_order(self):
        body = self.data[:-64]
        self.assertEqual(len(self.data), d.SIZE)
        self.assertEqual(body[-128:], b"".join(self.refs[k] for k in ("cell", "ticks", "1.proof", "2.proof")))
        changed = body[:-1] + bytes([body[-1] ^ 1]) + self.data[-64:]
        for packet in [self.signed(body, "other"), changed,
                       self.data[:-1] + bytes([self.data[-1] ^ 1])]:
            with self.assertRaisesRegex(ValueError, "verify failed"):
                self.recipient.accept(packet, 2)
        self.assertFalse(self.recipient.queued(2).exists())

    def test_tls_path_and_local_role(self):
        for role in ("issuer", "relay", "v2"):
            # Swap two real pins to preserve uniqueness but change this route.
            trust = self.recipient.home / "trust"
            for dst, src in [(role, "v3"), ("v3", role)]:
                shutil.copyfile(self.keys / src / "tls.pem", trust / f"{dst}.pem")
            alternate = d.Route(self.recipient.home, CONTEXT)
            with self.subTest(role=role), self.assertRaises(ValueError):
                alternate.accept(self.data, 2)
            for name in (role, "v3"):
                shutil.copyfile(self.keys / name / "tls.pem", trust / f"{name}.pem")
        with self.assertRaisesRegex(ValueError, "wrong local route identity"):
            self.relay.issue(2, self.refs)
        with self.assertRaisesRegex(ValueError, "wrong local route identity"):
            self.recipient.forward(2)
        self.assertFalse(self.recipient.queued(2).exists())

    def test_expiry_applies_even_to_an_exact_retry(self):
        self.recipient.accept(self.data, 2)
        self.recipient.verify(self.data, 2, now=NOW + 59)
        for clock in (NOW - 1, NOW + 60):
            self.clock.time.return_value = clock
            with self.assertRaises(ValueError):
                self.recipient.accept(self.data, 2)
        self.assertEqual(self.recipient.queued(2).read_bytes(), self.data)

    def test_renewal_requires_a_fresh_interval_and_same_references(self):
        self.recipient.accept(self.data, 2)
        self.clock.time.return_value = NOW + 60
        bad = dict(self.refs, ticks=sha256(b"changed").digest())
        with self.assertRaises(ValueError):
            self.recipient.accept(self.issuer.issue(2, bad), 2)
        renewal = self.issuer.issue(2, self.refs)
        accepted = self.recipient.accept(renewal, 2)
        self.assertEqual(accepted.issued, NOW + 60)
        self.assertEqual(self.recipient.queued(2).read_bytes(), renewal)
        other = d.Route(self.recipient.home, d.Context(COMMITTEE, 2, "ef" * 32))
        self.assertNotEqual(other.queued(2), self.recipient.queued(2))
        with self.assertRaises(ValueError):
            self.recipient.accept(self.data, 2)

    def test_malformed_wire_even_with_genuine_issuer_signature(self):
        fields = d.HEADER.unpack_from(self.data, len(d.DOMAIN))
        packets = [self.data[:-1], self.data + b"x", self.signed(b"!" + self.data[1:-64])]
        for index, value in [(0, d.EPOCH + 1), (2, 4), (4, NOW), (4, NOW - 1),
                             (4, NOW + d.MAX_LIFETIME + 1)]:
            altered = list(fields)
            altered[index] = value
            packets.append(self.signed(d.DOMAIN + d.HEADER.pack(*altered) + self.data[-192:-64]))
        for packet in packets:
            with self.assertRaises(ValueError):
                self.relay.accept(packet)
        for refs in [{}, dict(self.refs, extra=bytes(32)), dict(self.refs, ticks=bytes(31))]:
            with self.assertRaises(ValueError):
                self.issuer.issue(2, refs)
        self.assertFalse(self.relay.queued(2).exists())

    def test_lost_acknowledgement_resends_identical_bytes(self):
        with patch.object(d.submission, "send", side_effect=TimeoutError):
            with self.assertRaises(TimeoutError):
                self.issuer.publish(self.refs)
        original = self.issuer.queued(0).read_bytes()
        self.clock.time.return_value += 1
        with patch.object(d.submission, "send") as send:
            self.issuer.publish(self.refs)
            self.assertEqual(send.call_count, 4)
            self.assertEqual(send.call_args_list[0].args, (self.issuer.endpoints["relay"],
                                                           self.issuer.keys, original))
            self.relay.accept(original)
            send.reset_mock()
            self.relay.forward(0)
            send.assert_called_once_with(self.relay.endpoints["v0"], self.relay.keys, original)


if __name__ == "__main__":
    unittest.main()
