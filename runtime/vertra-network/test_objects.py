"""Loopback checks for the standalone, mutually authenticated object provider."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import socket
import ssl
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep
import unittest

from network import HOST, MAX_PACKET, Link, listen, read_exact, read_frame
from objects import GET, MAX_OBJECT, Source, fetch, obtain, put, read


def certificate(keys):
    return (keys / "tls.pem").read_text()


def tls_identity(keys):
    keys.mkdir(mode=0o700)
    subprocess.run([
        "openssl", "req", "-new", "-x509", "-nodes", "-newkey", "rsa:2048",
        "-days", "1", "-sha256", "-subj", f"/CN=vertra-{keys.name}",
        "-keyout", keys / "tls.key", "-out", keys / "tls.pem",
    ], check=True, stderr=subprocess.PIPE)
    return keys


def frame(data):
    return len(data).to_bytes(4, "big") + data


class ObjectTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = TemporaryDirectory()
        cls.addClassCleanup(root.cleanup)
        cls.client, cls.other, cls.primary, cls.backup = [
            tls_identity(Path(root.name) / name) for name in ("client", "other", "primary", "backup")
        ]

    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.public = Path(root.name) / "public"
        self.data = b"exact public object\x00\xff"
        self.address = sha256(self.data).digest()
        put(self.public, self.data, self.address)

    @contextmanager
    def provider(self, keys, directory):
        with listen() as listener:
            source = Source(listener.getsockname()[1], certificate(keys))
            fd = listener.fileno()
            process = subprocess.Popen([
                sys.executable, "-B", Path(__file__).with_name("objects.py"), str(fd),
                keys, directory, self.client / "tls.pem", self.other / "tls.pem",
            ], pass_fds=(fd,))
        try:
            yield source
        finally:
            exited = process.poll()
            process.terminate()
            process.wait(timeout=5)
            self.assertIsNone(exited, "provider stopped during a request")

    def test_identity_hint_requires_the_matching_client_and_server_certificates(self):
        with self.provider(self.primary, self.public) as source:
            for slot, keys in [(0, self.other), (1, self.client), (0, self.backup), (2, self.client)]:
                with self.subTest(slot=slot, keys=keys.name):
                    with self.assertRaises((EOFError, OSError)):
                        source.get(slot, keys, self.address)
            swapped = Source(source.port, certificate(self.backup))
            with self.assertRaises(ssl.SSLError):
                swapped.get(0, self.client, self.address)
            self.assertEqual(source.get(0, self.client, self.address), self.data)
            self.assertEqual(source.get(1, self.other, self.address), self.data)

    def test_static_loopback_bind_and_remote_opt_in(self):
        cli = [sys.executable, "-B", Path(__file__).with_name("objects.py"), "--bind"]
        paths = [self.primary, self.public, self.client / "tls.pem"]
        rejected = subprocess.run([*cli, "192.0.2.1:443", *paths], capture_output=True, timeout=5)
        self.assertEqual(rejected.returncode, 2)
        self.assertIn(b"require --allow-remote", rejected.stderr)
        with self.assertRaises(ValueError):
            Source(443, certificate(self.primary), host="localhost")
        with listen() as reservation:
            port = reservation.getsockname()[1]
        source = Source(port, certificate(self.primary), host=HOST)
        proc = subprocess.Popen([*cli, f"{HOST}:{port}", *paths])
        try:
            deadline = monotonic() + 5
            while True:
                try:
                    data = source.get(0, self.client, self.address)
                    break
                except ConnectionRefusedError:
                    if proc.poll() is not None or monotonic() >= deadline:
                        self.fail("static loopback provider failed to start")
                    sleep(0.02)
            self.assertEqual(data, self.data)
        finally:
            proc.terminate()
            proc.wait(timeout=5)

    def test_explicit_local_publication_and_repair(self):
        root = self.public.parent
        imported = root / "mirror"
        cli = [sys.executable, "-B", Path(__file__).with_name("objects.py"), "publish", imported]
        inputs = {root / "public cell": self.data, root / "proof": bytes(MAX_OBJECT)}
        for path, data in inputs.items():
            path.write_bytes(data)
        result = subprocess.run([*cli, *inputs], capture_output=True, text=True, check=True, timeout=5)
        self.assertEqual(result.stdout.splitlines(), [
            f"{sha256(data).hexdigest()}  {path}" for path, data in inputs.items()
        ])
        with self.provider(self.primary, imported) as mirror:
            for data in inputs.values():
                self.assertEqual(mirror.get(0, self.client, sha256(data).digest()), data)
            (imported / self.address.hex()).write_bytes(b"bad")
            subprocess.run([*cli, root / "public cell"], capture_output=True, check=True, timeout=5)
            self.assertEqual(mirror.get(0, self.client, self.address), self.data)
        (root / "link").symlink_to(root / "proof")
        os.link(root / "proof", root / "hard-link")
        os.mkfifo(root / "fifo")
        (root / "oversized").write_bytes(bytes(MAX_OBJECT + 1))
        for path in ["link", "hard-link", "fifo", "oversized", "mirror", "missing"]:
            with self.subTest(path=path):
                failed = subprocess.run([*cli, root / path], capture_output=True, timeout=5)
                self.assertEqual(failed.returncode, 2)
                self.assertEqual(failed.stdout, b"")
        self.assertEqual({p.name for p in imported.iterdir()},
                         {sha256(data).hexdigest() for data in inputs.values()})

    def test_bad_length_wrong_domain_and_truncated_requests_do_not_stop_provider(self):
        packet = frame(GET + self.address)
        with self.provider(self.primary, self.public) as source:
            link = Link(source.port, certificate(self.client), source.certificate)
            invalid = [n.to_bytes(4, "big") for n in (0, len(GET) + 33, MAX_PACKET + 1)]
            invalid.append(frame(b"!" + GET[1:] + self.address))
            for payload in [*invalid, packet[:3], packet[:-1]]:
                with socket.create_connection((HOST, source.port), timeout=5) as raw:
                    raw.sendall(b"\x00")
                    with link.wrap(raw, self.client, server=False) as stream:
                        stream.sendall(payload)
                        if payload in invalid:
                            # The server must close without waiting for a declared body.
                            stream.settimeout(3)
                            self.assertEqual(stream.recv(1), b"")
                self.assertEqual(source.get(0, self.client, self.address), self.data)

    def test_size_boundary_and_nonregular_publications(self):
        with self.provider(self.primary, self.public) as source:
            for data in (b"", bytes(MAX_OBJECT)):
                address = sha256(data).digest()
                put(self.public, data, address)
                self.assertEqual(source.get(0, self.client, address), data)
            oversized = bytes(MAX_OBJECT + 1)
            address = sha256(oversized).digest()
            with self.assertRaises(ValueError):
                put(self.public, oversized, address)
            (self.public / address.hex()).write_bytes(oversized)
            with self.assertRaises(FileNotFoundError):
                source.get(0, self.client, address)
            outside = self.public.parent / "private"
            path = self.public / self.address.hex()
            path.rename(outside)
            path.symlink_to(outside)
            with self.assertRaises(FileNotFoundError):
                source.get(0, self.client, self.address)
            path.unlink()
            os.mkfifo(path)
            with self.assertRaises(FileNotFoundError):
                source.get(0, self.client, self.address)
            put(self.public, self.data, self.address)
            self.assertEqual(source.get(0, self.client, self.address), self.data)

    def test_corruption_and_verified_repair(self):
        mirror = self.public.parent / "mirror"
        put(mirror, self.data, self.address)
        path = self.public / self.address.hex()
        with self.provider(self.primary, self.public) as first, self.provider(self.backup, mirror) as second:
            path.write_bytes(b"corrupt")
            with self.assertRaises(ValueError):
                read(self.public, self.address)
            with self.assertRaises(FileNotFoundError):
                fetch([first], 0, self.client, self.address)
            with self.assertRaises(ValueError):
                put(self.public, b"substitution", self.address)
            self.assertEqual(path.read_bytes(), b"corrupt")
            data = fetch([first, second], 0, self.client, self.address)
            put(self.public, data, self.address)
            self.assertEqual(read(self.public, self.address), self.data)
            self.assertEqual(first.get(0, self.client, self.address), self.data)

    def test_resume_after_loss_rechecks_every_cached_object(self):
        cache = self.public.parent / "reader" / "objects"
        proof = b"another public object"
        digest = sha256(proof).digest()
        with self.provider(self.primary, self.public) as source:
            self.assertEqual(obtain([source], 0, self.client, self.address, cache), self.data)
            with self.assertRaises(FileNotFoundError):
                obtain([source], 0, self.client, digest, cache)
        self.assertFalse((cache / digest.hex()).exists())
        self.assertEqual(obtain([], 0, self.client, self.address, cache), self.data)
        (cache / self.address.hex()).write_bytes(b"partial")
        with self.assertRaises(FileNotFoundError):
            obtain([], 0, self.client, self.address, cache)
        put(self.public, proof, digest)
        with self.provider(self.backup, self.public) as replacement:
            for address, data in [(self.address, self.data), (digest, proof)]:
                self.assertEqual(obtain([replacement], 0, self.client, address, cache), data)
                self.assertEqual(read(cache, address), data)

    def test_pinned_provider_cannot_substitute_truncate_or_oversize_the_reply(self):
        def reply(listener, link, payload):
            raw, _ = listener.accept()
            with raw:
                raw.settimeout(5)
                self.assertEqual(read_exact(raw, 1), b"\x00")
                with link.wrap(raw, self.primary, server=True) as stream:
                    self.assertEqual(read_frame(stream), GET + self.address)
                    stream.sendall(payload)

        with self.provider(self.backup, self.public) as backup, ThreadPoolExecutor(1) as pool:
            for payload, error in [
                (frame(b"\x01other"), ValueError),
                (frame(b"\x02" + self.data), ValueError),
                (frame(b"\x00" + self.data), ValueError),
                (frame(b"\x01" + self.data)[:-1], (EOFError, ssl.SSLEOFError)),
                ((MAX_PACKET + 1).to_bytes(4, "big"), ValueError),
            ]:
                with self.subTest(payload=payload), listen() as listener:
                    listener.settimeout(5)
                    bad = Source(listener.getsockname()[1], certificate(self.primary))
                    link = Link(bad.port, certificate(self.client), bad.certificate)
                    pending = pool.submit(reply, listener, link, payload)
                    with self.assertRaises(error):
                        bad.get(0, self.client, self.address)
                    pending.result(timeout=5)
                    pending = pool.submit(reply, listener, link, payload)
                    self.assertEqual(fetch([bad, backup], 0, self.client, self.address), self.data)
                    pending.result(timeout=5)


if __name__ == "__main__":
    unittest.main()
