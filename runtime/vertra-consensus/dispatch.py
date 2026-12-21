"""Signed, expiring Vertra payment references. All paths and addresses are local policy."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "vertra-network"))
from network import fingerprint, listen, parse_endpoint
import submission

# One operation, fixed field order, no remotely chosen names or target addresses.
DOMAIN = b"VERTRA_PAYMENT_REFS_V1"
DOMAIN_V2 = b"VERTRA_PAYMENT_REFS_V2"
MAX_ATTEMPTS = 4
QUEUE_TIMEOUT = 5  # Queue ACK only, never a wait for remote Lean verification.
FIELDS = ("cell", "ticks", "1.proof", "2.proof")
HEADER = struct.Struct(">QQBQQ32s32s32s")
EPOCH = 1
MAX_LIFETIME = 3600
SIZE = len(DOMAIN) + HEADER.size + 32 * len(FIELDS) + 64


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(value):
    check(type(value) is str and len(value) == 64, "expected a SHA-256 pin")
    raw = bytes.fromhex(value)
    check(len(raw) == 32 and raw.hex() == value, "expected canonical SHA-256 pin")
    return raw


def unique_fields(pairs):
    result = dict(pairs)
    check(len(result) == len(pairs), "duplicate JSON field")
    return result


def read(path, limit=8192):
    with path.open("rb") as source:
        value = source.read(limit + 1)
    check(len(value) <= limit, "oversized local file")
    return value


def store(path, data, *, immutable=False):
    """Acknowledge only a complete, synced record. Exact retries share its inode."""
    created = not path.parent.exists()
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    if created or immutable:
        # The first queued file also needs its containing directory entry.
        fd = os.open(path.parent.parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(data)
            tmp.flush()
            os.fsync(tmp.fileno())
            if immutable:
                try:
                    os.link(tmp.name, path)
                except FileExistsError:
                    check(read(path, len(data)) == data, "different submission already queued")
            else:
                os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def crypt(command, key, body, signature=None):
    with TemporaryDirectory() as directory:
        message, sig = Path(directory) / "message", Path(directory) / "signature"
        message.write_bytes(body)
        if signature is not None:
            sig.write_bytes(signature)
        try:
            result = subprocess.run([os.environ.get("VERTRA_KEYS", "hcp-relay-keys"),
                                     command, key, message, sig], capture_output=True, timeout=10)
        except subprocess.TimeoutExpired as error:
            raise ValueError("submission signature helper timed out") from error
        check(result.returncode == 0, f"submission {command} failed")
        return read(sig, 64)


@dataclass(frozen=True)
class Context:
    committee: str
    height: int
    parent: str

    def __post_init__(self):
        digest(self.committee)
        check(type(self.height) is int and 1 <= self.height < 2**64, "invalid height")
        check((self.parent == "genesis") == (self.height == 1), "wrong genesis height")
        if self.height != 1:
            digest(self.parent)

    def prefix(self, recipient, issued, expires, path, domain=DOMAIN):
        check(type(recipient) is int and 0 <= recipient < 4, "invalid recipient")
        parent = bytes(32) if self.height == 1 else digest(self.parent)
        return domain + HEADER.pack(EPOCH, self.height, recipient, issued, expires,
                                    digest(self.committee), parent, path)


@dataclass(frozen=True)
class Payment:
    recipient: int
    issued: int
    expires: int
    refs: dict


class Route:
    """The local trust directory fixes the submitter, ordered relays and audience."""

    def __init__(self, home, context, allow_remote=False):
        self.home, self.context = home, context
        trust = home / "trust"
        self.public = trust / "issuer.pub"
        self.keys = home / "tls"
        config = json.loads(read(trust / "route.json"), object_pairs_hook=unique_fields)
        voters = ("v0", "v1", "v2", "v3")
        check(type(config) is dict and set(config) in ({"relay", *voters}, {"relay", "backup", *voters}),
              "wrong route roles")
        dual = "backup" in config
        check(dual == (trust / "backup.pem").exists(), "backup endpoint and pin must agree")
        self.relays = ("relay", "backup") if dual else ("relay",)
        self.domain = DOMAIN_V2 if dual else DOMAIN
        self.pems = {k: read(trust / f"{k}.pem").decode("ascii")
                     for k in ("issuer", *self.relays, *voters)}
        self.ids = {k: digest(fingerprint(p)) for k, p in self.pems.items()}
        check(len(set(self.ids.values())) == len(self.ids), "TLS identities must be distinct")
        self.endpoints = {k: (*parse_endpoint(config[k], allow_remote=allow_remote), self.pems[k])
                          for k in (*self.relays, *voters)}
        check(len({a[:2] for a in self.endpoints.values()}) == len(config), "duplicate route endpoint")

    def require_role(self, name):
        check(digest(fingerprint((self.keys / "tls.pem").read_text())) == self.ids[name],
              "wrong local route identity")

    def relay_role(self):
        own = digest(fingerprint((self.keys / "tls.pem").read_text()))
        for name in self.relays:
            if self.ids[name] == own:
                return name
        raise ValueError("wrong local route identity")

    def path(self, i):
        check(type(i) is int and i in range(4), "invalid recipient")
        if self.domain == DOMAIN:
            return sha256(self.ids["issuer"] + self.ids["relay"] + self.ids[f"v{i}"]).digest()
        # Both relays carry the exact same inner submission. The signer fixes
        # their order, the permitted addresses and the attempt limit.
        h = sha256(b"VERTRA_RELAY_SET_V2" + bytes([MAX_ATTEMPTS]) + self.ids["issuer"])
        for role in (*self.relays, f"v{i}"):
            host, port, _ = self.endpoints[role]
            h.update(self.ids[role] + socket.inet_aton(host) + port.to_bytes(2, "big"))
        return h.digest()

    def prefix(self, i, issued, expires):
        return self.context.prefix(i, issued, expires, self.path(i), self.domain)

    def issue(self, i, refs, lifetime=1800, now=None):
        self.require_role("issuer")
        check(type(lifetime) is int and 0 < lifetime <= MAX_LIFETIME, "invalid submission lifetime")
        issued = int(time.time()) if now is None else now
        check(set(refs) == set(FIELDS) and all(isinstance(d, bytes) and len(d) == 32 for d in refs.values()),
              "expected exactly four object digests")
        body = self.prefix(i, issued, issued + lifetime)
        body += b"".join(refs[k] for k in FIELDS)
        data = body + crypt("sign", self.home / "issuer.seed", body)
        self.verify(data, i, now=issued)
        return data

    def verify(self, data, expected=None, now=None):
        check(len(data) == SIZE, "wrong submission size")
        _, _, i, issued, expires, *_ = HEADER.unpack_from(data, len(DOMAIN))
        check(expected is None or (type(expected) is int and expected == i), "wrong submission recipient")
        prefix = self.prefix(i, issued, expires)
        check(data.startswith(prefix), "wrong operation, path or checkpoint context")
        clock = int(time.time()) if now is None else now
        check(0 < expires - issued <= MAX_LIFETIME and issued <= clock < expires,
              "submission expired or outside its permitted window")
        crypt("verify", self.public, data[:-64], data[-64:])
        refs = {name: data[pos:pos + 32] for name, pos in
                zip(FIELDS, range(len(prefix), len(data) - 64, 32))}
        return Payment(i, issued, expires, refs)

    def queued(self, i):
        # Disjoint queues for different committees, parent pins and TLS paths.
        scope = self.prefix(i, 0, 0) + read(self.public, 32)
        return self.home / "queue" / f"{sha256(scope).hexdigest()}.payment"

    def recorded(self, i):
        """Verify a stored envelope at issuance solely to inspect its retry window."""
        data = read(self.queued(i), SIZE)
        check(len(data) == SIZE, "truncated queue record")
        issued = HEADER.unpack_from(data, len(DOMAIN))[3]
        return self.verify(data, i, now=issued)

    def accept(self, data, expected=None):
        payment = self.verify(data, expected)
        path = self.queued(payment.recipient)
        with (self.home / "queue.lock").open("ab") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            renew = False
            if path.exists() and read(path, SIZE) != data:
                old = self.recorded(payment.recipient)
                renew = old.expires <= payment.issued and old.refs == payment.refs
                check(renew, "different submission already queued")
            check(payment.issued <= int(time.time()) < payment.expires, "expired before queueing")
            store(path, data, immutable=not renew)
        return payment

    def listener(self, role, fd=None):
        self.require_role(role)
        host, port, _ = self.endpoints[role]
        # Route.__init__ has already required explicit opt-in for remote addresses.
        if fd is None:
            server = listen(port, host=host, allow_remote=True)
        else:
            server = socket.socket(fileno=fd)
            check(server.getsockname() == (host, port), "wrong inherited listener")
        server.settimeout(None)
        return server

    def receive(self, server, expected=None):
        if expected is None:
            self.relay_role()
            sender, alternate = "issuer", None
        else:
            check(type(expected) is int and expected in range(4), "invalid recipient")
            self.require_role(f"v{expected}")
            sender, alternate = "relay", self.pems.get("backup")
        submission.receive(server, self.keys, self.pems[sender],
                           lambda data: self.accept(data, expected), max_bytes=SIZE,
                           alternate_sender=alternate)

    def _reserve(self, role, payment, data):
        """Under queue.lock, sync one attempt before connecting, even if it fails.

        One fixed-width digest per attempt identifies the actual envelope.
        The first digest covers the stable route, references and local role.
        A later signed validity window does not replenish the budget.
        """
        i = payment.recipient
        path = self.queued(i).with_suffix(".attempts")
        refs = b"".join(payment.refs[k] for k in FIELDS)
        scope = sha256(b"VERTRA_FORWARD_V2" + self.prefix(i, 0, 0) + self.ids[role] + refs).digest()
        log = scope
        if os.path.lexists(path):
            log = read(path, 32 * (MAX_ATTEMPTS + 1))
            check(len(log) >= 64 and len(log) % 32 == 0 and log.startswith(scope),
                  "invalid relay attempt record")
        check(len(log) < 32 * (MAX_ATTEMPTS + 1), "relay attempt limit exhausted")
        store(path, log + sha256(data).digest())

    def forward(self, i):
        role = self.relay_role()
        with (self.home / "queue.lock").open("ab") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            data = read(self.queued(i), SIZE)
            payment = self.verify(data, i)
            if self.domain == DOMAIN_V2:
                self._reserve(role, payment, data)
        check(payment.issued <= int(time.time()) < payment.expires, "expired before forwarding")
        if self.domain == DOMAIN_V2:
            submission.send(self.endpoints[f"v{i}"], self.keys, data, timeout=QUEUE_TIMEOUT)
        else:
            submission.send(self.endpoints[f"v{i}"], self.keys, data)

    def publish(self, refs, lifetime=1800):
        self.require_role("issuer")
        envelopes = []
        for i in range(4):
            # After a lost acknowledgement, resend exactly the original bytes.
            path = self.queued(i)
            if not path.exists() or self.recorded(i).expires <= int(time.time()):
                self.accept(self.issue(i, refs, lifetime), i)
            data = read(path, SIZE)
            check(self.verify(data, i).refs == refs, "queued object references differ")
            if self.domain == DOMAIN:
                submission.send(self.endpoints["relay"], self.keys, data)
            else:
                envelopes.append(data)
        if not envelopes:
            return

        # One worker per approved queue. A slow primary cannot stall the
        # backup. Each attempts every recipient once, including after a lost ACK.
        def deliver(relay):
            missing = []
            for i, data in enumerate(envelopes):
                try:
                    submission.send(self.endpoints[relay], self.keys, data, timeout=QUEUE_TIMEOUT)
                except (OSError, EOFError, ValueError) as error:
                    missing.append(f"{relay}/v{i} ({type(error).__name__})")
            return missing

        with ThreadPoolExecutor(max_workers=len(self.relays)) as pool:
            missing = [item for errors in pool.map(deliver, self.relays) for item in errors]
        if missing:
            total = len(envelopes) * len(self.relays)
            raise OSError(f"{total - len(missing)}/{total} queue acknowledgements, missing " +
                          ", ".join(missing))


def context_args(parser):
    parser.add_argument("home", type=Path)
    parser.add_argument("committee")
    parser.add_argument("height", type=int)
    parser.add_argument("parent")
    parser.add_argument("--allow-remote", action="store_true")


def configured(args):
    return Route(args.home, Context(args.committee, args.height, args.parent), args.allow_remote)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="command", required=True)
    publish = actions.add_parser("publish")
    context_args(publish)
    publish.add_argument("inputs", type=Path)
    publish.add_argument("--lifetime", type=int, default=1800)
    queue = actions.add_parser("queue")
    context_args(queue)
    queue.add_argument("--fd", type=int)
    forward = actions.add_parser("forward")
    context_args(forward)
    forward.add_argument("id", type=int, choices=range(4))
    args = parser.parse_args()
    route = configured(args)
    if args.command == "publish":
        try:
            if route.domain == DOMAIN_V2:
                import observation
                refs = observation.submission_refs(args.home / "registry/observation.pub",
                                                   route.context, args.inputs)
            else:
                refs = {k: sha256(read(args.inputs / k, 1024)).digest() for k in FIELDS}
            route.publish(refs, args.lifetime)
        except (OSError, ValueError) as error:
            parser.error(str(error))
    elif args.command == "forward":
        route.forward(args.id)
    else:
        with route.listener(route.relay_role(), args.fd) as server:
            print("Relay accepting authorized submissions", flush=True)
            while True:
                try:
                    route.receive(server)
                except (OSError, EOFError, ValueError) as error:
                    print("Submission refused:", error, file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
