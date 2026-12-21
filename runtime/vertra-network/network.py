"""Pinned TLS connections, bounded frames and loopback signed history delivery.

Run under `lake env` from lean/. Each process gets its own private directory,
the approved route and pin, and its adjacent public TLS certificates.
"""

from dataclasses import dataclass
import hashlib
from ipaddress import IPv4Address
from pathlib import Path
import socket
import ssl
import subprocess
from tempfile import NamedTemporaryFile
from time import monotonic
from typing import Optional

MAX_PACKET = 1024 * 1024  # Count the signed hop envelope as part of the limit.
IO_TIMEOUT = 20             # Connect, TLS handshake, and ordinary socket I/O.
LEAN_TIMEOUT = 120          # One local relay command.
SYNC_TIMEOUT = 180          # One recipient replay, including certificate checks.
# C waits for two upstream signatures. A's acknowledgement then depends on
# the middle and recipient handoffs, plus C's successful ledger replay.
ACCEPT_TIMEOUT = 2 * LEAN_TIMEOUT + 2 * IO_TIMEOUT
ACK_TIMEOUT = 2 * LEAN_TIMEOUT + SYNC_TIMEOUT + 3 * IO_TIMEOUT
HOST = "127.0.0.1"
RELAY = "Protocol/Routing/LocalRelay.lean"
CHAIN = "Protocol/Storage/PublicStack/LocalChain.lean"


def _validate_host(host, allow_remote):
    if not isinstance(host, str):
        raise ValueError("expected a literal IPv4 address")
    ip = IPv4Address(host)
    # Exclude 0/8, multicast, reserved space and the limited broadcast address.
    if str(ip) != host or not 1 <= ip.packed[0] < 224:
        raise ValueError("expected a canonical unicast IPv4 address")
    if not allow_remote and not ip.is_loopback:
        raise ValueError("non-loopback endpoints require --allow-remote")


def validate_endpoint(host, port, *, allow_remote=True):
    """Check an operator-supplied unicast IPv4 address and TCP port without DNS."""
    _validate_host(host, allow_remote)
    if type(port) is not int or not 1 <= port <= 65535:
        raise ValueError("expected a TCP port from 1 through 65535")
    return host, port


def parse_endpoint(text, *, allow_remote=False):
    """Parse a CLI IP:PORT, with non-loopback use requiring explicit opt-in."""
    if not isinstance(text, str):
        raise ValueError("expected a literal IPv4 address and decimal port")
    host, _, port = text.partition(":")
    if not (1 <= len(port) <= 5 and port.isascii() and port.isdecimal() and port[0] != "0"):
        raise ValueError("expected a literal IPv4 address and decimal port")
    return validate_endpoint(host, int(port), allow_remote=allow_remote)


def run_lean(program, *args, payload=b"", timeout=LEAN_TIMEOUT):
    command = ["lean", "--run", program, *map(str, args)]
    return subprocess.run(command, input=payload, stdout=subprocess.PIPE, check=True,
                          timeout=timeout).stdout


class FrameReader:
    """Keep one absolute read deadline across the frame header and all body fragments."""

    def __init__(self, stream, timeout=IO_TIMEOUT):
        self.stream = stream
        self.deadline = monotonic() + timeout

    def recv_into(self, view):
        remaining = self.deadline - monotonic()
        if remaining <= 0:
            raise socket.timeout("frame timed out")
        self.stream.settimeout(remaining)
        return self.stream.recv_into(view)


def read_exact(stream, size):
    buf = bytearray(size)
    view = memoryview(buf)
    while view:
        n = stream.recv_into(view)
        if not n:
            raise EOFError("truncated delivery")
        view = view[n:]
    return bytes(buf)


def check_size(size):
    if not 0 < size <= MAX_PACKET:
        raise ValueError("invalid signed packet length")


def read_frame(stream):
    size = int.from_bytes(read_exact(stream, 4), "big")
    check_size(size)
    return read_exact(stream, size)


def write_frame(stream, packet):
    check_size(len(packet))
    stream.sendall(len(packet).to_bytes(4, "big") + packet)


def listen(port=0, *, host=HOST, allow_remote=False):
    """Reserve a listening endpoint, on loopback by default."""
    # Port zero asks the kernel to choose the actual port. It is never a
    # valid connection destination or a static endpoint in configuration.
    _validate_host(host, allow_remote)
    if type(port) is not int or not 0 <= port <= 65535:
        raise ValueError("invalid bind port")
    server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        # On POSIX a service can restart while a closed connection remains in
        # TIME_WAIT. Never opt in to multiple listeners sharing a port.
        server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        server.bind((host, port))
        server.listen(1)
        server.settimeout(ACCEPT_TIMEOUT)
        return server
    except BaseException:
        server.close()
        raise


def fingerprint(cert):
    return hashlib.sha256(ssl.PEM_cert_to_DER_cert(cert)).hexdigest()


@dataclass(frozen=True)
class Link:
    port: int
    sender: str     # PEM text, public
    receiver: str

    def __post_init__(self):
        if not 0 < self.port <= 65535 or fingerprint(self.sender) == fingerprint(self.receiver):
            raise ValueError("expected a listening port and two distinct certificates")

    @property
    def capability(self):
        # Both Ed25519 issuers sign the ordered pair and the listening address.
        return (f"vertra-bucket-tls-v1/{HOST}:{self.port}/"
                f"{fingerprint(self.sender)}/{fingerprint(self.receiver)}")

    def wrap(self, raw, keys, *, server, alternate_sender=None, timeout=IO_TIMEOUT):
        remote = self.sender if server else self.receiver
        own = self.receiver if server else self.sender
        if fingerprint((keys / "tls.pem").read_text()) != fingerprint(own):
            raise ValueError("wrong local TLS identity for this endpoint")
        role = ssl.PROTOCOL_TLS_SERVER if server else ssl.PROTOCOL_TLS_CLIENT
        ctx = ssl.SSLContext(role)
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        # The route binds leaf fingerprints directly. No system CA or DNS lookup.
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_REQUIRED
        # Only an explicitly provisioned submission listener can have two
        # client leaves. Outbound connections always pin one destination.
        peers = [remote]
        if alternate_sender is not None:
            if not server or fingerprint(alternate_sender) in {fingerprint(own), fingerprint(remote)}:
                raise ValueError("expected one distinct additional client pin")
            peers.append(alternate_sender)
        allowed = tuple(ssl.PEM_cert_to_DER_cert(cert) for cert in peers)
        for cert in peers:
            ctx.load_verify_locations(cadata=cert)
        ctx.load_cert_chain(keys / "tls.pem", keys / "tls.key")
        raw.settimeout(timeout)
        stream = ctx.wrap_socket(raw, server_side=server)
        if stream.getpeercert(binary_form=True) not in allowed:
            stream.close()
            raise ValueError("wrong peer certificate")
        return stream

    def deliver(self, keys, packet):
        check_size(len(packet))
        with socket.create_connection((HOST, self.port), timeout=IO_TIMEOUT) as raw:
            with self.wrap(raw, keys, server=False) as stream:
                write_frame(stream, packet)
                stream.settimeout(ACK_TIMEOUT)
                if read_exact(stream, 32) != hashlib.sha256(packet).digest():
                    raise ValueError("wrong delivery acknowledgement")


@dataclass(frozen=True)
class Peer:
    keys: Path
    route: Path
    route_pin: str
    slot: int
    incoming: Optional[Link]
    outgoing: Optional[Link]

    def hop(self, data):
        check_size(len(data))
        return run_lean(RELAY, "tcp-hop", self.route, self.route_pin, self.slot,
                        self.keys / "relay.pub", self.keys / "relay.key" if self.outgoing else "-",
                        self.incoming.capability if self.incoming else "-",
                        self.outgoing.capability if self.outgoing else "-", payload=data)

    def packet(self, bucket):
        if self.incoming or not self.outgoing:
            raise ValueError("expected a source")
        with bucket.open("rb") as source:
            return self.hop(source.read(MAX_PACKET + 1))

    def send(self, bucket):
        packet = self.packet(bucket)
        self.outgoing.deliver(self.keys, packet)

    def serve_once(self, listener, replica=None):
        """Acknowledge only after downstream confirmation or checked replica sync."""
        if not self.incoming or listener.getsockname() != (HOST, self.incoming.port):
            raise ValueError("wrong listening endpoint")
        if (self.outgoing is None) != (replica is not None):
            raise ValueError("only the recipient requires replica pins")
        # A freshly spawned worker receives the socket descriptor, without
        # the parent process's Python timeout state.
        listener.settimeout(ACCEPT_TIMEOUT)
        raw, _ = listener.accept()
        with raw, self.incoming.wrap(raw, self.keys, server=True) as stream:
            packet = read_frame(stream)
            checked = self.hop(packet)
            if self.outgoing:
                self.outgoing.deliver(self.keys, checked)
            else:
                replica.sync(checked)
            stream.sendall(hashlib.sha256(packet).digest())
            if replica is not None:
                return checked


@dataclass(frozen=True)
class Replica:
    store: Path
    parent: str
    target: str

    def command(self, current, filename):
        return CHAIN, "sync-bucket", self.store, current, filename, self.target

    def sync(self, bucket):
        # A restart after a lost acknowledgement can find the target already
        # active. Never adopt any other local tip, or a pin from the sender.
        current = (self.store / "public-history").read_bytes().hex()
        if current not in (self.parent, self.target):
            raise ValueError("unexpected replica tip")
        with NamedTemporaryFile() as staged:
            staged.write(bucket)
            staged.flush()
            result = run_lean(*self.command(current, staged.name), timeout=SYNC_TIMEOUT)
            if result.strip() != self.target.encode("ascii"):
                raise ValueError("unexpected synchronized history")


@dataclass(frozen=True)
class CertifiedReplica(Replica):
    """Use a local committee pin and certificate on every delivery, including retries."""
    registry: Path
    committee_pin: str
    certificate: Path

    def command(self, current, filename):
        return ("../runtime/vertra-validator/Run.lean", "sync", self.registry, self.committee_pin,
                self.store, current, filename, self.target, self.certificate)
