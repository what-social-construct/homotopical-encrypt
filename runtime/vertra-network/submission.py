"""One authenticated hop for a Vertra submission.

The operator fixes the peer certificate and the next endpoint. A relay can
pass the unchanged inner bytes to send() or durably enqueue them for a later
handoff. The acknowledgement only attests to the immediate peer's callback.
The application verifies the inner signature, destination and replay policy.
"""

from hashlib import sha256
import socket
from time import monotonic

from network import (ACK_TIMEOUT, IO_TIMEOUT, MAX_PACKET, FrameReader, Link, read_exact,
                     validate_endpoint, write_frame)

SUBMIT = b"VERTRA_SUBMIT_V1"
ACK = b"VERTRA_SUBMIT_ACK_V1"
MAX_SUBMISSION = MAX_PACKET - len(SUBMIT)


def _receipt(packet):
    return ACK + sha256(packet).digest()


def send(endpoint, keys, data, *, timeout=None):
    """Submit one nonempty envelope to (literal IPv4, port, pinned PEM text).

    A short optional deadline covers connect, handshake, send and receipt
    together for queue-only operations that do not wait for ledger replay.
    """
    if not isinstance(data, bytes) or not 1 <= len(data) <= MAX_SUBMISSION:
        raise ValueError("invalid submission size")
    if timeout is not None and (type(timeout) not in (int, float) or not 0 < timeout <= ACK_TIMEOUT):
        raise ValueError("invalid submission timeout")
    deadline = None if timeout is None else monotonic() + timeout

    def remaining(bound):
        if deadline is None:
            return bound
        left = deadline - monotonic()
        if left <= 0:
            raise socket.timeout("submission timed out")
        return min(bound, left)

    host, port, peer = endpoint
    validate_endpoint(host, port)
    link = Link(port, (keys / "tls.pem").read_text(), peer)
    packet = SUBMIT + data
    expected = _receipt(packet)
    with socket.create_connection((host, port), timeout=remaining(IO_TIMEOUT)) as raw:
        with link.wrap(raw, keys, server=False, timeout=remaining(IO_TIMEOUT)) as stream:
            stream.settimeout(remaining(IO_TIMEOUT))
            write_frame(stream, packet)
            if read_exact(FrameReader(stream, remaining(ACK_TIMEOUT)), len(expected)) != expected:
                raise ValueError("wrong submission acknowledgement")


def receive(listener, keys, peer_pem_string, accept, *, max_bytes=MAX_SUBMISSION,
            alternate_sender=None):
    """Accept one TLS connection. A callback must raise or return False on rejection.

    max_bytes bounds only the inner bytes. The caller controls the listening
    socket's accept timeout and can reuse it after either success or failure.
    An optional second client pin permits the approved backup relay on the
    same listener. Neither a packet field nor an address selects a pin.
    """
    if type(max_bytes) is not int or not 1 <= max_bytes <= MAX_SUBMISSION:
        raise ValueError("invalid submission limit")
    if listener.family != socket.AF_INET:
        raise ValueError("expected an IPv4 listener")
    _, port = validate_endpoint(*listener.getsockname())
    link = Link(port, peer_pem_string, (keys / "tls.pem").read_text())
    raw, _ = listener.accept()
    with raw, link.wrap(raw, keys, server=True, alternate_sender=alternate_sender) as stream:
        reader = FrameReader(stream)
        size = int.from_bytes(read_exact(reader, 4), "big")
        if not len(SUBMIT) < size <= len(SUBMIT) + max_bytes:
            raise ValueError("invalid submission size")
        packet = read_exact(reader, size)
        if not packet.startswith(SUBMIT):
            raise ValueError("wrong submission domain")
        if accept(packet[len(SUBMIT):]) is False:
            raise ValueError("submission rejected")
        stream.settimeout(IO_TIMEOUT)
        stream.sendall(_receipt(packet))
