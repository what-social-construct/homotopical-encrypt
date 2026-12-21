"""Exercise real loopback sockets, fresh processes and a persistent replica."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from multiprocessing import get_context
import os
from pathlib import Path
import socket
import ssl
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from network import (ACK_TIMEOUT, CHAIN, HOST, IO_TIMEOUT, LEAN_TIMEOUT, MAX_PACKET, RELAY,
                     CertifiedReplica, Link, Peer, Replica, listen, read_frame, run_lean, write_frame)


def chain(*args):
    return run_lean(CHAIN, *args).decode().strip()


def relay(*args):
    return run_lean(RELAY, *args).decode().strip()


def keys(folder):
    folder.mkdir(mode=0o700)
    subprocess.run([os.environ["HCP_RELAY_KEYS"], "keygen", folder / "relay.key",
                    folder / "relay.pub"], check=True)
    subprocess.run(["openssl", "req", "-new", "-x509", "-nodes", "-newkey", "rsa:2048",
                    "-days", "1", "-sha256",
                    "-subj", f"/CN=vertra-{folder.name}", "-keyout", folder / "tls.key",
                    "-out", folder / "tls.pem"], check=True, stderr=subprocess.PIPE)


def route(root, via, middle, recipient):
    a, b, c = [root / name for name in ("a", via, "c")]
    ca, cb, cc = [(node / "tls.pem").read_text() for node in (a, b, c)]
    ab = Link(middle.getsockname()[1], ca, cb)
    bc = Link(recipient.getsockname()[1], cb, cc)
    pairs = []
    for node, prev, incoming, nxt, outgoing in (
        (a, None, None, b, ab), (b, a, ab, c, bc), (c, b, bc, None, None)
    ):
        pub, ad = node / "relay.pub", node / f"via-{via}.ad"
        relay("advertise", "delivery", 1, pub, node / "relay.key",
              prev / "relay.pub" if prev else "-", incoming.capability if incoming else "-",
              nxt / "relay.pub" if nxt else "-", outgoing.capability if outgoing else "-", ad)
        pairs.extend((pub, ad))
    approved = root / f"via-{via}.route"
    pin = relay("plan", "delivery", 1, approved, *pairs)
    return (Peer(a, approved, pin, 0, None, ab), Peer(b, approved, pin, 1, ab, bc),
            Peer(c, approved, pin, 2, bc, None), middle)


def routes(root, middle, alternate, recipient):
    # Both routes are approved while the endpoint identities are available.
    for name in ("a", "b", "c", "d"):
        keys(root / name)
    primary = route(root, "b", middle, recipient)
    backup = route(root, "d", alternate, recipient)
    assert primary[0].route_pin != backup[0].route_pin
    assert (root / "b" / "relay.pub").read_bytes() != (root / "d" / "relay.pub").read_bytes()
    return primary, backup


def disconnect(peer, bucket):
    # Abort after writing the full frame, before learning whether B or C accepted.
    packet = peer.packet(bucket)
    (peer.keys / "first.packet").write_bytes(packet)
    link = peer.outgoing
    with socket.create_connection((HOST, link.port), timeout=IO_TIMEOUT) as raw:
        with link.wrap(raw, peer.keys, server=False) as stream:
            write_frame(stream, packet)


def rejects(error, action, *args):
    try:
        action(*args)
    except error:
        return
    raise AssertionError(f"unexpected success from {action}")


def forward(peer, listener, drop_ack):
    try:
        peer.serve_once(listener)
    except (ConnectionResetError, BrokenPipeError, ssl.SSLEOFError):
        if not drop_ack:
            raise


def receive(peer, listener, replica, received):
    # Save exactly what was accepted for comparison by the test harness.
    checked = peer.serve_once(listener, replica)
    with received.open("xb") as output:
        output.write(checked)


def transfer(path, recipient, bucket, replica, attempt):
    a, b, c, middle = path
    received = c.keys / f"{b.keys.name}-{attempt.__name__}.bucket"
    # Fresh workers inherit the signed listening sockets at spawn.
    spawn = get_context("spawn")
    peers = [
        spawn.Process(target=receive, args=(c, recipient, replica, received), name="recipient"),
        spawn.Process(target=forward, args=(b, middle, attempt == disconnect), name="relay"),
        spawn.Process(target=attempt, args=(a, bucket), name="source"),
    ]
    deadline = monotonic() + LEAN_TIMEOUT + ACK_TIMEOUT + 3 * IO_TIMEOUT
    try:
        for peer in peers:
            peer.start()
        for peer in reversed(peers):
            peer.join(max(0, deadline - monotonic()))
            if peer.exitcode != 0:
                raise RuntimeError(f"{peer.name} failed to deliver, exit code {peer.exitcode}")
    finally:
        for peer in peers:
            if peer.is_alive():
                peer.terminate()
                peer.join()
    assert received.read_bytes() == bucket.read_bytes()


def retry(primary, backup, recipient, bucket, replica):
    tip = replica.store / "public-history"
    assert tip.read_bytes().hex() == replica.parent
    assert replica.parent != replica.target
    transfer(primary, recipient, bucket, replica, disconnect)
    assert tip.read_bytes().hex() == replica.target
    published = tip.stat()

    def unchanged():
        assert tip.read_bytes().hex() == replica.target
        assert os.path.samestat(published, tip.stat()), "retry republished the history"

    # A remains the authorized sender, but the envelope it signed for B
    # must fail at D even on A's correctly authenticated TLS connection.
    a, d, _, replacement = backup
    rejects(subprocess.CalledProcessError, replace(a, route_pin=primary[0].route_pin).packet, bucket)
    with ThreadPoolExecutor(1) as workers:
        pending = workers.submit(d.serve_once, replacement)
        stale = (a.keys / "first.packet").read_bytes()
        rejects((EOFError, OSError), a.outgoing.deliver, a.keys, stale)
        rejects(subprocess.CalledProcessError, pending.result, ACK_TIMEOUT)
    unchanged()

    # A signs for D under the second route pin. Finally retry the original
    # route as well. The recipient and all settlement inputs stay fixed.
    for path in (backup, primary):
        transfer(path, recipient, bucket, replica, Peer.send)
        unchanged()


def certified(root, registry, committee_pin, store, parent, bucket, target, certificate):
    replica = CertifiedReplica(Path(store), parent, target, Path(registry), committee_pin,
                               Path(certificate))
    with listen() as middle, listen() as alternate, listen() as recipient:
        primary, backup = routes(root, middle, alternate, recipient)
        retry(primary, backup, recipient, Path(bucket), replica)
    print(f"Replayed one certified bucket via two approved routes at {target}")


def check(root, wallet):
    bits, sealed = root / "input", root / "wallet"
    bits.write_text("1\n")
    subprocess.run([wallet, "seal", bits, sealed], check=True)
    source, bucket = root / "source", root / "saved.bucket"
    parent = chain("init", source)
    target = chain("append", source, parent, 0, 1, sealed / "ciphertext.hcp")
    chain("read-bucket", source, target, bucket)
    source.rename(root / "offline")
    store = root / "replica"
    assert chain("init", store) == parent
    replica = Replica(store, parent, target)
    tip = store / "public-history"

    with listen() as middle, listen() as alternate, listen() as recipient:
        primary, backup = routes(root, middle, alternate, recipient)
        a, b, c, _ = primary
        # Substituting the configured port or peer certificate changes the
        # capability. The approved route and Ed25519 keys stay unchanged.
        wrong_port = replace(a.outgoing, port=c.incoming.port)
        wrong_peer = replace(a.outgoing, receiver=c.incoming.receiver)
        for link in (wrong_port, wrong_peer):
            rejects(subprocess.CalledProcessError, replace(a, outgoing=link).hop, bucket.read_bytes())

        with ThreadPoolExecutor(1) as workers:
            # A presents its TLS certificate on B's link to C.
            wrong_client = replace(c.incoming, sender=a.outgoing.sender)
            pending = workers.submit(c.serve_once, recipient, replica)
            rejects((EOFError, OSError), wrong_client.deliver, a.keys, b"test")
            rejects(ssl.SSLError, pending.result, ACK_TIMEOUT)

            # An authenticated peer sends an oversized declaration without
            # sending the body. Rejection must not wait for any body bytes.
            pending = workers.submit(c.serve_once, recipient, replica)
            with socket.create_connection((HOST, c.incoming.port), timeout=IO_TIMEOUT) as raw:
                with c.incoming.wrap(raw, b.keys, server=False) as stream:
                    stream.sendall((2**32 - 1).to_bytes(4, "big"))
                    rejects(ValueError, pending.result, 10)

            # A valid handoff to C still fails at a different local target pin.
            pending = workers.submit(c.serve_once, recipient, replace(replica, target=parent))
            packet = b.hop(a.hop(bucket.read_bytes()))
            rejects((EOFError, OSError), b.outgoing.deliver, b.keys, packet)
            rejects(subprocess.CalledProcessError, pending.result, ACK_TIMEOUT)
            assert tip.read_bytes().hex() == parent

        retry(primary, backup, recipient, bucket, replica)

    status = chain("status", store, target).splitlines()
    assert status == [f"history {target}", "height 1", "live resource IDs [1]", "spent resource IDs [0]"]
    copy = root / "replica.bucket"
    chain("read-bucket", store, target, copy)
    assert copy.read_bytes() == bucket.read_bytes()
    cipher = root / "delivered.hcp"
    chain("select-bucket", copy, target, 1, cipher)
    assert subprocess.check_output([wallet, "open", sealed / "key.bits", cipher]) == bits.read_bytes()
    print(f"Verified two approved paths, one spend after rerouting, and offline recovery at {target}")


if __name__ == "__main__":
    if "VERTRA_KEYS" in os.environ:
        os.environ.setdefault("HCP_RELAY_KEYS", os.environ["VERTRA_KEYS"])
    for header, body, error in ((0, b"", ValueError), (MAX_PACKET + 1, b"", ValueError),
                                (3, b"x", EOFError)):
        left, right = socket.socketpair()
        with left, right:
            left.sendall(header.to_bytes(4, "big") + body)
            left.shutdown(socket.SHUT_WR)
            rejects(error, read_frame, right)
    with TemporaryDirectory() as scratch:
        if len(sys.argv) == 9 and sys.argv[1] == "certified":
            certified(Path(scratch), *sys.argv[2:])
        elif len(sys.argv) == 2:
            check(Path(scratch), sys.argv[1])
        else:
            sys.exit("Usage: check.py WALLET | check.py certified REGISTRY COMMITTEE_PIN "
                     "STORE CURRENT_PIN BUCKET TARGET_PIN CERTIFICATE_FILE")
