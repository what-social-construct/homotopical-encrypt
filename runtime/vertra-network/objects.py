"""Vertra's bounded fetch interface for digest-named public objects.

Reuse the relay's TLS leaf pins and length framing. The request
contains one 32-byte address. No network value is interpreted as a path.
Only a provider's explicitly published directory is served.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
import socket
import stat
from tempfile import NamedTemporaryFile

from network import (HOST, IO_TIMEOUT, MAX_PACKET, FrameReader, Link, listen, parse_endpoint,
                     read_exact, read_frame, validate_endpoint, write_frame)

GET = b"VERTRA_GET_V1"
MAX_OBJECT = MAX_PACKET - 1


def checked(data, address):
    if len(data) > MAX_OBJECT or sha256(data).digest() != address:
        raise ValueError("object bytes differ from the requested address")
    return data


def _regular(path, *, single_link=False):
    # A digest-named symlink or FIFO must neither expose another directory
    # nor stall the only worker. Check the open descriptor to avoid races.
    def opener(name, flags):
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK)

    with open(path, "rb", opener=opener) as source:
        meta = os.fstat(source.fileno())
        if not stat.S_ISREG(meta.st_mode) or (single_link and meta.st_nlink != 1):
            raise ValueError("expected a regular public object")
        data = source.read(MAX_OBJECT + 1)
        if len(data) > MAX_OBJECT:
            raise ValueError("oversized public object")
        return data


def read(directory, address):
    if len(address) != 32:
        raise ValueError("expected a SHA-256 address")
    return checked(_regular(directory / address.hex()), address)


def put(directory, data, address):
    """Install or repair a public object only after checking the complete response."""
    checked(data, address)
    directory.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=directory, delete=False) as stage:
        try:
            stage.write(data)
            stage.flush()
            os.fsync(stage.fileno())
            os.replace(stage.name, directory / address.hex())
            fd = os.open(directory, os.O_RDONLY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)
        finally:
            Path(stage.name).unlink(missing_ok=True)


def publish(directory, paths):
    """Import only the local files the operator explicitly selected, one at a time."""
    for path in paths:
        if not str(path).isprintable():
            raise ValueError("expected a printable input filename")
        data = _regular(path, single_link=True)
        address = sha256(data).digest()
        put(directory, data, address)
        print(f"{address.hex()}  {path}", flush=True)


@dataclass(frozen=True)
class Source:
    port: int
    certificate: str
    host: str = HOST

    def __post_init__(self):
        validate_endpoint(self.host, self.port)

    def get(self, identity, client, address):
        if len(address) != 32:
            raise ValueError("expected a SHA-256 address")
        link = Link(self.port, (client / "tls.pem").read_text(), self.certificate)
        with socket.create_connection((self.host, self.port), timeout=IO_TIMEOUT) as raw:
            # This hint selects a pinned TLS identity. Only the handshake
            # authenticates it. A different client's certificate will fail.
            raw.sendall(bytes([identity]))
            with link.wrap(raw, client, server=False) as stream:
                write_frame(stream, GET + address)
                reply = read_frame(FrameReader(stream))
        if reply == b"\x00":
            raise FileNotFoundError(address.hex())
        if reply[:1] != b"\x01":
            raise ValueError("invalid object reply")
        return checked(reply[1:], address)


def fetch(sources, identity, client, address):
    """Try each provisioned endpoint at most once. Never adopt a peer's digest."""
    if len(address) != 32:
        raise ValueError("expected a SHA-256 address")
    for source in sources:
        try:
            return source.get(identity, client, address)
        except (OSError, EOFError, ValueError):
            continue
    raise FileNotFoundError(f"No verified copy of {address.hex()}")


def obtain(sources, identity, client, address, cache):
    """Resume a request using verified complete objects from a private staging directory."""
    if len(address) != 32:
        raise ValueError("expected a SHA-256 address")
    try:
        return read(cache, address)
    except (OSError, ValueError):
        # A name alone never establishes a hit. Do not expose partial bytes,
        # even if a previous invocation stopped during local publication.
        data = fetch(sources, identity, client, address)
        put(cache, data, address)
        return data


def serve(keys, directory, clients, listener, *, allow_remote=False):
    if listener.family != socket.AF_INET or not 1 <= len(clients) <= 256:
        raise ValueError("expected an IPv4 listener and a bounded client list")
    _, port = validate_endpoint(*listener.getsockname(), allow_remote=allow_remote)
    certificate = (keys / "tls.pem").read_text()
    links = [Link(port, cert, certificate) for cert in clients]
    listener.settimeout(None)
    while True:
        raw, _ = listener.accept()
        with raw:
            try:
                raw.settimeout(IO_TIMEOUT)
                identity = read_exact(raw, 1)[0]
                if identity >= len(links):
                    continue
                with links[identity].wrap(raw, keys, server=True) as stream:
                    reader = FrameReader(stream)
                    # A GET has one fixed wire length. Reject the declaration
                    # immediately, before reading or allocating a wrong-size body.
                    size = int.from_bytes(read_exact(reader, 4), "big")
                    if size != len(GET) + 32:
                        continue
                    request = read_exact(reader, size)
                    if not request.startswith(GET):
                        continue
                    try:
                        response = b"\x01" + read(directory, request[len(GET):])
                    except (OSError, ValueError):
                        response = b"\x00"
                    stream.settimeout(IO_TIMEOUT)
                    write_frame(stream, response)
            except (EOFError, OSError, ValueError):
                # A failed or unauthorized request does not stop later clients.
                continue


def main(argv=None):
    parser = argparse.ArgumentParser(
        usage=("%(prog)s publish DIRECTORY FILE...\n"
               "       %(prog)s [--allow-remote] (FD | --bind IP:PORT) KEYS DIRECTORY CLIENT_PEM..."),
        description="Import public files locally or serve digest-addressed objects over mutual TLS.",
        allow_abbrev=False,
    )
    parser.add_argument("--bind", metavar="IP:PORT", help="listen on this literal IPv4 endpoint")
    parser.add_argument("--allow-remote", action="store_true",
                        help="allow a specific non-loopback address, including on an inherited FD")
    parser.add_argument("paths", nargs="+", metavar="ARG")
    args = parser.parse_args(argv)
    paths = args.paths
    try:
        if paths[0] == "publish" and args.bind is None:
            if len(paths) < 3 or args.allow_remote:
                parser.error("local publication requires DIRECTORY and at least one FILE")
            return publish(Path(paths[1]), paths[2:])
        client_count = len(paths) - (3 if args.bind is None else 2)
        if not 1 <= client_count <= 256:
            parser.error("expected keys, public directory and 1–256 client certificate paths")
        if args.bind is None:
            fd = int(paths.pop(0))
            if fd < 0:
                raise ValueError("expected an inherited socket descriptor")
            listener = socket.socket(fileno=fd)
        else:
            host, port = parse_endpoint(args.bind, allow_remote=args.allow_remote)
            listener = listen(port, host=host, allow_remote=args.allow_remote)
        with listener:
            keys, directory, *certificates = map(Path, paths)
            serve(keys, directory, [p.read_text() for p in certificates], listener,
                  allow_remote=args.allow_remote)
    except (ValueError, OSError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
