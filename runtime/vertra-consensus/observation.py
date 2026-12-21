"""Sign and check a supplied spectral reading for one pair of candidate spends.

Authentication identifies the source of the reading. Lean still evaluates
the evidence, and a signature says nothing about how the source measured it.
"""

import argparse
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import stat
import struct
import subprocess

from dispatch import Context, EPOCH, check, crypt, digest, store

PUBLIC_KEY = "observation.pub"
SEED = "observation.seed"
DOMAIN = b"VERTRA_OBSERVATION_V1"
PROFILE = b"vertra/spectral/v1"  # Axioms.SpectralV1.profile
HEADER = struct.Struct(">QQ32s32s")  # epoch, height, committee, parent
TICKS = struct.Struct(">I")
# The same order and bounds at signing and verification. ValidatorChain's
# private input parser accepts at most eight canonical decimal digits.
OBJECTS = (("cell", 128), ("1.proof", 264), ("2.proof", 264))
SIZE = len(DOMAIN) + len(PROFILE) + HEADER.size + 32 * len(OBJECTS) + TICKS.size + 64


def _read(path, limit):
    def opener(name, flags):
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK)

    with open(path, "rb", opener=opener) as source:
        info = os.fstat(source.fileno())
        check(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, "expected a regular observation input")
        data = source.read(limit + 1)
    check(0 < len(data) <= limit, f"invalid size for {path.name}")
    return data


def init(home, public):
    """Generate a fresh signing key and publish only a separate copy of its public bytes."""
    private, exchange = home.resolve(), public.resolve()
    check(not home.is_symlink() and not public.is_symlink() and private != exchange
          and private not in exchange.parents and exchange not in private.parents,
          "expected separate observation home and public directory")
    check(not os.path.lexists(home), "expected a new observation home")
    check(not os.path.lexists(public / PUBLIC_KEY), "observation identity already published")
    public.mkdir(mode=0o700, parents=True, exist_ok=True)
    home.mkdir(mode=0o700, parents=True)
    subprocess.run([os.environ.get("VERTRA_KEYS", "hcp-relay-keys"), "keygen",
                    home / SEED, home / PUBLIC_KEY], check=True, timeout=10)
    key = _read(home / PUBLIC_KEY, 32)
    check(len(key) == 32, "invalid generated observation key")
    store(public / PUBLIC_KEY, key, immutable=True)


def _prefix(context, inputs):
    parent = bytes(32) if context.height == 1 else digest(context.parent)
    header = HEADER.pack(EPOCH, context.height, digest(context.committee), parent)
    refs = b"".join(sha256(_read(inputs / name, limit)).digest() for name, limit in OBJECTS)
    return DOMAIN + PROFILE + header + refs


def _authenticate(key_path, context, inputs, packet):
    check(len(packet) == SIZE, "expected a signed spectral observation")
    body, signature = packet[:-64], packet[-64:]
    check(body[:-TICKS.size] == _prefix(context, inputs), "observation context or inputs differ")
    ticks, = TICKS.unpack(body[-TICKS.size:])
    check(ticks < 10**8, "observation ticks exceed the decimal input bound")
    check(len(_read(key_path, 32)) == 32, "invalid observation public key")
    crypt("verify", key_path, body, signature)
    return str(ticks).encode("ascii")


def verify(key_path, context, inputs):
    """Return canonical ticks for screening. Lean receives the original signed record."""
    return _authenticate(key_path, context, inputs, _read(inputs / "ticks", SIZE))


def submission_refs(key_path, context, inputs):
    """Screen before consuming the one durable submission for this height.

    The Lean validator independently authenticates and classifies both
    candidates. This early check lets an issuer retry a boundary reading
    without replacing any queued object or resetting a signer's lock.
    """
    def references():
        return {name: sha256(_read(inputs / name, limit)).digest()
                for name, limit in (*OBJECTS, ("ticks", SIZE))}
    refs = references()
    ticks = int(verify(key_path, context, inputs))
    check(refs == references(), "observation inputs changed during publication")
    check(ticks not in (99, 401), "hold observation=Undetermined")
    check(100 <= ticks <= 400, "reject observation=Invalid")
    return refs


def sign(home, context, inputs):
    """Atomically replace canonical ASCII ticks, or check an exact signed retry."""
    private, seed = home.lstat(), (home / SEED).lstat()
    check(stat.S_ISDIR(private.st_mode) and stat.S_ISREG(seed.st_mode) and seed.st_nlink == 1
          and private.st_uid == seed.st_uid == os.geteuid() and seed.st_size == 32
          and (private.st_mode | seed.st_mode) & 0o077 == 0, "invalid private observation key")
    # Serialize even across replacement of ticks. Keep lock files out of the four-object bundle.
    fd = os.open(inputs, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        path = inputs / "ticks"
        raw = _read(path, SIZE)
        if len(raw) == SIZE:
            _authenticate(home / PUBLIC_KEY, context, inputs, raw)
            return
        check(len(raw) <= 8 and raw.isdigit() and (raw == b"0" or raw[0] != ord("0")),
              "expected canonical decimal ticks")
        body = _prefix(context, inputs) + TICKS.pack(int(raw))
        packet = body + crypt("sign", home / SEED, body)
        # A mismatched key pair or changed files must leave the original ticks intact.
        check(_authenticate(home / PUBLIC_KEY, context, inputs, packet) == raw
              and _read(path, SIZE) == raw, "observation changed while signing")
        store(path, packet)
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="command", required=True)
    create = actions.add_parser("init")
    create.add_argument("home", type=Path)
    create.add_argument("public", type=Path)
    issue = actions.add_parser("sign")
    issue.add_argument("home", type=Path)
    issue.add_argument("committee")
    issue.add_argument("height", type=int)
    issue.add_argument("parent")
    issue.add_argument("inputs", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "init":
            init(args.home, args.public)
        else:
            sign(args.home, Context(args.committee, args.height, args.parent), args.inputs)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
