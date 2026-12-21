"""Publish and fetch a bounded, resumable Vertra suffix on pinned object mirrors.

index EXPORT HEIGHT AFTER_HEIGHT CHUNK_SIZE MIRROR > INVENTORY
fetch HOME CLIENT_ID INVENTORY HEIGHT AFTER_HEIGHT CHECKPOINT DEST [--allow-remote] [--budget BYTES]

The inventory is a lookup aid. Only Lean verifies the extension against the
reader's independently retained committee, prefix checkpoint and token.
"""

import argparse
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import sys
from tempfile import TemporaryDirectory

import bundle
import budget as delivery
from dispatch import check, digest, store, unique_fields
import objects
from station import sources


FORMAT = "VERTRA_PIECES_V1"
MIN_CHUNK = 256
MAX_CHUNK = 65536
MAX_PIECES = 8192
MAX_METADATA = 512 * 1024


def limit(name):
    # Match the Lean readers and the existing whole-object export limits.
    if name == "checkpoint.bin":
        return 8192
    if name.endswith(".rounds"):
        return 844
    return objects.MAX_OBJECT


def encode(refs):
    """One canonical inventory encoding, including the CLI's final newline."""
    raw = (json.dumps(refs, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()
    check(len(raw) <= MAX_METADATA, "oversized piece inventory")
    return raw


def _count(name, size, chunk):
    check(type(size) is int and 0 < size <= limit(name), f"invalid size for {name}")
    return (size + chunk - 1) // chunk


def _fields(height, after_height, chunk):
    check(type(after_height) is int, "expected a suffix prefix height")
    check(type(chunk) is int and MIN_CHUNK <= chunk <= MAX_CHUNK, "invalid chunk size")
    return bundle.names(height, after_height=after_height)


def _plan(refs, height, after_height):
    """Validate every length and address before touching the cache or network."""
    check(type(refs) is dict and len(refs) == 5
          and set(refs) == {"format", "height", "after_height", "chunk_size", "objects"}
          and refs["format"] == FORMAT, "invalid piece inventory")
    chunk = refs["chunk_size"]
    fields = _fields(height, after_height, chunk)
    check(type(refs["height"]) is int and refs["height"] == height
          and type(refs["after_height"]) is int and refs["after_height"] == after_height,
          "piece inventory heights differ")
    records = refs["objects"]
    check(type(records) is dict and len(records) == len(fields) and set(records) == set(fields),
          "unexpected suffix objects")
    addresses, lengths, plan = {}, {}, {}
    count = 0
    for name in fields:
        record = records[name]
        check(type(record) is dict and len(record) == 3 and set(record) == {"size", "sha256", "pieces"},
              "invalid piece descriptor")
        size = record["size"]
        n = _count(name, size, chunk)
        count += n
        check(count <= MAX_PIECES, "too many pieces")
        parts = record["pieces"]
        check(type(parts) is list and len(parts) == n, "wrong number of pieces")
        whole = digest(record["sha256"])
        addresses[name] = whole.hex()
        check(lengths.setdefault(whole, size) == size, "conflicting object lengths")
        plan[name] = []
        for i, value in enumerate(parts):
            address = digest(value)
            length = min(chunk, size - i * chunk)
            check(lengths.setdefault(address, length) == length, "conflicting piece lengths")
            check(n != 1 or address == whole, "single piece differs from file digest")
            plan[name].append(address)
    ordinary = dict(height=height, after_height=after_height, objects=addresses)
    return plan, lengths, ordinary, encode(refs)


def inventory(path):
    """Reject duplicate names, noncanonical input and oversized metadata."""
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as handle:
        check(stat.S_ISREG(os.fstat(fd).st_mode), "expected a regular inventory file")
        raw = handle.read(MAX_METADATA + 1)
    check(len(raw) <= MAX_METADATA, "oversized piece inventory")
    try:
        refs = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_fields)
    except RecursionError as error:
        raise ValueError("nested piece inventory") from error
    check(type(refs) is dict, "invalid piece inventory")
    _plan(refs, refs.get("height"), refs.get("after_height"))
    check(raw == encode(refs), "noncanonical piece inventory")
    return refs


def pack(exported, height, after_height, chunk_size, mirror):
    """Import exactly the named public suffix files, split independently per file."""
    fields = _fields(height, after_height, chunk_size)
    source, output = exported.resolve(), mirror.resolve()
    check(source != output and source not in output.parents and output not in source.parents,
          "expected a separate mirror directory")
    allowed = set(fields)
    with os.scandir(exported) as entries:
        for entry in entries:
            check(entry.name in allowed, "unexpected suffix files")
            allowed.remove(entry.name)
    check(not allowed, "missing suffix files")
    records, payloads = {}, {}
    count = 0
    for name in fields:
        data = objects._regular(exported / name, single_link=True)
        count += _count(name, len(data), chunk_size)
        check(count <= MAX_PIECES, "too many pieces")
        parts = []
        for offset in range(0, len(data), chunk_size):
            piece = data[offset:offset + chunk_size]
            address = sha256(piece).digest()
            payloads[address] = piece
            parts.append(address.hex())
        records[name] = dict(size=len(data), sha256=sha256(data).hexdigest(), pieces=parts)
    refs = dict(format=FORMAT, height=height, after_height=after_height,
                chunk_size=chunk_size, objects=records)
    _, _, ordinary, _ = _plan(refs, height, after_height)
    check(bundle.index(exported, height, after_height=after_height) == ordinary,
          "suffix changed during publication")
    for address, data in payloads.items():
        objects.put(mirror, data, address)
    return refs


class _Meter:
    """Count only complete verified GET payloads, excluding TLS and rejected responses."""

    def __init__(self, source, lengths):
        self.source = source
        self.lengths = lengths
        self.pieces = self.size = 0

    def get(self, client_id, keys, address):
        data = objects.checked(self.source.get(client_id, keys, address), address)
        check(len(data) == self.lengths[address], "wrong piece size")
        self.pieces += 1
        self.size += len(data)
        return data


def _install(dest, files, ordinary):
    """Serialize cooperating installers and expose the complete directory once."""
    with TemporaryDirectory(dir=dest.parent) as directory:
        stage = Path(directory) / "bundle"
        stage.mkdir(mode=0o700)
        for name, data in files.items():
            store(stage / name, data)
        check(bundle.index(stage, ordinary["height"], after_height=ordinary["after_height"]) == ordinary,
              "reassembled suffix differs from inventory")
        fd = os.open(dest.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            check(not os.path.lexists(dest), "expected a new destination")
            stage.rename(dest)
            os.fsync(fd)
        finally:
            os.close(fd)


def budget_status(home, height, after_height, checkpoint):
    return delivery.status(home, height, after_height, checkpoint, MAX_METADATA)


def fetch(home, client_id, refs, height, after_height, checkpoint, dest, allow_remote=False, *, budget=None):
    """Recheck cached pieces even across fresh processes and verify every whole file."""
    plan, lengths, ordinary, metadata = _plan(refs, height, after_height)
    check(type(client_id) is int and 0 <= client_id <= 255, "invalid mirror client")
    check(ordinary["objects"]["checkpoint.bin"] == checkpoint, "wrong checkpoint reference")
    check(not os.path.lexists(dest) and dest.parent.is_dir(), "expected a new destination")
    cache = home / "recovery" / "objects"
    for directory in (cache.parent, cache):
        check(not os.path.lexists(directory) or stat.S_ISDIR(directory.lstat().st_mode),
              "expected a local cache directory")
    target = dest.resolve()
    for local in (cache.resolve(), (cache.parent / "piece-budgets").resolve()):
        check(target != local and target not in local.parents and local not in target.parents,
              "expected a destination separate from the cache and budget")
    with delivery.transfer(home, height, after_height, checkpoint, metadata, budget, MAX_METADATA) as account:
        check(not os.path.lexists(dest), "expected a new destination")
        remote = [_Meter(source, lengths) for source in sources(home, allow_remote)]
        stats = _download(home, client_id, remote, cache, dest, plan, lengths, ordinary, account)
        stats["metadata_bytes"] = len(metadata)
        if account is not None:
            stats["budget"] = account.status()
        return stats


def _download(home, client_id, remote, cache, dest, plan, lengths, ordinary, account):
    files = {}
    for name, addresses in plan.items():
        data = bytearray()
        for address in addresses:
            providers = remote if account is None else account.providers(remote, lengths[address])
            part = objects.obtain(providers, client_id, home / "tls", address, cache)
            check(len(part) == lengths[address], "wrong cached piece length")
            data.extend(part)
        check(sha256(data).hexdigest() == ordinary["objects"][name], "wrong whole-file digest")
        files[name] = bytes(data)
    _install(dest, files, ordinary)
    total = sum(map(len, files.values()))
    count = sum(map(len, plan.values()))
    network = sum(s.size for s in remote)
    misses = sum(s.pieces for s in remote)
    return dict(index=ordinary, payload_bytes=total, pieces=count, network_bytes=network,
                cached_bytes=total - network, network_pieces=misses, cached_pieces=count - misses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("index")
    create.add_argument("export", type=Path)
    pull = commands.add_parser("fetch", allow_abbrev=False)
    pull.add_argument("home", type=Path)
    pull.add_argument("client_id", type=int)
    pull.add_argument("inventory", type=Path)
    for action in (create, pull):
        action.add_argument("height", type=int)
        action.add_argument("after_height", type=int)
    create.add_argument("chunk_size", type=int)
    create.add_argument("mirror", type=Path)
    pull.add_argument("checkpoint")
    pull.add_argument("dest", type=Path)
    pull.add_argument("--allow-remote", action="store_true")
    pull.add_argument("--budget", type=int, metavar="BYTES",
                      help="persist a ceiling for this inventory plus reserved GET payloads")
    args = parser.parse_args()
    try:
        if args.command == "index":
            refs = pack(args.export, args.height, args.after_height, args.chunk_size, args.mirror)
            sys.stdout.buffer.write(encode(refs))
        else:
            result = fetch(args.home, args.client_id, inventory(args.inventory), args.height,
                           args.after_height, args.checkpoint, args.dest, args.allow_remote,
                           budget=args.budget)
            print(json.dumps(result, sort_keys=True))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
