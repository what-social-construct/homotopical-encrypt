"""Index or fetch the public files of a Vertra checkpoint for offline Lean replay."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from dispatch import check, digest, read, store, unique_fields
from station import sources
import objects


def names(height, *, after_height=None):
    check(type(height) is int and 1 <= height <= 4096, "invalid bundle height")
    if after_height is not None:
        check(type(after_height) is int and 0 < after_height < height, "invalid suffix prefix height")
        return ["checkpoint.bin", "history.index", "suffix.bucket",
                *(f"{i}.rounds" for i in range(after_height + 1, height + 1))]
    return ["checkpoint.bin", "history.bucket", *(f"{i}.rounds" for i in range(1, height + 1))]


def index(folder, height, *, after_height=None):
    fields = names(height, after_height=after_height)
    if after_height is None:
        return {k: sha256(read(folder / k, objects.MAX_OBJECT)).hexdigest() for k in fields}
    check({p.name for p in folder.iterdir()} == set(fields), "unexpected suffix files")
    # No local anchor, prefix evidence or operator-supplied paths enter a suffix inventory.
    refs = {k: sha256(objects._regular(folder / k, single_link=True)).hexdigest() for k in fields}
    return dict(height=height, after_height=after_height, objects=refs)


def inventory(path):
    return json.loads(read(path, 512 * 1024), object_pairs_hook=unique_fields)


def fetch(home, client_id, refs, height, checkpoint, dest, allow_remote=False, *, after_height=None):
    # Inventories are only lookup aids. Lean checks the trusted pins and proofs.
    fields = names(height, after_height=after_height)
    if after_height is not None:
        check(type(refs) is dict and set(refs) == {"height", "after_height", "objects"}
              and type(refs["height"]) is int and refs["height"] == height
              and type(refs["after_height"]) is int and refs["after_height"] == after_height,
              "unexpected suffix inventory or heights")
        refs = refs["objects"]
    check(type(refs) is dict and set(refs) == set(fields), "unexpected checkpoint inventory")
    check(refs["checkpoint.bin"] == checkpoint, "wrong checkpoint reference")
    addresses = {k: digest(refs[k]) for k in fields}
    remote = sources(home, allow_remote)
    cache = home / "recovery" / "objects"
    check(not dest.exists(), "expected a new destination")
    with TemporaryDirectory(dir=dest.parent) as directory:
        stage = Path(directory) / "bundle"
        stage.mkdir(mode=0o700)
        for k in fields:
            data = objects.obtain(remote, client_id, home / "tls", addresses[k], cache)
            store(stage / k, data)
        stage.rename(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="command", required=True)
    create = actions.add_parser("index")
    create.add_argument("folder", type=Path)
    create.add_argument("height", type=int)
    pull = actions.add_parser("fetch")
    pull.add_argument("home", type=Path)
    pull.add_argument("client_id", type=int, choices=range(256))
    pull.add_argument("inventory", type=Path)
    pull.add_argument("height", type=int)
    pull.add_argument("checkpoint")
    pull.add_argument("dest", type=Path)
    pull.add_argument("--allow-remote", action="store_true")
    for action in (create, pull):
        action.add_argument("--after-height", type=int,
                            help="only transfer the strict suffix after this positive prefix height")
    args = parser.parse_args()
    if args.command == "index":
        print(json.dumps(index(args.folder, args.height, after_height=args.after_height), sort_keys=True))
    else:
        fetch(args.home, args.client_id, inventory(args.inventory), args.height,
              args.checkpoint, args.dest, args.allow_remote, after_height=args.after_height)


if __name__ == "__main__":
    main()
