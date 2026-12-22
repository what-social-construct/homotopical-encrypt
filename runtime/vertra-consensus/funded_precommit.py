"""Recover a stopped relay installation and a locked voter in one local payment chain."""

from functools import partial
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import follow
from locked_station import LockedStation
from preflight import configuration_digest
from rotation import rotate_interrupted
import routed


def exercise(root, *args):
    original = configuration_digest(root / "v0")
    print("Original validator configuration:", original, flush=True)

    follow.exercise(root, *args, successor=LockedStation,
                    rotate=partial(rotate_interrupted, before_configuration=original))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-funded-precommit-") as folder:
        routed.check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None,
                     exercise=exercise)
