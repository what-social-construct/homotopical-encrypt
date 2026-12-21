"""Restart a funded validator after admission and before its first vote."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import follow
import routed
from restart_station import Restarted


def exercise(*args):
    follow.exercise(*args, successor=Restarted)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-rejoin-") as folder:
        routed.check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None,
                     exercise=exercise)
