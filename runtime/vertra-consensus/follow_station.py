"""Local driver for delayed launch and interruption of a staged voting peer."""

import socket
import sys

from dispatch import check
import station


def wait_for_launch(args):
    check(not args.allow_remote, "the staged exercise is loopback only")
    signal.sendall(b"R")
    check(signal.recv(1) == b"G", "lost local launch controller")
    signal.close()


if __name__ == "__main__":
    mode = sys.argv.pop(1)
    if mode == "locked":
        from peer import cli
        cli(test_dir=sys.argv.pop(1), staged_precommit=True)
    elif mode in ("voter", "handoff"):
        from peer import cli
        cli(reservation_fd=int(sys.argv.pop(1)), test_dir=sys.argv.pop(1), after_one=mode == "handoff")
    else:
        with socket.socket(fileno=int(mode)) as signal:
            station.main(before_vote=wait_for_launch)
