"""Local driver only. Delay peer startup until the operator releases this pipe."""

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
    with socket.socket(fileno=int(sys.argv.pop(1))) as signal:
        station.main(before_vote=wait_for_launch)
