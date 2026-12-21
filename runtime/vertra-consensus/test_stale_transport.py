"""A restarted process receives mixed-height reports over the real peer socket.

Uses synthetic admitted targets with independent signing keys. The funded
station exercise separately checks admission, payment and ledger recovery.
"""

from contextlib import ExitStack
import os
import socket
import unittest
from unittest.mock import patch

import peer
import stale
from test_cluster import KEYS, PeerHarness
from test_stale import PIN, admit_second_height, first_height


class RestartedPeer(PeerHarness):
    height = 2

    def guard(self, i):
        return self.root / f"guard-{i}"

    def launch(self, expected):
        self.start(3, [0]*4, timeout=60)
        # The first broadcast follows binding the listener. The other three
        # ports stay reserved and inactive so only the injected frames arrive.
        self.wait([3], "send", sender=0)
        opened = [e["round"] for e in self.events(3)
                  if e["event"] == "enter" and e["pid"] == self.current_pid(3)]
        self.assertEqual(opened, [expected])

    def send_frame(self, frame):
        with socket.create_connection(self.destination, timeout=3) as client:
            client.sendall(len(frame).to_bytes(4, "big") + frame)
            client.shutdown(socket.SHUT_WR)
            # Peer.read_one enqueues a complete frame before closing. Waiting
            # for EOF here orders the inputs on successive TCP connections.
            self.assertEqual(client.recv(1), b"")

    def reservation(self):
        paths = (self.guard(3) / "series.guard", self.home[3] / "node/series.state")
        return [(p.stat().st_ino, p.read_bytes()) for p in paths]

    def test_one_current_report_needs_a_second_current_sender(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = root = stack.enter_context(stale._workspace())
        stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=KEYS))
        stack.enter_context(patch.object(peer.Peer, "log"))
        first_height(root)
        saved = stale.capture(root, PIN.hex())
        admit_second_height(root)
        self.bind_peers(root, PIN.hex(), homes=[root / f"v{i}" for i in peer.PEERS])
        self.destination = self.sockets[3].getsockname()
        high, middle, witness, _ = stale._peers(root, PIN.hex(), 2, root)
        high.advance(4)
        middle.advance(2)
        first, second = high.snapshot(), middle.snapshot()
        original = self.reservation()
        self.launch(0)
        self.stop(3)
        self.assertEqual(self.reservation(), original)
        self.launch(0)

        for frame in (first, *saved.reports, saved.vote_frame, first, witness.snapshot()):
            self.send_frame(frame)
        # The last heartbeat is a positive control and a FIFO barrier.
        self.wait([3], "accept", sender=2)
        events = self.events(3)
        self.assertEqual([(e["peer"], e["reported_round"]) for e in events
                          if e["event"] == "ahead"], [(0, 4)])
        self.assertEqual([(e["peer"], e["round"]) for e in events if e["event"] == "accept"],
                         [(2, 0)])
        self.assertFalse(any(e["event"] == "catchup" for e in events))
        self.assertEqual(self.reservation(), original)

        self.send_frame(second)
        self.wait([3], "enter", 2)
        self.stop(3)
        jump, = [e for e in self.events(3) if e["event"] == "catchup"]
        self.assertEqual((jump["round"], jump["next_round"]), (0, 2))
        self.assertEqual(jump["reports"], [[0, 4, peer.digest(first).hex()],
                                          [1, 2, peer.digest(second).hex()]])
        advanced = self.reservation()
        self.assertNotEqual(advanced, original)
        self.launch(2)
        self.stop(3)
        self.assertEqual(self.reservation(), advanced)
        self.assertFalse(any(e["event"] in ("propose", "prevote", "precommit", "decide")
                             for e in self.events(3)))


if __name__ == "__main__":
    unittest.main()
