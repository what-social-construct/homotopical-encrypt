"""Deliver a recovered precommit between ordinary timeouts over loopback TCP."""

from contextlib import ExitStack
import os
from time import sleep
import unittest
from unittest.mock import patch

import peer
from precommit import ACTIVE, KEYS, Precommit
from precommit_report import shares
from stale import _workspace
from synthetic import admit_second_height, first_height, keys


TIMEOUT = 7


class StaggeredPrecommit(Precommit):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=KEYS))
        self.root = stack.enter_context(_workspace())
        self.output = self.root / "observations"
        first_height(self.root)
        admit_second_height(self.root)
        self.setup_links(ACTIVE)

    def launch(self, i):
        # Give the late reader time to receive the decision before proposing.
        self.start(i, [0] * 4, slot=1, timeout=TIMEOUT, gather_ms=0 if i else 6000,
                   trace_precommits=True, trace_retries=True)
        context = self.until(i, "context", timeout_ns=TIMEOUT * 10**9)
        self.assertNotIn("precommit_timeout_ns", context)
        self.until(i, "send", round=1 if i else 0)

    def split_receivers(self):
        for i in ACTIVE:
            self.launch(i)
        for i, j in ((1, 2), (1, 3), (2, 1), (3, 1)):
            self.deliver(i, j, f"prevote-{i}")
        self.until(1, "precommit", round=1)
        # Stagger the last prevotes, not the configured timers. The receiving
        # processes must confirm the actual ordering below, even on a slow host.
        self.hold(2, 3, "prevote-2")
        self.hold(3, 2, "prevote-3")
        sleep(3)
        self.deliver(2, 3, "prevote-2")
        self.deliver(3, 2, "prevote-3")
        self.wait(ACTIVE, "precommit", 1)
        old_pid, first, saved = self.stop_after_one_delivery()

        self.until(1, "timeout", round=1, next_round=2)
        entered = self.until(1, "enter", round=2, locked_round=1, locked_slot=1)
        self.launch(3)
        self.assertNotEqual(old_pid, self.current_pid(3))
        self.assertEqual(self.snapshot(), saved)
        proof = (self.output / "lock.qc").read_bytes()
        retries = [self.capture_frame(3, j, round=1, phases=["valid", "precommit"],
                                      valid_digest=peer.digest(proof).hex()) for j in (1, 2)]
        self.assertEqual(retries[0], retries[1])
        frame = peer.digest(retries[0]).hex()
        self.assertNotEqual(frame, first["frame"])
        for count in (1, 2):
            self.forward_frame(1, retries[0])
            stale = self.until(1, "stale_precommit", count=count, peer=3, round=2, reported_round=1,
                               frame=frame, ballot_digest=first["ballot_digest"], voters=[])
        for _ in range(2):
            self.forward_frame(2, retries[1])
        live = self.until(2, "precommit_support", peer=3, round=1, frame=frame, before=[2],
                          after=[2, 3], ballot_digest=first["ballot_digest"], retained=True)
        self.until(2, "timeout", round=1, next_round=2)
        self.until(2, "enter", round=2, locked_round=1, locked_slot=1)
        self.assertFalse(any(e["event"] in ("accept", "precommit_support")
                             and e.get("frame") == frame for e in self.events(1)))
        self.assertFalse(any(self.decision(i).exists() for i in peer.PEERS))
        # The alarm starts during cast(). Its start time gives a conservative
        # lower bound on the deadline. The timeout log follows a disk write.
        cast = self.until(2, "precommit", round=1)
        earliest = cast["monotonic_ns"] - cast["cost_ns"] + TIMEOUT * 10**9
        after = stale["monotonic_ns"] - entered["monotonic_ns"]
        before = earliest - live["monotonic_ns"]
        self.assertGreater(min(after, before), 0)
        print(f"Voter 1 discarded the repeat {after / 1e6:.1f} ms after round-2 entry. "
              f"Voter 2 added voter 3 at least {before / 1e6:.1f} ms before timeout.", flush=True)
        return proof

    def send_prevote(self, i, j):
        phases = (["propose"] if i == 2 else []) + ["valid", "prevote"]
        data = self.capture_frame(i, j, round=2, phases=phases, valid_round=1)
        self.forward_frame(j, data)
        self.until(j, "accept", peer=i, round=2, frame=peer.digest(data).hex())
        return data

    def finish_round_two(self, proof):
        self.until(2, "propose", round=2, slot=1, justification_digest=peer.digest(proof).hex())
        proposal = self.send_prevote(2, 3)
        self.forward_frame(3, proposal)
        self.until(3, "repeat", round=1, peer=2, reported_round=2, frame=peer.digest(proposal).hex())
        self.send_prevote(2, 1)
        reply = self.send_prevote(1, 3)
        jump = self.until(3, "catchup", round=1, next_round=2)
        self.assertCountEqual(jump["reports"], [[2, 2, peer.digest(proposal).hex()],
                                               [1, 2, peer.digest(reply).hex()]])
        for i, j in ((1, 2), (3, 1), (3, 2)):
            self.send_prevote(i, j)

        # Collect all six directed sends before a decision can replace a ballot.
        frames = {}
        for i in ACTIVE:
            phases = (["propose"] if i == 2 else []) + ["valid", "prevote", "precommit"]
            for j in ACTIVE:
                if i != j:
                    frames[i, j] = self.capture_frame(i, j, round=2, phases=phases, valid_round=2)
        for (i, j), data in frames.items():
            self.forward_frame(j, data)
            self.until(j, "accept", round=2, peer=i, frame=peer.digest(data).hex())
        for i in ACTIVE:
            self.until(i, "decide", round=2, slot=1, via="votes")

    def test_retry_between_deadlines_then_fresh_agreement(self):
        proof = self.split_receivers()
        self.finish_round_two(proof)
        decision = self.capture_frame(1, 0, round=2, phases=["decide"])
        signer = (self.home[0] / "node/series.state", self.guard(0) / "series.guard")
        saved = [p.read_bytes() for p in signer]
        self.launch(0)
        self.forward_frame(0, decision)
        self.until(0, "accept", peer=1, round=2, frame=peer.digest(decision).hex())
        self.until(0, "decide", round=2, slot=1, via="relay")
        for i in peer.PEERS:
            self.stop(i)
        self.assertEqual([p.read_bytes() for p in signer], saved)
        self.assertFalse(any(e["event"] in peer.PHASES for e in self.events(0)))
        self.assertEqual([e["event"] for e in self.events(2) if e["event"] == "stale_precommit"
                          or (e["event"] == "precommit_support" and e["round"] == 1)],
                         ["precommit_support"])

        for phase in peer.PHASES:
            name = f"{phase}.qc"
            reference = (self.decision(1) / name).read_bytes()
            self.assertEqual(peer.qc_round(reference), 2)
            for i, share in shares(reference).items():
                self.assertEqual(share[0], i)
                vote, = [e for e in self.events(i) if e["event"] == phase and e["round"] == 2]
                self.assertEqual(vote["ballot_digest"], peer.digest(share).hex())
            for i in peer.PEERS:
                node = self.home[i] / "node"
                dst = self.decision(i)
                self.assertEqual((dst / "slot").read_bytes(), b"1")
                self.assertEqual((dst / name).read_bytes(), reference)
                keys("series-check", node / "roster", self.pin, 2, 2, phase,
                     node / "candidate-1.target", dst / name)


if __name__ == "__main__":
    unittest.main()
