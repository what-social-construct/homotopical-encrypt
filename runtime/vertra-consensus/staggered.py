"""Deliver a recovered precommit between ordinary timeouts over loopback TCP."""

import json
import os
from pathlib import Path
from shutil import copytree
import socket
import subprocess
import sys
from time import monotonic, sleep

from dispatch import store
import peer
from precommit import ACTIVE, Precommit, capture
from precommit_report import shares
from resend_trace import parse_log
from stale import _files, _workspace
from synthetic import keys
from test_cluster import HERE


TIMEOUT = 7
# Give voter 0 time to receive the relay before proposing.
GATHER_MS = (6000, 0, 0, 0)


class StaggeredPrecommit(Precommit):
    reopening = False

    def trace(self, i):
        # Keep the five original logs intact for the public replay.
        return self.home[i] / "reopen.jsonl" if self.reopening else super().trace(i)

    def launch(self, i):
        self.start(i, [0] * 4, slot=1, timeout=TIMEOUT, gather_ms=GATHER_MS[i],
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
        store(self.frames / "retry", retries[0], immutable=True)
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
        store(self.frames / f"r2-prevote-{i}", data, immutable=True)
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
                    store(self.frames / f"r2-precommit-{i}", frames[i, j], immutable=True)
        for (i, j), data in frames.items():
            self.forward_frame(j, data)
            self.until(j, "accept", round=2, peer=i, frame=peer.digest(data).hex())
        for i in ACTIVE:
            self.until(i, "decide", round=2, slot=1, via="votes")

    def wait_for_listener(self, i):
        # Reopen is logged before bind. Wait for the event loop to handle EOF
        # without giving the isolated peer any protocol bytes.
        deadline = monotonic() + 5
        while monotonic() < deadline:
            self.check_running()
            try:
                with socket.create_connection(self.address[i], timeout=5) as probe:
                    probe.shutdown(socket.SHUT_WR)
                    self.assertEqual(probe.recv(1), b"")
                    return
            except ConnectionRefusedError:
                sleep(0.01)
        self.fail(f"reopened voter {i} never listened")

    def refuse_mixed_decision(self):
        """Give the locked voter two genuine certificates from different rounds."""
        node, decision = self.home[3] / "node", self.decision(3)
        mixed = self.root / "mixed-decision"
        mixed.mkdir()
        for name in ("slot", "precommit.qc"):
            (mixed / name).write_bytes((decision / name).read_bytes())
        (mixed / "prevote.qc").write_bytes((node / "lock-2-1-1.qc").read_bytes())
        for turn, phase in ((1, "prevote"), (2, "precommit")):
            keys("series-check", node / "roster", self.pin, 2, turn, phase,
                 node / "candidate-1.target", mixed / f"{phase}.qc")
        self.require_refusal(3, mixed, b"invalid peer message")
        print("Voter 3 refused the mixed-round decision before recording any startup event.", flush=True)

    def require_qc_refusal(self, node, phase, slot, proof, reason):
        # The peer reports one error for every nonzero verifier exit.
        # Check the precise reason with the same Rust helper and certificate.
        result = subprocess.run([os.environ["VERTRA_KEYS"], "series-check", node / "roster",
                                 self.pin, "2", "2", phase, node / f"candidate-{slot}.target", proof],
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stderr.strip(), b"hcp-relay-keys: " + reason)

    def refuse_wrong_phase(self):
        """Keep the height, round, slot and signers fixed. Only the phase is wrong."""
        node, decision = self.home[2] / "node", self.decision(2)
        staged = self.root / "wrong-phase"
        staged.mkdir()
        (staged / "slot").write_bytes((decision / "slot").read_bytes())
        prevotes = (decision / "prevote.qc").read_bytes()
        for phase in peer.PHASES:
            (staged / f"{phase}.qc").write_bytes(prevotes)

        proof = staged / "precommit.qc"
        keys("series-check", node / "roster", self.pin, 2, 2, "prevote", node / "candidate-1.target", proof)
        self.require_qc_refusal(node, "precommit", 1, proof, b"QC round or phase mismatch")
        self.require_refusal(2, staged, b"signature or quorum verification failed")
        print("Voter 2 refused round-2 prevotes in place of precommits before any startup event.", flush=True)

    def refuse_wrong_slot(self, i, preference):
        """Change only the saved slot. Both certificates still belong to candidate 1."""
        node, decision = self.home[i] / "node", self.decision(i)
        staged = copytree(decision, self.root / f"wrong-slot-{i}-pref-{preference}")
        self.assertEqual((staged / "slot").read_bytes(), b"1")
        (staged / "slot").write_bytes(b"2")
        for phase in peer.PHASES:
            proof = staged / f"{phase}.qc"
            self.assertEqual(proof.read_bytes(), (decision / proof.name).read_bytes())
            keys("series-check", node / "roster", self.pin, 2, 2, phase, node / "candidate-1.target", proof)
            self.require_qc_refusal(node, phase, 2, proof, b"invalid QC signature")
        self.require_refusal(i, staged, b"signature or quorum verification failed", preference=preference)
        print(f"Voter {i} with --slot {preference} refused the intact slot-1 certificates "
              "under slot 2 before any startup event.", flush=True)

    def check_preference(self, args, preference):
        # A refused start has no log, and a successful one reports the certified slot.
        self.assertEqual(args.count("--slot"), 1)
        self.assertEqual(args[args.index("--slot") + 1], str(preference))

    def check_signer_status(self, i):
        turn, slot = (2, 1) if i in ACTIVE else (None, None)
        self.assertEqual(self.status(i), dict(id=i, height=2, round=turn, candidate=slot,
                                              step="precommit" if i in ACTIVE else "idle",
                                              locked_round=turn, locked_candidate=slot))

    def require_refusal(self, i, staged, reason, *, preference=1):
        # Swap whole directories while stopped so the original files and
        # directory retain their identities and timestamps for the next start.
        self.assertFalse(self.running)
        home, guard = self.home[i], self.guard(i)
        node, decision = home / "node", self.decision(i)
        intact = self.root / "intact-decision"
        self.check_signer_status(i)
        log = home / f"refused-{staged.name}.jsonl"
        decision.rename(intact)
        try:
            staged.rename(decision)
            before = _files(self.root)
            child = subprocess.run([sys.executable, "-B", HERE / "peer.py", node, guard,
                                    home / "registry", self.pin, str(i), "2", home / "endpoints.json",
                                    "--events", log, "--slot", str(preference), "--timeout", str(TIMEOUT),
                                    "--measure", "--delay-ms", home / "delay.json",
                                    "--gather-ms", str(GATHER_MS[i])], capture_output=True, timeout=15)
            self.check_preference(child.args, preference)
            self.assertEqual(child.returncode, 1, child.stderr)
            self.assertIn(b"in check_qc", child.stderr)
            self.assertIn(b"InvalidMessage: " + reason, child.stderr)
            self.assertFalse(log.exists())
            self.check_signer_status(i)
            self.assertEqual(_files(self.root), before)
        finally:
            if decision.exists():
                decision.rename(staged)
            intact.rename(decision)

    def require_reopen(self, i, original, preference):
        self.assertFalse(self.running)
        self.start(i, [0] * 4, slot=preference, timeout=TIMEOUT, gather_ms=GATHER_MS[i])
        self.assertNotEqual(self.current_pid(i), original["pid"])
        self.check_preference(self.running[i].args, preference)
        context = self.until(i, "context", round=2, committee=self.pin, scope=original["scope"],
                             timeout_ns=TIMEOUT * 10**9)
        reopened = self.until(i, "reopen", round=2, slot=1)
        self.wait_for_listener(i)
        self.stop(i)
        # The polling helper skips an incomplete last line. After exit,
        # require an entire log containing only the two startup events.
        raw = peer.bounded(self.trace(i), peer.MAX_LOG)
        self.assertEqual(parse_log(raw, i, self.pin, 2, max_round=2), [context, reopened])
        self.check_signer_status(i)
        return context["pid"]

    def reopen_isolated(self):
        self.assertFalse(self.running)
        for gate in self.links.values():
            gate.close()
        for i in peer.PEERS:
            self.block(i, [j for j in peer.PEERS if j != i])
        original = [self.events(i)[0] for i in peer.PEERS]
        before = _files(self.root)
        self.reopening = True
        for i in peer.PEERS:
            if i in (0, 1):
                self.refuse_wrong_slot(i, preference=1)
            elif i == 2:
                self.refuse_wrong_phase()
            elif i == 3:
                self.refuse_mixed_decision()
            self.assertEqual(_files(self.root), before)
            first_pid = self.require_reopen(i, original[i], preference=1)
            self.assertEqual(_files(self.root), before)
            if i == 0:
                # Repeat the refusal and recovery with the preference matching the wrong marker.
                self.trace(i).rename(self.home[i] / "reopen-slot-1.jsonl")
                self.refuse_wrong_slot(i, preference=2)
                self.assertEqual(_files(self.root), before)
                second_pid = self.require_reopen(i, original[i], preference=2)
                self.assertNotEqual(second_pid, first_pid)
                self.assertEqual(_files(self.root), before)
                print("Idle voter 0 reopened certified slot 1 with both proposal preferences.", flush=True)
        print("All four isolated voters reopened round 2, slot 1 with unchanged guards and no new ballots.",
              flush=True)

    def exercise(self, root, output):
        roster, pin = self.enroll(root, output, ACTIVE)
        proof = self.split_receivers()
        self.finish_round_two(proof)
        decision = self.capture_frame(1, 0, round=2, phases=["decide"])
        store(self.frames / "decide", decision, immutable=True)
        signer = (self.home[0] / "node/series.state", self.guard(0) / "series.guard")
        saved = [p.read_bytes() for p in signer]
        self.launch(0)
        self.forward_frame(0, decision)
        self.until(0, "accept", peer=1, round=2, frame=peer.digest(decision).hex())
        self.until(0, "decide", round=2, slot=1, via="relay")
        self.save_decisions(roster)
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
                keys("series-check", node / "roster", self.pin, 2, 2, phase,
                     node / "candidate-1.target", dst / name)
        self.reopen_isolated()
        return pin


def run(output):
    from staggered_report import analyze
    pin = capture(output, StaggeredPrecommit)
    record = analyze(output, pin)
    store(output / "staggered.json", (json.dumps(record, indent=2) + "\n").encode(), immutable=True)
    return record


if __name__ == "__main__":
    with _workspace() as scratch:
        folder = Path(os.environ.get("VERTRA_OBSERVATIONS") or scratch / "observations")
        print(json.dumps(run(folder), indent=2))
