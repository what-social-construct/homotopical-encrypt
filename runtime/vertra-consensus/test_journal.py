"""Compare a captured RoundReplay history with real peer and signer restarts.

The fixture admits two synthetic targets at height one and records each
reservation separately from the compact signer snapshot. No sockets are used.
Run under lake env with --lean-replay to check the captured run in Journal.lean.
"""

from collections import defaultdict
import multiprocessing
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import peer
from test_peer import target


PHASES = ("prevote", "precommit")
PIN = bytes([17]) * 32


def interrupt(args, work, after):
    """Stop the process after retaining a proof, on either side of reservation."""
    with patch.object(peer.Peer, "log"):
        p = peer.Peer(args, work)
        command = p.command

        def stop(*argv, **kw):
            if argv[0] != "series-vote":
                return command(*argv, **kw)
            if after:
                command(*argv, **kw)
            os._exit(82 if after else 81)

        p.command = stop
        p.step()


class JournalTest(unittest.IsolatedAsyncioTestCase):
    lean_replay = False

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        default = Path(__file__).resolve().parents[1] / "hcp-relay-keys/target/debug/hcp-relay-keys"
        self.keys = os.environ.get("VERTRA_KEYS", str(default))
        for context in (patch.dict(os.environ, VERTRA_KEYS=self.keys), patch.object(peer.Peer, "log")):
            context.start()
            self.addCleanup(context.stop)
        self.rows = defaultdict(dict)
        self.closed, self.shares, self.checked = {}, {}, {}
        self.checkpoints, self.observed = set(), {}
        ports = root / "ports"
        ports.write_text("[5000,5001,5002,5003]")
        args = []
        for i in range(4):
            node, guard = root / f"node{i}", root / f"guard{i}"
            node.mkdir()
            guard.mkdir()
            self.tool("keygen", node / "seed", root / f"{i}.pub")
            args.append(SimpleNamespace(id=i, node=node, guard=guard, registry=root,
                                        pin=PIN.hex(), height=1, slot=1, endpoints=ports, timeout=60))
        roster = b"".join((root / f"{i}.pub").read_bytes() for i in range(4))
        self.peers = []
        for a in args:
            (a.node / "roster").write_bytes(roster)
            for slot in (1, 2):
                (a.node / f"candidate-{slot}.target").write_bytes(target(PIN, slot))
            self.tool("series-init", a.node, a.id, a.pin, a.node / "roster", a.guard)
            self.peers.append(self.open(a))

    def tool(self, *args):
        subprocess.run([self.keys, *map(str, args)], check=True, timeout=10)

    def open(self, args):
        return peer.Peer(args, Path(mkdtemp(dir=self.root)))

    def audit(self, p, pending=None):
        """Replay optional prevotes/precommits. Closed and absent rounds retain locks."""
        locked, value = None, None
        files = dict(pending or {})
        r, step, slot = None, "idle", None
        for r, row in sorted(self.rows[p.id].items()):
            if 0 in row:
                step, (slot, proof) = "prevote", row[0]
                if locked is not None and value != slot:
                    earlier, phase, backed = self.checked[proof]
                    self.assertEqual((phase, backed), (0, slot))
                    self.assertTrue(locked < earlier < r)
                    files[f"switch-1-{r}-{slot}.qc"] = proof
            if 1 in row:
                step, (slot, proof) = "precommit", row[1]
                self.assertEqual(self.checked[proof], (r, 0, slot))
                files[f"lock-1-{r}-{slot}.qc"] = proof
                locked, value = r, slot
        if p.id in self.closed and (r is None or self.closed[p.id] >= r):
            r, step, slot = self.closed[p.id], "closed", None
        expected = dict(id=p.id, height=1, round=r, step=step, candidate=slot,
                        locked_round=locked, locked_candidate=value)
        actual = p.require_status()
        self.assertEqual(actual, expected)
        # saved(j, cutoff) is the lock strictly before that round.
        cutoff = (actual["round"] or 0) + (actual["step"] in ("precommit", "closed"))
        tag = 0 if actual["locked_round"] is None else actual["locked_round"] + 1
        self.checkpoints.add(bytes([p.id, cutoff, tag, actual["locked_candidate"] or 0]))
        self.assertEqual((p.guard / "series.guard").read_bytes(),
                         (p.node / "series.state").read_bytes()[-64:])
        actual = {f.name: f.read_bytes() for name in ("lock", "switch")
                  for f in p.node.glob(f"{name}-*.qc")}
        self.assertEqual(actual, files)

    def observe(self, p, phase):
        """Check the exact outer ballot and its origin in this signer's row."""
        slot, share = p.votes[phase][p.id]
        self.assertEqual(self.rows[p.id][p.round][phase][0], slot)
        self.assertEqual(share[:1], bytes([p.id]))
        msg, sig = self.root / "msg", self.root / "sig"
        msg.write_bytes(b"VERTRA_ROUND_V1" + p.round.to_bytes(8, "big")
                        + bytes([phase]) + target(PIN, slot))
        sig.write_bytes(share[1:])
        self.tool("verify", self.root / f"{p.id}.pub", msg, sig)
        key = (p.id, p.round, phase)
        self.assertEqual(self.shares.setdefault(key, share), share)
        self.observed[key] = bytes([p.round, phase, slot]) + share

    def replay(self, p):
        slots = bytes(self.rows[i].get(r, {}).get(phase, (0,))[0]
                      for i in range(4) for r in range(6) for phase in (0, 1))
        (self.root / "rows.bin").write_bytes(slots)
        (self.root / "locks.bin").write_bytes(b"".join(sorted(self.checkpoints)))
        (self.root / "observed.bin").write_bytes(b"".join(self.observed.values()))
        driver = Path(__file__).resolve().with_name("Journal.lean")

        # Keep the exact same reservation rows and both backing certificates.
        # In the second damaged copy use a valid QC from the wrong round.
        for fault in ("missing", "replaced"):
            broken = self.root / fault
            broken.mkdir()
            for proof in p.node.glob("lock-1-*.qc"):
                os.link(proof, broken / proof.name)
        os.link(p.node / "lock-1-5-2.qc", self.root / "replaced/switch-1-5-2.qc")
        result = subprocess.run(["lean", "--run", driver, self.root], timeout=240,
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("RoundReplay checked 4 journals and 14 ballots", result.stdout)
        self.assertIn("Rejected missing and replaced switch evidence", result.stdout)
        print(result.stdout.strip())

    def cast(self, p, phase, slot, proof=b""):
        p.cast(phase, slot, proof)
        self.rows[p.id].setdefault(p.round, {})[phase] = slot, proof
        self.observe(p, phase)
        self.audit(p)

    def advance(self, p, r):
        p.advance(r)
        self.closed[p.id] = r - 1
        self.audit(p)

    def certificate(self, r, phase, slot, ids):
        qc = b"VERTRA_QC_V1" + r.to_bytes(8, "big") + bytes([phase])
        for i in ids:
            self.assertEqual(self.rows[i][r][phase][0], slot)
            qc += self.shares[i, r, phase]
        path = self.root / "checked.qc"
        path.write_bytes(qc)
        node = self.peers[0].node
        self.tool("series-check", node / "roster", PIN.hex(), 1, r, PHASES[phase],
                  node / f"candidate-{slot}.target", path)
        self.checked[qc] = r, phase, slot
        return qc

    def backing(self, r, slot):
        for p in self.peers[1:]:
            if p.round != r:
                self.advance(p, r)
            self.cast(p, 0, slot)
        return self.certificate(r, 0, slot, (1, 2, 3))

    def stop(self, p, after):
        work = Path(mkdtemp(dir=self.root))
        proc = multiprocessing.get_context("spawn").Process(target=interrupt, args=(p.args, work, after))
        proc.start()
        proc.join(20)
        if proc.is_alive():
            proc.kill()
            proc.join()
            self.fail("peer never reached the signer boundary")
        self.assertEqual(proc.exitcode, 82 if after else 81)
        self.assertEqual((work / "share").exists(), after)
        if after:
            return (work / "share").read_bytes()

    def test_reserved_history_across_crashes_and_changed_lock(self):
        p = self.peers[0]
        self.audit(p)
        old = self.backing(0, 1)
        stale = self.peers[1].snapshot()
        p.remember(1, old)
        # No local prevote. The child never broadcasts its reserved precommit.
        undelivered = self.stop(p, after=True)
        self.rows[0][0] = {1: (1, old)}
        self.audit(p)
        p = self.open(p.args)
        self.observe(p, 1)
        self.assertEqual(p.votes[1][0][1], undelivered)
        self.advance(p, 5)
        p = self.open(p.args)
        self.assertEqual((p.round, p.locked), (5, (0, 1)))
        self.audit(p)
        p.receive(stale, set())
        self.assertEqual(p.votes, [{}, {}])
        with self.assertRaisesRegex(RuntimeError, "intervening prevote QC"):
            p.cast(0, 2, b"")
        self.audit(p)

        switch = self.backing(2, 2)
        p.remember(2, switch)
        self.cast(p, 0, 2, switch)
        p = self.open(p.args)
        self.observe(p, 0)
        self.assertEqual(p.locked, (0, 1))
        with self.assertRaisesRegex(RuntimeError, "conflicting vote"):
            p.cast(0, 1, b"")
        with self.assertRaises(peer.InvalidMessage):
            p.cast(1, 2, switch)
        self.audit(p)

        current = self.backing(5, 2)
        with self.assertRaises(peer.InvalidMessage):
            p.cast(1, 2, current[:-1] + bytes([current[-1] ^ 1]))
        self.audit(p)
        p.remember(2, current)
        self.assertEqual((p.node / "valid-1.qc").read_bytes(), b"\x02" + current)
        self.stop(p, after=False)
        orphan = {"lock-1-5-2.qc": current}
        self.audit(p, orphan)
        p = self.open(p.args)
        self.assertEqual(p.locked, (0, 1))
        self.audit(p, orphan)

        # A noclobber failure leaves a reservation but publishes no share.
        out = self.root / "occupied"
        out.write_bytes(b"original")
        with self.assertRaises(RuntimeError):
            p.command("series-vote", p.node, p.guard, 5, "precommit", p.target(2),
                      p.node / "lock-1-5-2.qc", out)
        self.assertEqual(out.read_bytes(), b"original")
        self.rows[0][5][1] = 2, current
        self.audit(p)
        p = self.open(p.args)
        self.observe(p, 1)
        self.assertEqual(p.locked, (5, 2))
        for voter in self.peers[1:3]:
            voter.remember(2, current)
            self.cast(voter, 1, 2, current)
            p.receive(voter.snapshot(), set())
        decision = self.certificate(5, 1, 2, (0, 1, 2))
        p.step()
        self.assertEqual((p.destination / "prevote.qc").read_bytes(), current)
        self.assertEqual((p.destination / "precommit.qc").read_bytes(), decision)
        self.assertEqual(self.open(p.args).decision, (5, 2, current, decision))
        self.audit(p)
        if self.lean_replay:
            self.replay(p)

    def test_closed_round_and_rolled_back_guard_reject_delayed_work(self):
        p = self.peers[0]
        guard = p.guard / "series.guard"
        self.cast(p, 0, 1)
        old = guard.read_bytes()
        self.advance(p, 4)
        current = guard.read_bytes()
        out = self.root / "delayed.share"
        for r in (0, 3):
            with self.assertRaisesRegex(RuntimeError, "backwards vote|round closed"):
                p.command("series-vote", p.node, p.guard, r, "prevote", p.target(1), "-", out)
        with self.assertRaisesRegex(RuntimeError, "backwards timeout"):
            p.command("series-timeout", p.node, p.guard, 1, 1)
        self.assertEqual(guard.read_bytes(), current)
        guard.write_bytes(old)
        with self.assertRaisesRegex(RuntimeError, "rollback guard mismatch"):
            self.open(p.args)
        with self.assertRaisesRegex(RuntimeError, "rollback guard mismatch"):
            p.command("series-vote", p.node, p.guard, 4, "prevote", p.target(1), "-", out)
        self.assertFalse(out.exists())
        guard.write_bytes(current)
        self.audit(self.open(p.args))


if __name__ == "__main__":
    if "--lean-replay" in sys.argv:
        sys.argv.remove("--lean-replay")
        JournalTest.lean_replay = True
    unittest.main()
