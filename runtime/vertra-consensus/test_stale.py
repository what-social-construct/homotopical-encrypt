"""Real signer, peer and replay checks on two admitted synthetic heights, offline."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import peer
import stale
from synthetic import PIN, admit_second_height, first_height, keys, successor


class StaleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        stack = ExitStack()
        cls.addClassCleanup(stack.close)
        # An earlier IsolatedAsyncioTestCase may have closed the main loop.
        cls.root = stack.enter_context(stale._workspace())
        binary = Path(__file__).resolve().parents[1] / "hcp-relay-keys/target/debug/hcp-relay-keys"
        for scope in (patch.dict(os.environ, VERTRA_KEYS=os.environ.get("VERTRA_KEYS", str(binary))),
                      patch.object(peer.Peer, "log")):
            scope.start()
            cls.addClassCleanup(scope.stop)
        first_height(cls.root)
        cls.saved = stale.capture(cls.root, PIN.hex())
        admit_second_height(cls.root)

    def test_station_three_readmission_keeps_guard_and_reservations(self):
        # Fresh signers here since the stale-frame tests require idle cursors.
        root = self.root / "readmission"
        first_height(root)
        admit_second_height(root)
        node, guard = root / "v3/node", root / "guard-3"
        stage = root / "staged"
        stage.mkdir()
        for slot in (1, 2):
            (stage / f"candidate-{slot}.target").write_bytes(successor(slot))
        # Use the validator's staged form with the expected signer ID.
        advance = ("series-advance", node, guard, node / "decision-1/prevote.qc",
                   node / "decision-1/precommit.qc", root / "chosen.target", stage, 3)

        def retry(step, expected_round, lock=(None, None)):
            before = stale._files(root)
            keys(*advance)
            actual = json.loads(subprocess.check_output(
                [os.environ["VERTRA_KEYS"], "series-status", node, guard, PIN.hex(), node / "roster",
                 stage / "candidate-1.target", stage / "candidate-2.target"], timeout=10))
            self.assertEqual(actual, dict(id=3, height=2, round=expected_round, step=step,
                candidate=1 if step in peer.PHASES else None, locked_round=lock[0], locked_candidate=lock[1]))
            self.assertEqual(stale._files(root), before)

        # A worker can exit after durable advance but before publishing both public files.
        missing = node / "candidate-2.target"
        missing.unlink()
        retry("idle", None)
        missing.write_bytes(successor(2))
        shares = []
        for i in (1, 2, 3):
            out = root / f"{i}.share"
            keys("series-vote", root / f"v{i}/node", root / f"guard-{i}", 1, "prevote",
                 node / "candidate-1.target", "-", out)
            shares.append(out.read_bytes())
        retry("prevote", 1)
        proof = node / "lock-2-1-1.qc"
        proof.write_bytes(peer.CERT + peer.u64(1) + b"\x00" + b"".join(shares))
        keys("series-vote", node, guard, 1, "precommit", node / "candidate-1.target",
             proof, root / "precommit")
        retry("precommit", 1, (1, 1))
        keys("series-timeout", node, guard, 2, 1)
        retry("closed", 1, (1, 1))
        before = stale._files(root)
        (stage / "candidate-2.target").write_bytes(successor(3))
        bad = subprocess.run([os.environ["VERTRA_KEYS"], *map(str, advance)], capture_output=True, timeout=10)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn(b"advance retry changed candidates", bad.stderr)
        self.assertEqual(stale._files(root), before)

    def test_compare_guarded_votes_with_both_archived_pairs(self):
        # Exercise the live comparison with real signers and synthetic ledger
        # objects. The funded run independently checks the objects in Lean.
        with patch.dict(os.environ, VERTRA_ZK=os.getenv("VERTRA_ZK", "vertra-zk")):
            from restart_station import compare_stores
        with stale._workspace() as root, stale._workspace() as work:
            first_height(root)
            admit_second_height(root)
            voters = stale._peers(root, PIN.hex(), 2, work)
            for p in voters[1:]:
                p.advance(1)
            proof = b""
            for phase in (0, 1):
                for p in voters[1:]:
                    p.cast(phase, 1, proof)
                    voters[1].votes[phase][p.id] = p.votes[phase][p.id]
                proof = voters[1].quorum(phase, 1)
            prevote = voters[1].quorum(0, 1)
            blocks = [dict(round=str(r)) for r in (6, 1)]
            for p in voters:
                p.finish(1, 1, prevote, proof)
                home = root / f"v{p.id}"
                ledger = home / "store"
                (ledger / "objects").mkdir(parents=True)
                (home / "receipt-2.json").write_text(json.dumps({"scope": peer.digest(p.scope).hex()}))
                (home / "events-2.jsonl").write_bytes(p.events.read_bytes())
                for height, row in enumerate(blocks, 1):
                    for field in ("history", "checkpoint"):
                        data = f"{height}-{field}".encode()
                        row[field] = peer.digest(data).hex()
                        (ledger / "objects" / row[field]).write_bytes(data)
                    decision = p.node / f"decision-{height}"
                    pv, pc = [(decision / (name + ".qc")).read_bytes() for name in peer.PHASES]
                    pair = b"".join(bytes([1, b]) for b in pv) + b"\0" + pc
                    (ledger / (row["history"] + ".rounds")).write_bytes(pair)
                (ledger / "public-history").write_bytes(bytes.fromhex(blocks[1]["history"]))
            result = compare_stores(root, PIN.hex(), *blocks)
            self.assertEqual([row["status"]["id"] for row in result["active"]], [1, 2, 3])
            self.assertEqual(result["active"][-1]["ballots"][0], peer.digest(prevote[-65:]).hex())
            (root / "v3/node/lock-2-1-1.qc").write_bytes(proof)
            with self.assertRaisesRegex(ValueError, "different retained lock"):
                compare_stores(root, PIN.hex(), *blocks)

    def test_rejects_old_reports_and_rewrapped_vote_without_reservations(self):
        before = stale._files(self.root)
        with ThreadPoolExecutor(max_workers=1) as pool:
            result = pool.submit(stale.probe, self.root, PIN.hex(), self.saved).result()
        self.assertEqual(result["schema"], "vertra-stale-v1")
        self.assertEqual(result["committee"], PIN.hex())
        self.assertNotEqual(result["source_scope"], result["scope"])
        self.assertEqual(result["stale_rejected"], 3)
        self.assertTrue(result["rewrapped_vote_rejected"])
        self.assertTrue(result["original_prevote_verified"])
        self.assertEqual(result["current_accepted"], 2)
        self.assertEqual(result["final_round"], 0)
        self.assertEqual([(r["sender"], r["round"]) for r in result["reports"]], [(2, 5), (1, 5)])
        self.assertEqual([(r["sender"], r["round"]) for r in result["controls"]], [(2, 0), (1, 0)])
        self.assertEqual(stale._files(self.root), before)
        self.assertNotIn(str(self.root), json.dumps(result))
        self.assertNotIn(self.saved.share.hex(), json.dumps(result))

    def test_damaged_originals_cannot_count_as_rejections(self):
        old = self.saved
        def flip(data):
            return data[:-1] + bytes([data[-1] ^ 1])
        for change in (dict(committee="22" * 32), dict(roster=flip(old.roster)), dict(share=flip(old.share)),
                       dict(reports=(old.reports[0], old.reports[0])),
                       dict(reports=(flip(old.reports[0]), old.reports[1])),
                       dict(vote_frame=flip(old.vote_frame)), dict(targets=tuple(reversed(old.targets)))):
            with self.subTest(field=next(iter(change))), self.assertRaises(ValueError):
                stale.probe(self.root, PIN.hex(), replace(old, **change))

    def test_requires_the_original_observed_bytes(self):
        path = self.root / "v0/events-1.jsonl"
        original = path.read_bytes()
        label = peer.digest(self.saved.reports[0]).hex().encode()
        try:
            path.write_bytes(original.replace(label, b"0" * 64))
            with self.assertRaisesRegex(ValueError, "report witness"):
                stale.probe(self.root, PIN.hex(), self.saved)
        finally:
            path.write_bytes(original)

    def test_discarding_every_frame_is_not_a_positive_control(self):
        receive = peer.Peer.receive

        def drop_heartbeat(p, data, blocked):
            if len(data) != len(p.scope) + 9 + 64:
                receive(p, data, blocked)

        with patch.object(peer.Peer, "receive", drop_heartbeat), self.assertRaisesRegex(ValueError, "heartbeat"):
            stale.probe(self.root, PIN.hex(), self.saved)


if __name__ == "__main__":
    unittest.main()
