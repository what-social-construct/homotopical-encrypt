"""Wire and restart regressions with real Rust keys and synthetic admitted targets.

Run with VERTRA_KEYS pointing to the built hcp-relay-keys executable.
No sockets, Lean fixture, or external Python packages are needed.
"""

import asyncio
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, Mock, patch

import peer
from synthetic import PIN, admit_second_height, first_height, target


def record(tag, slot, value):
    return bytes([tag, slot]) + len(value).to_bytes(2, "big") + value


def peer_time(instant):
    # The vote timer reads seconds, while entry into the next round samples ns.
    return patch.multiple(peer, monotonic=Mock(return_value=instant),
                          monotonic_ns=Mock(return_value=round(instant * 1e9)))


class EndpointTest(unittest.TestCase):
    def test_clock_pair_retries_preemption_and_keeps_matching_wall_reading(self):
        ticks = [10, 4_000_010, 4_000_020, 4_000_080]
        with patch.object(peer, "monotonic_ns", side_effect=ticks), \
                patch.object(peer, "time_ns", side_effect=[7, 8]):
            self.assertEqual(peer.clock_sample(), (4_000_050, 8))

    def test_clock_pair_uses_narrowest_of_three_slow_samples(self):
        ticks = [0, 700_000, 800_000, 1_000_000, 1_100_000, 1_500_000]
        with patch.object(peer, "monotonic_ns", side_effect=ticks), \
                patch.object(peer, "time_ns", side_effect=[7, 8, 9]):
            self.assertEqual(peer.clock_sample(), (900_000, 8))

    def test_gather_stays_within_the_existing_timeout(self):
        self.assertEqual(peer.gather_ns(1, None), 200_000_000)
        self.assertEqual(peer.gather_ns(3, None), 250_000_000)
        self.assertEqual(peer.gather_ns(3, 0), 0)
        self.assertEqual(peer.gather_ns(3, 2999), 2_999_000_000)
        for value in (True, -1, 1.5, 3000, 3001):
            with self.subTest(value=value), self.assertRaises(ValueError):
                peer.gather_ns(3, value)

    def parse(self, rows, remote=False):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "endpoints"
            path.write_text(json.dumps(rows))
            return peer.endpoints(path, remote)

    def test_provisioned_addresses(self):
        ports = [5000 + i for i in peer.PEERS]
        rows = [dict(host=peer.HOST, port=p) for p in ports]
        self.assertEqual(self.parse(ports), self.parse(rows))
        rows[-1] = dict(host="192.0.2.12", port=5000)
        with self.assertRaisesRegex(ValueError, "--allow-remote"):
            self.parse(rows)
        self.assertEqual(self.parse(rows, True)[-1], ("192.0.2.12", 5000))

    def test_delay_configuration_is_explicit_and_bounded(self):
        self.assertEqual(peer.delays(None), [0] * 4)
        with TemporaryDirectory() as directory:
            path = Path(directory) / "delays"
            path.write_text("[0, 1, 750, 60000]")
            self.assertEqual(peer.delays(path), [0, 1, 750, 60000])
            for bad in [[0] * 3, [0] * 5, [False, 0, 0, 0], [-1, 0, 0, 0],
                        [0, 0, 0, 60001], [0, 0, 0, 1.5], {"0": 10}]:
                path.write_text(json.dumps(bad))
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    peer.delays(path)

    def test_invalid_configuration_never_becomes_a_destination(self):
        rows = [dict(host=peer.HOST, port=5000 + i) for i in peer.PEERS]
        bad = [rows[0], 5003, {"port": 5003}, dict(rows[3], url="other")]
        bad += [dict(rows[3], port=p) for p in [0, -1, 65536, True, "5003"]]
        bad += [dict(rows[3], host=h) for h in
                ["::1", "localhost", 1, "0.0.0.0", "0.1.2.3", "224.1.2.3",
                 "255.255.255.255", "240.0.0.1", "127.1", "127.0.00.1"]]
        for last in bad:
            with self.subTest(last=last), self.assertRaises(ValueError):
                self.parse(rows[:3] + [last], True)
        with self.assertRaises(ValueError):
            self.parse(rows[:3])


class PeerTest(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        # Real signer subprocesses run synchronously in the event loop.
        asyncio.get_running_loop().slow_callback_duration = 10
        silence = patch.object(peer.Peer, "log")
        silence.start()
        self.addCleanup(silence.stop)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = []
        self.peers = []
        pin = bytes([17]) * 32
        (root / "ports").write_text(json.dumps([5000, 5001, 5002, 5003]))
        keys = os.environ.get("VERTRA_KEYS", "hcp-relay-keys")
        for i in peer.PEERS:
            node, guard = root / f"node{i}", root / f"guard{i}"
            node.mkdir()
            guard.mkdir()
            self.args.append(SimpleNamespace(node=node, guard=guard, id=i, registry=root,
                                             pin=pin.hex(), endpoints=root / "ports",
                                             events=root / f"{i}.events",
                                             height=1, slot=1, timeout=60))
            subprocess.run([keys, "keygen", node / "seed", root / f"{i}.pub"], check=True)
        roster = b"".join((root / f"{i}.pub").read_bytes() for i in peer.PEERS)
        for a in self.args:
            (a.node / "roster").write_bytes(roster)
            for slot in (1, 2):
                (a.node / f"candidate-{slot}.target").write_bytes(target(pin, slot))
            subprocess.run([keys, "series-init", a.node, str(a.id), a.pin,
                            a.node / "roster", a.guard], check=True)
            self.peers.append(self.open_peer(a.id))
        self.p = self.peers[0]

    def open_peer(self, i):
        work = TemporaryDirectory(dir=self.root)
        self.addCleanup(work.cleanup)
        return peer.Peer(self.args[i], Path(work.name))

    def events(self, i=0):
        return [json.loads(line) for line in self.args[i].events.read_text().splitlines()]

    def measured(self, i, delay=None):
        args = self.args[i]
        args.events = self.root / f"{i}.timed"
        if delay is None:
            args.measure = True
        else:
            args.delay_ms = self.root / f"{i}.delay"
            args.delay_ms.write_text(json.dumps(delay))
        return self.open_peer(i)

    def packet(self, sender, r, payload=b""):
        body = self.p.scope + bytes([sender]) + peer.u64(r) + payload
        return body + self.peers[sender].sign(body)

    def quorum(self, r, phase, slot, proof=b""):
        for p in self.peers[1:]:
            if p.round != r:
                p.advance(r)
            p.cast(phase, slot, proof)
            self.peers[1].votes[phase][p.id] = p.votes[phase][p.id]
        return self.peers[1].quorum(phase, slot)

    async def test_one_stalled_link_does_not_block_other_updates(self):
        release = asyncio.Event()
        sent = []

        async def send(i, frame):
            sent.append((i, frame))
            if i == 1:
                await release.wait()

        p = self.p
        p.send = send
        p.broadcast(b"first", {3})
        await asyncio.sleep(0)
        p.broadcast(b"second", {3})
        await asyncio.sleep(0)
        self.assertEqual(sent, [(1, b"first"), (2, b"first"), (2, b"second")])
        p.broadcast(b"third", {2, 3})
        self.assertEqual(p.pending, {1: b"third"})
        release.set()
        await asyncio.gather(*p.outgoing.values())
        self.assertEqual([frame for i, frame in sent if i == 1], [b"first", b"third"])
        self.assertFalse(p.pending)
        p.broadcast(b"latest", {2, 3})
        await asyncio.gather(*p.outgoing.values())
        self.assertEqual(sent[-1], (1, b"latest"))

    async def test_pending_change_obeys_partition_and_deduplicates_heartbeat(self):
        p = self.p
        gate = asyncio.Event()
        sent = []

        async def block(i, data):
            sent.append((i, data))
            await gate.wait()

        p.send = block
        p.broadcast(b"first", {3})
        await asyncio.sleep(0)
        p.broadcast(b"first", {3})
        p.broadcast(b"next", {2, 3})
        (p.node / "blocked.json").write_text("[1]")
        gate.set()
        await asyncio.gather(*p.outgoing.values())
        self.assertEqual(sent, [(1, b"first"), (2, b"first")])
        self.assertFalse(p.pending)
        # A pending heartbeat identical to the active send is redundant
        # even when the link stays open the entire time.
        (p.node / "blocked.json").write_text("[]")
        gate.clear()
        p.broadcast(b"same", {2, 3})
        await asyncio.sleep(0)
        p.broadcast(b"same", {2, 3})
        gate.set()
        await asyncio.gather(*p.outgoing.values())
        self.assertEqual(sent.count((1, b"same")), 1)
        self.assertFalse(p.pending)

    async def test_gather_defers_only_the_proposal(self):
        self.args[0].gather_ms = 1500
        p = self.measured(0)
        entry = self.events()[1]
        self.assertTrue(entry["fresh"])
        self.assertEqual(entry["gather_ns"], 1_500_000_000)
        deadline = p.deadline
        self.assertAlmostEqual(deadline - p.propose_at, 58.5)
        with patch.object(peer, "monotonic", return_value=p.propose_at - 0.01):
            p.step()
            self.assertIsNone(p.offer)
            self.assertEqual(p.deadline, deadline)
        with patch.object(peer, "monotonic", return_value=p.propose_at):
            p.step()
            self.assertIsNotNone(p.offer)
        retry = self.measured(0)
        self.assertFalse([e for e in self.events() if e["event"] == "enter"][-1]["fresh"])
        self.assertEqual(retry.votes[0], p.votes[0])

    def second_height_peers(self, *, staged=None):
        with patch.dict(os.environ, VERTRA_KEYS=self.p.keys):
            first_height(self.root)
            admit_second_height(self.root)
        for i in peer.PEERS:
            home = self.root / f"v{i}"
            self.args[i] = SimpleNamespace(
                id=i, node=home / "node", guard=self.root / f"guard-{i}", registry=home / "registry",
                endpoints=home / "trust/peers.json", pin=PIN.hex(), height=2, slot=1, timeout=7,
                fd=10, allow_remote=False, trace_precommits=True, staged_precommit=i == staged)
        for i in (1, 2, 3):
            self.peers[i] = self.measured(i)
        return self.peers[1:]

    async def test_only_staged_loopback_precommits_get_the_longer_wait(self):
        self.second_height_peers(staged=3)
        self.assertNotIn("precommit_timeout_ns", self.events(1)[0])
        self.assertEqual(self.events(3)[0]["precommit_timeout_ns"], 600_000_000_000)
        with patch.object(peer, "monotonic", return_value=100):
            prevotes = self.quorum(1, 0, 1)
            self.assertEqual([p.deadline - 100 for p in self.peers[1:]], [7, 7, 7])
        with patch.object(peer, "monotonic", return_value=103):
            self.quorum(1, 1, 1, prevotes)
            self.assertEqual([p.deadline - 103 for p in self.peers[1:]], [7, 7, 600])
        with patch.object(self.args[3], "allow_remote", True), self.assertRaisesRegex(
                ValueError, "staged local precommit"):
            self.open_peer(3)

    def partial_precommit_delivery(self):
        one, two, three = self.second_height_peers()
        prevotes = self.quorum(1, 0, 1)
        # Stagger the casts by one second, keeping the same ordinary phase timer.
        start = peer.monotonic()
        for delay, p in enumerate((one, two, three)):
            p.remember(1, prevotes)
            with patch.object(peer, "monotonic", return_value=start + delay):
                p.cast(1, 1, prevotes)
            self.assertEqual(p.deadline, start + delay + p.args.timeout)
        one.receive(three.snapshot(), set())
        self.assertEqual(set(one.votes[1]), {1, 3})
        self.assertEqual(one.votes[1][3], three.votes[1][3])
        self.assertEqual(set(two.votes[1]), {2})
        return one, two, three, prevotes

    def recovered_precommit(self, three, prevotes):
        # Reopen without the replaceable cache. The retry omits the standalone prevote.
        share = three.votes[1][3][1]
        three.cache.unlink()
        reopened = self.open_peer(3)
        retry = reopened.snapshot()
        self.assertEqual(retry[:-64], reopened.scope + bytes([3]) + peer.u64(1)
                         + record(peer.VALID, 1, prevotes) + record(peer.PRECOMMIT, 1, share))
        return reopened, retry

    async def test_late_precommit_retry_after_ordinary_timeouts(self):
        one, two, three, prevotes = self.partial_precommit_delivery()
        for p in (one, two):
            deadline = p.deadline
            with patch.object(peer, "monotonic", return_value=deadline - 0.001):
                p.step()
                self.assertEqual(p.round, 1)
            with patch.object(peer, "monotonic", return_value=deadline):
                p.step()
            self.assertEqual(p.round, 2)
            self.assertEqual(p.votes, [{}, {}])
            self.assertEqual(p.locked, (1, 1))
            self.assertEqual(p.read_lock(1, 1), prevotes)

        _, retry = self.recovered_precommit(three, prevotes)
        for p in (one, two):
            status = p.require_status()
            self.assertEqual((status["round"], status["step"]), (1, "closed"))
            self.assertEqual((status["locked_round"], status["locked_candidate"]), (1, 1))
            paths = (p.node / "series.state", p.guard / "series.guard", p.lock_path(1, 1))
            saved = [path.read_bytes() for path in paths]
            events = self.events(p.id)
            self.assertEqual([row["event"] for row in events[-2:]], ["timeout", "enter"])
            deadline = p.deadline
            for _ in range(2):
                p.receive(retry, set())
                self.assertEqual(p.round, 2)
                self.assertEqual(p.deadline, deadline)
                self.assertEqual(p.votes, [{}, {}])
                self.assertEqual((p.early, p.progress), ({}, {}))
                self.assertEqual(p.locked, (1, 1))
                self.assertEqual(p.valid, (1, 1, prevotes))
                self.assertIsNone(p.decision)
                self.assertFalse(p.destination.exists())
            self.assertEqual(self.events(p.id), events)
            self.assertEqual([path.read_bytes() for path in paths], saved)

        # A fresh proposal can still use the retained evidence in round two.
        with patch.object(peer, "monotonic", return_value=two.propose_at):
            two.step()
        one.receive(two.snapshot(), set())
        self.assertEqual((one.offer[0], one.offer[1][64:]), (1, prevotes))
        self.assertEqual(one.votes, [{2: two.votes[0][2]}, {}])

    async def test_stale_precommit_trace_is_local_and_bounded(self):
        one, _, three, prevotes = self.partial_precommit_delivery()
        one.advance(2)
        _, retry = self.recovered_precommit(three, prevotes)
        self.args[1].trace_retries = True
        for remote, expected in ((False, 16), (True, 0)):
            self.args[1].allow_remote = remote
            receiver = self.open_peer(1)
            start = len(self.events(1))
            with self.assertRaises(peer.InvalidMessage):
                receiver.receive(retry[:-1] + bytes([retry[-1] ^ 1]), set())
            self.assertEqual(len(self.events(1)), start)
            for _ in range(17):
                receiver.receive(retry, set())
            rows = self.events(1)[start:]
            self.assertEqual([e["event"] for e in rows], ["stale_precommit"] * expected)
            for e in rows:
                self.assertEqual((e["peer"], e["reported_round"], e["round"]), (3, 1, 2))
                self.assertEqual((e["frame"], e["voters"]), (peer.digest(retry).hex(), []))
            self.assertEqual(receiver.votes, [{}, {}])
            self.assertEqual((receiver.early, receiver.progress), ({}, {}))
            self.assertIsNone(receiver.decision)

    def staggered_retry(self):
        one, two, three, prevotes = self.partial_precommit_delivery()
        self.assertLess(one.deadline, two.deadline)
        with peer_time(one.deadline):
            one.step()
            two.step()
            self.assertEqual((one.round, two.round), (2, 1))
            self.assertEqual(one.votes, [{}, {}])
            self.assertEqual(set(two.votes[1]), {2})

            reopened, retry = self.recovered_precommit(three, prevotes)
            deadlines = one.deadline, two.deadline
            first_log, second_log = self.events(1), self.events(2)
            expected = [dict(two.votes[0]), {2: two.votes[1][2], 3: three.votes[1][3]}]
            for _ in range(2):
                for p in (one, two):
                    p.receive(retry, set())
                    p.step()
                    self.assertEqual((p.early, p.progress), ({}, {}))
                    self.assertIsNone(p.decision)
                    self.assertFalse(p.destination.exists())
                self.assertEqual((one.round, two.round), (2, 1))
                self.assertEqual((one.deadline, two.deadline), deadlines)
                self.assertEqual(one.votes, [{}, {}])
                self.assertEqual(two.votes, expected)

        self.assertEqual(self.events(1), first_log)
        added = self.events(2)[len(second_log):]
        self.assertEqual([e["event"] for e in added], ["accept", "precommit_support"])
        support = added[1]
        self.assertEqual(support["frame"], peer.digest(retry).hex())
        self.assertEqual((support["peer"], support["round"], support["slot"]), (3, 1, 1))
        self.assertEqual((support["before"], support["after"]), ([2], [2, 3]))
        self.assertTrue(support["retained"])
        self.assertFalse(support["unchanged"])
        return one, two, reopened, prevotes

    async def test_precommit_retry_between_ordinary_timeouts(self):
        one, two, _, prevotes = self.staggered_retry()
        for p, step in ((one, "closed"), (two, "precommit")):
            status = p.require_status()
            self.assertEqual((status["round"], status["step"]), (1, step))
            self.assertEqual((status["locked_round"], status["locked_candidate"]), (1, 1))
            self.assertEqual(p.read_lock(1, 1), prevotes)
            self.assertEqual(p.valid, (1, 1, prevotes))

    def staggered_decision(self):
        one, two, three, prior = self.staggered_retry()
        voters = (one, two, three)
        with peer_time(two.deadline):
            two.step()
        self.assertEqual((two.round, two.votes), (2, [{}, {}]))
        self.assertLess(two.propose_at, min(p.deadline for p in voters))

        # Build the expected certificates from each signer's own fresh ballot.
        def certificate(phase):
            shares = []
            for p in voters:
                slot, share = p.votes[phase][p.id]
                self.assertEqual(slot, 1)
                p.verify_vote(p.id, 2, phase, slot, share)
                shares.append(share)
            return peer.CERT + peer.u64(2) + bytes([phase]) + b"".join(shares)

        with peer_time(two.propose_at):
            two.step()
            self.assertEqual((two.offer[0], two.offer[1][64:]), (1, prior))
            proposal = two.snapshot()
            # A repeated proposal is only one witness for catch-up.
            for _ in range(2):
                three.receive(proposal, set())
                three.step()
                self.assertEqual((three.round, set(three.progress)), (1, {2}))
                self.assertEqual(three.early[2][peer.PROPOSE], two.offer)
                self.assertEqual(three.votes[0], {})
                self.assertEqual(set(three.votes[1]), {3})

            one.receive(proposal, set())
            one.step()
            reply = one.snapshot()
            three.receive(reply, set())
            self.assertEqual((three.round, three.early, three.offer), (2, {}, two.offer))
            self.assertEqual(three.votes, [{1: one.votes[0][1], 2: two.votes[0][2]}, {}])
            jumps = [e for e in self.events(3) if e["event"] == "catchup"]
            self.assertEqual([(e["round"], e["next_round"]) for e in jumps], [(1, 2)])
            self.assertCountEqual(jumps[0]["reports"], [[2, 2, peer.digest(proposal).hex()],
                                                       [1, 2, peer.digest(reply).hex()]])
            three.step()
            two.receive(reply, set())
            third = three.snapshot()
            for p in (one, two):
                p.receive(third, set())

            prevotes = certificate(0)
            for p in voters:
                self.assertEqual(p.votes[1], {})
                p.step()
                self.assertEqual(p.valid, (2, 1, prevotes))
                self.assertEqual(set(p.votes[1]), {p.id})
            precommits = certificate(1)
            # Freeze all three updates before a decision could replace a vote frame.
            frames = {p.id: p.snapshot() for p in voters}
            for p in voters:
                for sender, frame in frames.items():
                    if sender != p.id:
                        self.assertIsNone(p.decision)
                        p.receive(frame, set())
                        p.step()
                self.assertEqual(p.decision, (2, 1, prevotes, precommits))
                self.assertEqual(p.read_lock(1, 1), prior)
                self.assertEqual(p.read_lock(2, 1), prevotes)
                self.assertEqual((p.destination / "slot").read_bytes(), b"1")
                self.assertEqual((p.destination / "prevote.qc").read_bytes(), prevotes)
                self.assertEqual((p.destination / "precommit.qc").read_bytes(), precommits)
        return voters, prior

    async def test_round_two_after_staggered_precommit_retry(self):
        voters, _ = self.staggered_decision()
        for p in voters:
            rows = [e for e in self.events(p.id) if e["round"] == 2
                    and e["event"] in ("prevote", "precommit", "decide")]
            self.assertEqual([e["event"] for e in rows], ["prevote", "precommit", "decide"])
            self.assertEqual(rows[-1]["via"], "votes")

    async def test_idle_voter_reopens_staggered_decision(self):
        voters, prior = self.staggered_decision()
        sender = voters[0]
        _, _, prevotes, precommits = sender.decision
        paths = (self.args[0].node / "series.state", self.args[0].guard / "series.guard")

        def signer_files():
            return [(path.stat().st_ino, path.read_bytes()) for path in paths]

        saved = signer_files()
        idle = self.measured(0)
        status = idle.require_status()
        self.assertEqual((status["step"], status["round"], status["locked_round"]),
                         ("idle", None, None))
        initial = self.events()
        self.assertEqual([e["event"] for e in initial], ["context", "enter"])

        # The envelope and each certificate are genuine. Only the rounds disagree.
        valid = sender.snapshot()
        body = valid[:-64].replace(prevotes, prior, 1)
        self.assertNotEqual(body, valid[:-64])
        signature = sender.sign(body)
        idle.verify(sender.id, body, signature)
        idle.check_qc(1, 1, 0, prior)
        idle.check_qc(1, 2, 1, precommits)
        with self.assertRaises(peer.InvalidMessage):
            idle.receive(body + signature, set())
        self.assertEqual((idle.round, idle.decision, idle.votes), (0, None, [{}, {}]))
        self.assertFalse(idle.destination.exists())
        self.assertEqual(self.events(), initial)
        self.assertEqual(signer_files(), saved)

        idle.receive(valid, set())
        self.assertEqual(idle.decision, sender.decision)
        self.assertEqual(signer_files(), saved)
        published = idle.destination
        self.assertEqual((published / "slot").read_bytes(), b"1")
        self.assertEqual((published / "prevote.qc").read_bytes(), prevotes)
        self.assertEqual((published / "precommit.qc").read_bytes(), precommits)
        accepted, decided = self.events()[len(initial):]
        self.assertEqual((accepted["event"], accepted["local_round"], accepted["round"]),
                         ("accept", 0, 2))
        self.assertEqual((decided["event"], decided["via"]), ("decide", "relay"))

        # Startup checks the stored pair independently, before announcing a reopen.
        log = self.events()
        (published / "prevote.qc").write_bytes(prior)
        with self.assertRaises(peer.InvalidMessage):
            self.open_peer(0)
        self.assertEqual(self.events(), log)
        self.assertEqual(signer_files(), saved)
        self.assertEqual((published / "precommit.qc").read_bytes(), precommits)
        (published / "prevote.qc").write_bytes(prevotes)
        reopened = self.open_peer(0)
        reopened.step()
        self.assertEqual(reopened.decision, sender.decision)
        self.assertEqual(reopened.snapshot(), idle.snapshot())
        self.assertEqual(reopened.require_status(), status)
        self.assertEqual(signer_files(), saved)
        self.assertEqual([e["event"] for e in self.events()[len(log):]], ["context", "reopen"])

    async def test_provisioned_destination_and_inherited_listener(self):
        rows = [dict(host=f"192.0.2.{i + 1}", port=5000) for i in peer.PEERS]
        self.args[0].endpoints.write_text(json.dumps(rows))
        self.args[0].allow_remote = True
        p = self.open_peer(0)
        writer = Mock(drain=AsyncMock())
        with patch("asyncio.open_connection", return_value=(None, writer)) as connect:
            await p.send(2, b"frame")
            connect.assert_awaited_once_with("192.0.2.3", 5000, limit=peer.MAX_FRAME)
        with patch("peer.socket.socket") as sock:
            listener = sock.return_value
            listener.family = peer.socket.AF_INET
            listener.getsockname.return_value = ("192.0.2.1", 5000)
            self.assertIs(peer.listen(p.endpoints[0], 10), listener)
            with self.assertRaises(peer.InvalidMessage):
                peer.listen(p.endpoints[1], 10)

    async def test_events_measure_local_progress_and_bound_the_log(self):
        p = self.p
        p.propose_at = 0
        p.step()
        p.deadline = 0
        p.step()
        rows = self.events()
        self.assertEqual([e["event"] for e in rows],
                         ["enter", "propose", "prevote", "timeout", "enter"])
        for e in rows:
            self.assertEqual((e["id"], e["height"]), (0, 1))
            self.assertGreater(e["wall_ns"], 0)
            self.assertNotIn("cost_ns", e)
            self.assertEqual(e["elapsed_ns"], e["monotonic_ns"] - p.started_ns)
            start = rows[0 if e["round"] == 0 else -1]["monotonic_ns"]
            self.assertEqual(e["round_elapsed_ns"], e["monotonic_ns"] - start)
        with patch.object(peer, "MAX_LOG", peer.MAX_EVENT * 4):
            for _ in range(20):
                p.event("timeout", next_round=2)
            self.assertLessEqual(p.args.events.stat().st_size, peer.MAX_LOG)
            self.assertEqual(self.events()[-1]["event"], "truncated")
        p.events = p.node / "seed"
        original = p.events.read_bytes()
        with self.assertRaisesRegex(ValueError, "dedicated peer event file"):
            p.event("enter")
        self.assertEqual(p.events.read_bytes(), original)

    async def test_first_attempt_includes_retries_and_only_valid_frames_are_measured(self):
        source, dest = self.measured(0, [0, 25, 0, 0]), self.measured(1)
        source.propose_at = 0
        source.step()
        frame = source.snapshot()
        writer = Mock(drain=AsyncMock())
        with patch("asyncio.open_connection", side_effect=[OSError(), (None, writer)]), \
                patch("asyncio.sleep") as delay:
            await source.send(1, frame)
            first = self.events()[-1]
            await source.send(1, frame)
            self.assertEqual(delay.await_count, 2)
            delay.assert_awaited_with(0.025)
        writer.write.assert_called_once_with(len(frame).to_bytes(4, "big") + frame)
        self.assertEqual([e for e in self.events() if e["event"] == "send"], [first])
        self.assertEqual((first["peer"], first["delay_ms"]), (1, 25))
        context, enter, proposal, vote = self.events()[:4]
        self.assertEqual((context["event"], enter["event"]), ("context", "enter"))
        self.assertEqual(context["committee"], self.args[0].pin)
        self.assertEqual(context["scope"], peer.digest(source.scope).hex())
        self.assertEqual(context["timeout_ns"], 60_000_000_000)
        for row in (proposal, vote):
            self.assertGreaterEqual(row["cost_ns"], 0)
        dest.receive(frame, {0})
        forged_vote = record(peer.PREVOTE, 2, source.votes[0][0][1])
        for invalid in (frame[:-1] + bytes([frame[-1] ^ 1]), self.packet(0, 0, forged_vote)):
            with self.assertRaises(peer.InvalidMessage):
                dest.receive(invalid, set())
        self.assertFalse(any(e["event"] == "accept" for e in self.events(1)))
        dest.receive(frame, set())
        dest.receive(frame, set())
        [accepted] = [e for e in self.events(1) if e["event"] == "accept"]
        self.assertEqual(accepted["peer"], 0)
        self.assertGreaterEqual(accepted["verify_ns"], 0)
        for row in (first, accepted):
            self.assertEqual(row["frame"], peer.digest(frame).hex())
            self.assertEqual(row["phases"], ["propose", "prevote"])
            self.assertEqual(row["slots"], [1, 1])
            self.assertEqual((row["round"], row["local_round"]), (0, 0))

    async def test_complete_observed_round_with_real_signed_frames(self):
        from measure import assess_round, links
        ids = [0, 1, 2]
        group = [self.measured(i) for i in ids]

        def deliver(src):
            frame = src.snapshot()
            for dest in group:
                if dest != src:
                    src.observe("send", dest.id, frame)
                    dest.receive(frame, set())

        # Schedule the exact signed snapshots in memory, without a fourth
        # participant or an assumption about socket delivery order.
        group[0].propose_at = 0
        group[0].step()
        deliver(group[0])
        for voter in group[1:]:
            voter.step()
            deliver(voter)
        for voter in group:
            voter.step()
        for voter in reversed(group):
            deliver(voter)
        for voter in group:
            voter.step()
            self.assertEqual(voter.decision[:2], (0, 1))
        traces = {i: self.events(i) for i in ids}
        errors = {i: 1_000_000 for i in ids}
        stats, pairs = links(traces, errors, set())
        self.assertEqual(stats["deliveries"], 12)
        timing = assess_round(ids, 0, 1, traces, pairs, errors)
        self.assertIsNotNone(timing["budget_ns"])
        first = min(rows[1]["wall_ns"] for rows in traces.values())
        last = max(rows[-1]["wall_ns"] for rows in traces.values())
        self.assertLessEqual(last - first, timing["budget_ns"])

    async def test_delay_yields_to_other_destinations_and_rechecks_partition(self):
        p = self.measured(0, [0, 30000, 0, 0])
        release = asyncio.Event()
        writer = Mock(drain=AsyncMock())

        async def hold(seconds):
            self.assertEqual(seconds, 30)
            await release.wait()

        with patch("asyncio.sleep", side_effect=hold), \
                patch("asyncio.open_connection", return_value=(None, writer)) as connect:
            p.broadcast(p.snapshot(), {3})
            await asyncio.wait_for(p.outgoing[2], 1)
            self.assertFalse(p.outgoing[1].done())
            p.broadcast(b"changed", {2, 3})
            (p.node / "blocked.json").write_text("[1]")
            release.set()
            await asyncio.wait_for(p.outgoing[1], 1)
            connect.assert_awaited_once_with(*p.endpoints[2], limit=peer.MAX_FRAME)
        self.assertEqual({e["peer"] for e in self.events() if e["event"] == "send"}, {1, 2})

    async def test_early_precommit_and_relay_keep_the_authenticated_round(self):
        p = self.measured(0)
        pv = self.quorum(1, 0, 2)
        pc = self.quorum(1, 1, 2, pv)
        self.peers[1].remember(2, pv)
        early = self.peers[1].snapshot()
        for _ in range(2):
            p.receive(early, set())
        p.advance(1)
        p.step()
        p.advance(3)
        p.receive(self.packet(1, 1, record(peer.DECIDE, 2, pv + pc)), set())
        rows = self.events()
        accepted, relay = [e for e in rows if e["event"] == "accept"]
        self.assertEqual(accepted["phases"], ["valid", "prevote", "precommit"])
        self.assertEqual(accepted["slots"], [2, 2, 2])
        self.assertEqual((accepted["round"], accepted["local_round"]), (1, 0))
        self.assertNotIn("round_elapsed_ns", accepted)
        self.assertEqual((relay["round"], relay["local_round"], relay["phases"]), (1, 3, ["decide"]))
        self.assertEqual((rows[-1]["event"], rows[-1]["via"]), ("decide", "relay"))
        self.assertNotIn("round_elapsed_ns", rows[-1])
        self.assertEqual([e["event"] for e in rows if "cost_ns" in e], ["precommit", "decide"])
        self.open_peer(0)
        self.assertEqual([e["event"] for e in self.events()[-2:]], ["context", "reopen"])

    async def test_measurement_limit_does_not_stop_consensus(self):
        p = self.measured(0)
        with patch.object(peer, "MAX_LINK_EVENTS", 1):
            p.receive(self.packet(1, 1), set())
            p.receive(self.packet(2, 1), set())
            self.assertEqual(p.round, 1)
            self.assertEqual(self.events()[-1]["event"], "truncated")
            self.assertEqual(len(p.observed), 1)

    async def test_framing_and_future_rounds(self):
        p = self.p
        for raw in [b"", bytes(4), b"\xff" * 4, b"\0\0\0\2a", b"\0\0\0\1ab"]:
            reader = asyncio.StreamReader()
            reader.feed_data(raw)
            reader.feed_eof()
            await p.read_one(reader, Mock())
            self.assertTrue(p.inbox.empty())
        update = self.packet(1, 9)
        with self.assertRaises(peer.InvalidMessage):
            p.receive(update[:-1] + bytes([update[-1] ^ 1]), set())
        p.receive(update, {1})
        self.assertEqual(p.progress, {})
        for _ in range(3):
            p.receive(update, set())
        self.assertEqual(p.round, 0)
        p.receive(self.packet(2, 3), set())
        self.assertEqual(p.round, 3)
        self.assertEqual(self.events()[-2]["event"], "catchup")
        self.assertEqual(p.require_status()["step"], "closed")
        p.receive(self.packet(2, 1), set())
        self.assertEqual(p.round, 3)

    async def test_jump_keeps_distinct_authenticated_high_water_marks(self):
        p = self.measured(0)
        high, second = self.packet(1, 9), self.packet(2, 5)
        for item in (high, high, self.packet(1, 8)):
            p.receive(item, set())
        self.assertEqual(p.round, 0)
        p.receive(second, {2})
        self.assertEqual(p.round, 0)
        p.receive(second, set())
        self.assertEqual(p.round, 5)
        ahead = [[e["peer"], e["reported_round"], e["frame"]] for e in self.events()
                 if e["event"] == "ahead"]
        [jump] = [e for e in self.events() if e["event"] == "catchup"]
        self.assertEqual(ahead, [[1, 9, peer.digest(high).hex()], [2, 5, peer.digest(second).hex()]])
        self.assertEqual(jump["reports"], ahead)
        # The lower report is no longer ahead. Its duplicate cannot
        # combine with the remaining higher report for another advance.
        p.receive(second, set())
        self.assertEqual(p.round, 5)
        p.receive(self.packet(3, 6), set())
        self.assertEqual(p.round, 6)

    async def test_early_offer_and_prevote_survive_sparse_retries_until_entry(self):
        p, leader = self.peers[:2]
        leader.advance(1)
        leader.propose_at = 0
        leader.step()
        early = leader.snapshot()
        p.receive(early, {1})
        self.assertFalse(p.early)
        for _ in range(3):
            p.receive(early, set())
            p.receive(self.packet(1, 1), set())
        self.assertEqual(set(p.early[1]), {peer.PREVOTE, peer.PROPOSE})
        self.assertEqual((p.round, p.offer, p.votes), (0, None, [{}, {}]))
        p.receive(self.packet(2, 1), set())
        self.assertFalse(p.early)
        self.assertEqual((p.round, p.offer), (1, leader.offer))
        self.assertEqual(p.votes[0][1], leader.votes[0][1])
        p.step()
        self.assertEqual(p.require_status()["step"], "prevote")

    async def test_early_precommit_waits_for_entry_and_skipped_round_is_dropped(self):
        p = self.p
        pv = self.quorum(1, 0, 2)
        self.quorum(1, 1, 2, pv)
        sender = self.peers[1]
        sender.remember(2, pv)
        p.receive(sender.snapshot(), set())
        self.assertIsNone(p.valid)
        self.assertFalse(p.cache.exists())
        p.advance(1)
        self.assertEqual(p.valid, (1, 2, pv))
        self.assertEqual(p.votes[1][1], sender.votes[1][1])
        self.assertFalse(p.early)
        laggard = self.peers[2]
        laggard.advance(2)
        laggard.cast(0, 2, b"")
        p.receive(laggard.snapshot(), set())
        self.assertTrue(p.early)
        p.advance(3)
        self.assertFalse(p.early)
        self.assertEqual(p.votes, [{}, {}])

    async def test_authenticated_malformed_votes_and_decision(self):
        p = self.p
        pv = self.quorum(0, 0, 2)
        pc = self.quorum(0, 1, 2, pv)
        vote = record(peer.PREVOTE, 2, self.peers[1].votes[0][1][1])
        for sender, payload in [(1, vote * 2), (2, vote), (1, vote[:-1]), (1, vote + b"x"),
                                (2, record(peer.DECIDE, 1, pv + pc)),
                                (2, record(peer.DECIDE, 2, pc + pv))]:
            with self.assertRaises(peer.InvalidMessage):
                p.receive(self.packet(sender, 0, payload), set())
        self.assertEqual(p.votes, [{}, {}])
        self.assertFalse(p.destination.exists())
        p.advance(4)
        p.receive(self.packet(1, 0, record(peer.DECIDE, 2, pv + pc)), set())
        self.assertEqual((p.destination / "slot").read_bytes(), b"2")
        self.assertEqual(p.snapshot(), self.open_peer(0).snapshot())
        decided, reopened = self.events()[-2:]
        self.assertEqual((decided["event"], decided["slot"], decided["via"]), ("decide", 2, "relay"))
        self.assertNotIn("round_elapsed_ns", decided)
        self.assertEqual(reopened["event"], "reopen")

    async def test_complete_certificate_precedes_timeout_without_late_vote(self):
        p = self.p
        pv = self.quorum(0, 0, 1)
        self.quorum(0, 1, 1, pv)
        for voter in self.peers[1:]:
            voter.remember(1, pv)
            p.receive(voter.snapshot(), set())
        p.deadline = 0
        p.step()
        self.assertEqual(p.decision[:2], (0, 1))
        self.assertEqual(p.require_status()["step"], "idle")
        decided = self.events()[-1]
        self.assertEqual((decided["event"], decided["slot"], decided["via"]), ("decide", 1, "votes"))
        self.assertGreaterEqual(decided["round_elapsed_ns"], 0)

    async def test_expiry_with_only_prevotes_sends_no_precommit(self):
        p = self.p
        self.quorum(0, 0, 1)
        for voter in self.peers[1:]:
            p.receive(voter.snapshot(), set())
        p.deadline = 0
        p.step()
        self.assertIsNone(p.decision)
        self.assertEqual(p.valid[:2], (0, 1))
        self.assertEqual(p.require_status()["step"], "closed")

    async def test_highest_lock_holder_justifies_the_fourth_turn_after_restart(self):
        # Two different rounds, each with just one precommit. No decision
        # exists and no honest signer has voted for both values in one round.
        low, high, free, _ = self.peers
        for p in (low, high, free):
            p.cast(0, 1, b"")
        for p in (high, free):
            low.receive(p.snapshot(), set())
        low.step()
        low.advance(1)
        backing = self.quorum(1, 0, 2)
        high.step()
        for p in (low, high, free):
            p.advance(2)
        self.assertEqual((low.locked, high.locked, free.locked), ((0, 1), (1, 2), (None, None)))

        # Starting at round 2, the leaders are 2, 3, 0, 1. Timeouts alone
        # preserve the locks. Leader 1 has to recover its own certificate.
        high = self.open_peer(1)
        group = (low, high, free)
        for r in (3, 4, 5):
            for p in group:
                p.advance(r)
                self.assertIsNone(p.decision)
        with self.assertRaisesRegex(RuntimeError, "intervening prevote QC required"):
            low.cast(0, 2, b"")
        self.assertEqual(high.args.slot, 1)
        high.propose_at = 0
        high.step()
        self.assertEqual((high.offer[0], high.offer[1][64:]), (2, backing))
        for p in (low, free):
            p.receive(high.snapshot(), set())
            p.step()
        for phase in (0, 1):
            frames = [p.snapshot() for p in group]
            for receiver in group:
                for sender, frame in zip(group, frames):
                    if sender != receiver:
                        receiver.receive(frame, set())
                self.assertEqual(receiver.votes[phase][receiver.id][0], 2)
                receiver.step()
        for p in group:
            self.assertEqual(p.decision[:2], (5, 2))

    async def test_unlocked_proposer_uses_the_newest_received_backing(self):
        low, high, proposer, _ = self.peers
        first = self.quorum(0, 0, 1)
        low.remember(1, first)
        low.step()
        second = self.quorum(1, 0, 2)
        high.step()
        for p in (low, high, proposer):
            p.advance(2)
        self.assertEqual([p.locked for p in (low, high, proposer)],
                         [(0, 1), (1, 2), (None, None)])
        self.assertIsNone(proposer.valid)
        # The current proposer owns neither lock. Deliver the newest first
        # and the older one last. Neither arrival is itself a new reservation.
        for p in (high, low):
            proposer.receive(p.snapshot(), set())
        self.assertEqual(proposer.valid, (1, 2, second))
        self.assertEqual(proposer.args.slot, 1)
        proposer.propose_at = 0
        proposer.step()
        self.assertEqual((proposer.offer[0], proposer.offer[1][64:]), (2, second))
        for p in (low, high):
            p.receive(proposer.snapshot(), set())
            p.step()
        for p in (low, high, proposer):
            self.assertEqual(p.votes[0][p.id][0], 2)
        self.assertEqual(low.switch_path(2, 2).read_bytes(), second)
        self.assertFalse(high.switch_path(2, 2).exists())

    async def test_newer_certificate_preserves_the_backing_for_a_quiet_turn(self):
        p = self.p
        old = self.quorum(0, 0, 1)
        p.remember(1, old)
        p.step()
        saved = p.lock_path(0, 1)
        self.assertEqual(saved.read_bytes(), old)
        newer = self.quorum(1, 0, 2)
        p.advance(4)
        p.remember(2, newer)
        p = self.open_peer(0)
        self.assertEqual(p.locked, (0, 1))
        self.assertEqual(p.valid, (1, 2, newer))
        self.assertEqual(saved.read_bytes(), old)
        p.propose_at = 0
        p.step()
        self.assertEqual((p.offer[0], p.offer[1][64:]), (2, newer))
        self.assertEqual(p.require_status()["locked_candidate"], 1)
        saved.unlink()
        with self.assertRaisesRegex(RuntimeError, "missing retained lock certificate"):
            self.open_peer(0)

    async def test_matching_cache_repairs_a_missing_lock_proof_after_timeout(self):
        p = self.p
        qc = self.quorum(0, 0, 1)
        p.remember(1, qc)
        p.step()
        p.advance(3)
        saved = p.lock_path(0, 1)
        saved.unlink()
        p = self.open_peer(0)
        self.assertEqual(p.locked, (0, 1))
        self.assertEqual(saved.read_bytes(), qc)

    async def test_only_a_durable_reservation_selects_a_retained_certificate(self):
        p = self.p
        old = self.quorum(0, 0, 1)
        p.remember(1, old)
        p.step()
        p.advance(1)
        other = self.quorum(1, 0, 2)
        p.remember(2, other)
        with patch.object(p, "command", side_effect=RuntimeError("stopped before reservation")):
            with self.assertRaisesRegex(RuntimeError, "before reservation"):
                p.cast(1, 2, other)
        self.assertTrue(p.lock_path(1, 2).exists())
        p.cache.unlink()
        p = self.open_peer(0)
        self.assertEqual(p.locked, (0, 1))
        self.assertEqual(p.valid, (0, 1, old))
        p.advance(4)
        p.propose_at = 0
        p.step()
        self.assertEqual((p.offer[0], p.offer[1][64:]), (1, old))
        p.lock_path(0, 1).write_bytes(other)
        with self.assertRaisesRegex(RuntimeError, "invalid retained lock certificate"):
            self.open_peer(0)

    async def test_recovered_lock_and_justified_switch(self):
        p = self.p
        p.cast(0, 2, b"")
        pv = self.quorum(0, 0, 1)
        p.remember(1, pv)
        p = self.open_peer(0)
        p.propose_at = 0
        p.step()  # saved QC takes priority over repeating a different prevote
        self.assertEqual(p.require_status()["locked_candidate"], 1)
        p = self.open_peer(0)
        self.assertIn(0, p.votes[1])
        p.advance(1)

        def offer(r, qc):
            sig = self.peers[r].sign(p.proposal(r, 2, qc))
            p.receive(self.packet(r, r, record(peer.PROPOSE, 2, sig + qc)), set())

        with self.assertRaises(peer.InvalidMessage):
            offer(1, pv)  # genuine certificate for the wrong proposed slot
        offer(1, b"")
        p.step()
        self.assertNotIn(0, p.votes[0])
        switch = self.quorum(1, 0, 2)
        p.advance(2)
        offer(2, switch)
        p.step()
        recovered = self.open_peer(0)
        self.assertEqual(recovered.votes[0][0], p.votes[0][0])
        self.assertEqual(recovered.require_status()["locked_candidate"], 1)
        saved = p.switch_path(2, 2)
        self.assertEqual(saved.read_bytes(), switch)
        p.cache.unlink()
        recovered = self.open_peer(0)
        self.assertEqual(recovered.votes[0][0], p.votes[0][0])
        self.assertEqual(recovered.valid, (1, 2, switch))
        self.assertEqual(recovered.locked, (0, 1))
        saved.write_bytes(pv)
        with self.assertRaisesRegex(RuntimeError, "invalid retained switch certificate"):
            self.open_peer(0)
        # A legacy home may have lost both the generic cache and the switch
        # proof. Timeout is still safe, signing a different target is not.
        saved.unlink()
        p.cache.unlink()
        missing = self.open_peer(0)
        self.assertTrue(missing.abstain)
        missing.step()
        self.assertNotIn(0, missing.votes[0])

    async def test_proposer_retries_its_switch_after_a_newer_unrelated_quorum(self):
        p = self.p
        first = self.quorum(0, 0, 1)
        p.remember(1, first)
        p.step()
        switch = self.quorum(1, 0, 2)
        newer = self.quorum(2, 0, 1)
        p.advance(4)
        p.remember(2, switch)
        p.cast(0, 2, switch)
        p.remember(1, newer)
        recovered = self.open_peer(0)
        self.assertEqual(recovered.valid, (2, 1, newer))
        self.assertEqual(recovered.votes[0][0], p.votes[0][0])
        recovered.propose_at = 0
        recovered.step()
        self.assertEqual((recovered.offer[0], recovered.offer[1][64:]), (2, switch))
        self.assertEqual(recovered.locked, (0, 1))

    async def test_reject_replaced_candidate_pair(self):
        a, b = (self.p.node / f"candidate-{i}.target" for i in (1, 2))
        one, two = a.read_bytes(), b.read_bytes()
        a.write_bytes(two)
        b.write_bytes(one)
        with self.assertRaisesRegex(RuntimeError, "series configuration mismatch"):
            self.open_peer(0)


if __name__ == "__main__":
    unittest.main()
