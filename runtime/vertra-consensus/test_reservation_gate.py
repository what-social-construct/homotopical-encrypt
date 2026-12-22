"""Interrupt a real local peer after signing. Only station intake and Lean are mocked."""

import asyncio
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import fcntl
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import DEFAULT, patch

import peer
import stale
import station
from dispatch import Payment
from synthetic import PIN, admit_second_height, first_height


class ReservationGate(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = self.stack.enter_context(stale._workspace())
        binary = Path(peer.__file__).resolve().parents[1] / "hcp-relay-keys/target/debug/hcp-relay-keys"
        self.stack.enter_context(patch.dict(os.environ, VERTRA_KEYS=os.getenv("VERTRA_KEYS", str(binary))))
        self.stack.enter_context(patch.object(peer.Peer, "log"))
        self.home = self.root / "v3"
        self.events = self.home / "events-2.jsonl"
        self.control, self.gate = map(self.stack.enter_context, socket.socketpair())
        self.control.settimeout(10)

    def args(self, i=3):
        home = self.root / f"v{i}"
        return SimpleNamespace(home=home, id=i, node=home / "node", guard=self.root / f"guard-{i}",
            registry=home / "registry", height=2, parent="ab" * 32, pin=PIN.hex(), committee=PIN.hex(),
            endpoints=home / "trust/peers.json", events=home / "events-2.jsonl", measure=True, slot=1,
            timeout=30, gather_ms=0, allow_remote=False, delay_ms=None, export=False, fd=None, peer_fd=None)

    def rows(self):
        return [json.loads(s) for s in self.events.read_text().splitlines()]

    def test_staged_local_boundary(self):
        with patch.object(station, "configured") as configured:
            for change in (dict(id=0), dict(height=1), dict(slot=2), dict(allow_remote=True),
                           dict(measure=False), dict(peer_fd=None), dict(reservation_fd=1)):
                args = self.args()
                args.reservation_fd, args.peer_fd = self.gate.fileno(), self.control.fileno()
                vars(args).update(change)
                with self.subTest(change=change), self.assertRaises(ValueError):
                    station.run(args, before_vote=lambda _: None)
            args.reservation_fd = self.gate.fileno()
            with self.assertRaisesRegex(ValueError, "staged station"):
                station.run(args)
            configured.assert_not_called()

    def test_later_round_keeps_the_interruption_trace_without_passing_the_exercise(self):
        with patch.dict(os.environ, VERTRA_ZK=os.getenv("VERTRA_ZK", "vertra-zk")):
            import follow
        self.home.mkdir()
        output = self.root / "reports"
        (output / "v3").mkdir(parents=True)
        raw = b'{"event":"enter","round":1}\n'
        (self.home / "interrupted-2.jsonl").write_bytes(raw)
        result = {"round": "2"}
        with patch.object(follow.routed, "report") as report, self.assertRaisesRegex(
                ValueError, "decided in round 2"):
            follow.record_successor(self.root, output, PIN.hex(), "ab" * 32, result)
        report.assert_called_once_with(self.root, output, PIN.hex(), 2, "ab" * 32, result)
        self.assertEqual((output / "v3/interrupted-2.jsonl").read_bytes(), raw)
        self.assertFalse((output / "resend.json").exists())

    def test_controller_eof_cannot_release_a_vote(self):
        first_height(self.root)
        admit_second_height(self.root)
        args = self.args()
        args.fd, args.reservation_fd = self.control.fileno(), self.gate.detach()
        work = self.home / "eof"
        work.mkdir()
        voter = peer.Peer(args, work)
        voter.advance(1)
        self.control.shutdown(socket.SHUT_WR)
        with self.assertRaisesRegex(RuntimeError, "controller"):
            voter.cast(0, 1, b"")
        self.assertEqual(len(self.control.recv(66)), 65)
        self.assertFalse(voter.votes[0])
        self.assertEqual(voter.require_status()["step"], "prevote")
        self.assertNotIn("prevote", [row["event"] for row in self.rows()])

    def test_one_recipient_then_exact_retry_does_not_add_a_third_voter(self):
        first_height(self.root)
        admit_second_height(self.root)
        listeners = [self.stack.enter_context(socket.socket()) for _ in peer.PEERS]
        for sock in listeners:
            sock.bind((peer.HOST, 0))
            sock.listen()
            sock.settimeout(5)
        ports = json.dumps([s.getsockname()[1] for s in listeners])

        def voter(i, name, **staged):
            args = self.args(i)
            args.endpoints.write_text(ports)
            vars(args).update(staged)
            work = args.home / name
            work.mkdir()
            return peer.Peer(args, work)

        one = voter(1, "one", trace_retries=True)
        two = voter(2, "two")
        with listeners[3].dup() as binding:
            three = voter(3, "three", fd=binding.detach(), reservation_fd=self.gate.detach(), after_one=True)
        for p in (one, two, three):
            p.advance(1)
        one.step()
        (self.home / "node/blocked.json").write_text("[0,2]")
        three.receive(one.snapshot(), set())

        def controller():
            share = self.control.recv(65, socket.MSG_WAITALL)
            self.control.shutdown(socket.SHUT_WR)
            return share

        # An EOF after the permitted send cannot start a background retry.
        with ThreadPoolExecutor(1) as pool:
            job = pool.submit(controller)
            with self.assertRaisesRegex(RuntimeError, "controller"):
                asyncio.get_event_loop().run_until_complete(three.run(asyncio.Event()))
            share = job.result()
        with listeners[1].accept()[0] as link:
            link.settimeout(5)
            size = int.from_bytes(link.recv(4, socket.MSG_WAITALL), "big")
            frame = link.recv(size, socket.MSG_WAITALL)
            self.assertEqual(link.recv(1), b"")
        for listener in listeners[:3]:
            listener.setblocking(False)
            with self.assertRaises(BlockingIOError):
                listener.accept()
        one.receive(frame, set())
        before = dict(one.votes[0])
        self.assertEqual(sorted(before), [1, 3])
        self.assertEqual(before[3], (1, share))
        reopened = voter(3, "retry")
        recovered = reopened.snapshot()
        self.assertEqual(recovered, frame)
        one.receive(recovered, set())
        one.receive(recovered, set())
        self.assertEqual(before, one.votes[0])
        self.assertIsNone(one.quorum(0, 1))
        two.receive(recovered, set())
        self.assertEqual(two.votes[0], {3: (1, share)})
        self.assertIsNone(two.quorum(0, 1))
        events = list(map(json.loads, one.events.read_text().splitlines()))
        duplicate, = [e for e in events if e["event"] == "duplicate_prevote"]
        self.assertTrue(duplicate["unchanged"])
        self.assertEqual(duplicate["voters"], [1, 3])
        self.assertEqual(duplicate["frame"], peer.digest(frame).hex())

        # A locally cached share alone does not establish an earlier
        # receipt of the same signed frame on this link.
        other = voter(1, "other", events=self.root / "other.jsonl", trace_retries=True)
        self.assertEqual(other.round, 1)
        other.apply_update(3, {peer.PREVOTE: (1, share)})
        other.receive(recovered, set())
        self.assertNotIn("duplicate_prevote", other.events.read_text())
        other.receive(recovered, set())
        self.assertEqual(other.events.read_text().count("duplicate_prevote"), 1)

        # Other retry observers must not record the handoff diagnostic.
        unrelated = voter(0, "ordinary", trace_retries=True)
        unrelated.advance(1)
        unrelated.receive(recovered, set())
        unrelated.receive(recovered, set())
        self.assertNotIn("duplicate_prevote", unrelated.events.read_text())
        two.receive(one.snapshot(), set())
        two.step()
        second = two.snapshot()
        one.receive(second, set())
        one.receive(second, set())
        self.assertEqual(one.events.read_text().count("duplicate_prevote"), 1)

    def test_kill_releases_station_and_restart_recovers_identical_share(self):
        first_height(self.root)
        admit_second_height(self.root)
        listeners = [self.stack.enter_context(socket.socket()) for _ in peer.PEERS]
        for sock in listeners:
            sock.bind((peer.HOST, 0))
        listeners[3].listen()
        args = self.args()
        args.endpoints.write_text(json.dumps([s.getsockname()[1] for s in listeners]))
        # Queue a real report and signed proposal. The two
        # independent reports bring voter 3 from zero into round one.
        for i in (2, 1):
            work = self.root / f"sender-{i}"
            work.mkdir()
            sender = peer.Peer(self.args(i), work)
            sender.advance(1)
            sender.step()
            frame = sender.snapshot()
            with socket.create_connection(listeners[3].getsockname(), timeout=3) as out:
                out.sendall(len(frame).to_bytes(4, "big") + frame)

        mocks = self.stack.enter_context(patch.multiple(station, configured=DEFAULT, sources=DEFAULT,
            Thread=DEFAULT, Validator=DEFAULT, obtain=DEFAULT))
        mocks["obtain"].return_value = Payment(3, 10, 20, {})
        worker = mocks["Validator"].return_value.__enter__.return_value
        worker.command.return_value = f"ready height=2 first={'34' * 32} second={'56' * 32}"
        children = []

        def launch(*cmd, **kwargs):
            child = subprocess.Popen(*cmd, **kwargs)
            children.append(child)
            return child

        args.peer_fd, args.reservation_fd = listeners[3].dup().detach(), self.gate.detach()
        with patch.object(station, "subprocess", SimpleNamespace(Popen=launch)), ThreadPoolExecutor(1) as pool:
            job = pool.submit(station.run, args, before_vote=lambda _: None)
            try:
                share = self.control.recv(65, socket.MSG_WAITALL)
                self.assertEqual(len(share), 65)
                self.assertEqual([p.pid for p in children], [self.rows()[0]["pid"]])
                self.assertFalse(any(e["event"] == "prevote" or "prevote" in e.get("phases", [])
                                     for e in self.rows() if e["event"] != "accept"))
            finally:
                if children and children[0].poll() is None:
                    self.control.sendall(b"K")
                else:
                    self.control.close()
            job.result(timeout=15)
        self.assertEqual(children[0].returncode, -signal.SIGKILL)
        self.assertEqual(self.control.recv(1), b"")
        self.assertFalse((self.home / "receipt-2.json").exists())
        self.assertEqual([c.args[0] for c in worker.command.call_args_list], ["admit-at"])
        with (self.home / "station.lock").open("ab") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with patch.dict(os.environ, VERTRA_ZK=os.getenv("VERTRA_ZK", "vertra-zk")):
            from resend import first_frame, refused
        guard = self.root / "guard-3"
        before = stale._files(self.root)
        refused(self.home / "node", guard, self.home / "competing.share")
        self.assertEqual(stale._files(self.root), before)
        work = self.home / "restarted"
        work.mkdir()
        reopened = peer.Peer(self.args(), work)
        self.assertEqual(reopened.votes[0][3], (1, share))
        self.assertEqual(first_frame(self.home, PIN.hex(), share), peer.digest(reopened.snapshot()).hex())
        changed = share[:-1] + bytes([share[-1] ^ 1])
        with self.assertRaisesRegex(ValueError, "verify failed"):
            first_frame(self.home, PIN.hex(), changed)
        self.assertFalse(self.rows()[-2]["fresh"])
        self.assertEqual(self.rows()[-1]["ballot_digest"], peer.digest(share).hex())


if __name__ == "__main__":
    unittest.main()
