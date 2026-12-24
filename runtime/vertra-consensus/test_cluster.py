"""Fast four-process Vertra regression with synthetic, already admitted targets.

Build hcp-relay-keys in debug mode or set VERTRA_KEYS, then run this file
with Python 3. Only IPv4 loopback is used. This exercises signed transport,
the series signer and timing records. Lean admission is covered by --live.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
from select import select
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns, sleep
import unittest

from peer import CERT, HOST, MAX_EVENT, MAX_FRAME, MAX_LOG, PEERS, PHASES, qc_round, u64
from synthetic import target

HERE = Path(__file__).resolve().parent
KEYS = os.environ.get("VERTRA_KEYS", str(HERE.parent / "hcp-relay-keys/target/debug/hcp-relay-keys"))
PIN = bytes([17]) * 32
ACTIVE = (0, 1, 2)


def cleanup(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=4)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=4)


def keys(*args):
    subprocess.run([KEYS, *map(str, args)], check=True, timeout=10)


class PeerHarness(unittest.TestCase):
    """Shared loopback exercise for synthetic and Lean-admitted targets."""

    height = 1

    def bind_peers(self, root, pin, *, homes=None):
        self.pin = pin
        self.home = [root / str(i) for i in PEERS] if homes is None else homes
        self.running = {}
        self.sockets = []
        for home in self.home:
            home.mkdir(mode=0o700, exist_ok=True)
            sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.addCleanup(sock.close)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.bind((HOST, 0))
            self.sockets.append(sock)
        addresses = [dict(host=HOST, port=sock.getsockname()[1]) for sock in self.sockets]
        for home in self.home:
            (home / "endpoints.json").write_text(json.dumps(addresses))

    def guard(self, i):
        return self.home[i] / "guard"

    def trace(self, i):
        return self.home[i] / "events.jsonl"

    def current_pid(self, i):
        return self.running[i].pid

    def block(self, i, ids):
        path = self.home[i] / "node/blocked.json"
        staged = path.with_suffix(".tmp")
        staged.write_text(json.dumps(ids))
        staged.replace(path)

    def start(self, i, delays=None, *, slot=2, timeout=5, gather_ms=None,
              trace_precommits=False, trace_retries=False):
        self.assertNotIn(i, self.running)
        home, sock = self.home[i], self.sockets[i]
        cmd = [sys.executable, "-B", HERE / "peer.py", home / "node", self.guard(i),
               home / "registry", self.pin, str(i), str(self.height), home / "endpoints.json",
               "--events", self.trace(i), "--slot", str(slot)]
        if trace_precommits:
            cmd.append("--trace-precommits")
        if trace_retries:
            cmd.append("--trace-retries")
        if delays is None:
            cmd += ["--timeout", "1.25"]
        else:
            path = home / "delay.json"
            path.write_text(json.dumps(delays))
            cmd += ["--timeout", str(timeout), "--measure", "--delay-ms", path]
        if gather_ms is not None:
            cmd += ["--gather-ms", str(gather_ms)]
        fds = () if sock.fileno() < 0 else (sock.fileno(),)
        if fds:
            cmd += ["--fd", str(fds[0])]
        with (home / "log").open("ab") as out:
            p = subprocess.Popen(cmd, pass_fds=fds, stdout=out, stderr=subprocess.STDOUT,
                                 env=dict(os.environ, VERTRA_KEYS=KEYS))
        self.addCleanup(cleanup, p)
        self.running[i] = p
        # Closing the duplicate ensures no listener can queue a decision
        # while this validator is down. A restart binds its provisioned port.
        sock.close()

    def diagnostic(self, i):
        with (self.home[i] / "log").open("rb") as f:
            f.seek(max(0, os.fstat(f.fileno()).st_size - 2048))
            return f.read().decode(errors="replace")

    def check_running(self):
        for i, p in self.running.items():
            if p.poll() is not None:
                self.fail(f"peer {i} exited with {p.returncode}\n{self.diagnostic(i)}")

    def stop(self, i):
        self.check_running()
        p = self.running.pop(i)
        cleanup(p)
        self.assertEqual(p.returncode, 0, self.diagnostic(i))

    def events(self, i):
        path = self.trace(i)
        if not path.exists():
            return []
        with path.open("rb") as f:
            data = f.read(MAX_LOG + 1)
        self.assertLessEqual(len(data), MAX_LOG)
        # A concurrent append may be incomplete until the next poll.
        lines = data.split(b"\n")[:-1]
        self.assertTrue(all(len(line) + 1 <= MAX_EVENT for line in lines))
        rows = [json.loads(line) for line in lines]
        for row in rows:
            self.assertEqual((row["id"], row["height"]), (i, self.height))
            self.assertNotEqual(row["event"], "truncated")
        return rows

    def wait(self, ids, event, min_round=0, *, sender=None, phase=None):
        start = monotonic_ns()
        while True:
            self.check_running()
            if all(any(row["event"] == event and row["round"] >= min_round and
                       (sender is None or row.get("peer") == sender) and
                       (phase is None or phase in row["phases"]) and
                       row["pid"] == self.current_pid(i) for row in self.events(i)) for i in ids):
                return
            if monotonic_ns() - start > 30_000_000_000:
                self.fail(f"timed out waiting for {event}\n" +
                          "\n".join(self.diagnostic(i) for i in self.running))
            sleep(0.025)

    def decision(self, i):
        return self.home[i] / f"node/decision-{self.height}"

    def verify(self, i, prevoters=ACTIVE, precommitters=ACTIVE):
        node, dst = self.home[i] / "node", self.decision(i)
        [decision] = [row for row in self.events(i) if row["event"] == "decide"]
        self.assertEqual((dst / "slot").read_bytes(), b"2")
        self.assertEqual(decision["slot"], 2)
        self.assertGreater(decision["elapsed_ns"], 0)
        for phase, voters in zip(PHASES, (prevoters, precommitters)):
            path = dst / f"{phase}.qc"
            raw = path.read_bytes()
            self.assertEqual(qc_round(raw), decision["round"])
            self.assertEqual(tuple(raw[-195::65]), voters)
            keys("series-check", node / "roster", self.pin, 1, decision["round"],
                 phase, node / "candidate-2.target", path)
        return decision

    def prepare_locks(self):
        # Set up two actual locks through the Rust signer. Each quorum
        # reaches just one precommitter. Signer 3 then stays offline.
        def lock(owner, r, slot, voters):
            name = f"candidate-{slot}.target"
            shares = []
            for i in voters:
                home = self.home[i]
                share = home / f"{r}.prevote"
                keys("series-vote", home / "node", self.guard(i), r, "prevote",
                     home / "node" / name, "-", share)
                shares.append(share.read_bytes())
            home = self.home[owner]
            node = home / "node"
            proof = node / f"lock-1-{r}-{slot}.qc"
            proof.write_bytes(CERT + u64(r) + b"\x00" + b"".join(shares))
            keys("series-check", node / "roster", self.pin, 1, r, "prevote", node / name, proof)
            keys("series-vote", node, self.guard(owner), r, "precommit", node / name,
                 proof, home / f"{r}.precommit")
            return proof.read_bytes()

        old = lock(0, 0, 1, (0, 1, 2))
        recent = lock(1, 2, 2, (1, 2, 3))
        return old, recent

    def missed_proposer(self, *, rejoin=False):
        old, recent = self.prepare_locks()
        proofs = [sha256(old).hexdigest(), sha256(recent).hexdigest(), None]
        gather = 1500
        delays = [[0, 55, 60, 0], [65, 0, 55, 0], [60, 65, 0, 0]]
        for i in ACTIVE:
            home = self.home[i]
            keys("series-timeout", home / "node", home / "guard", 1, 2)
            self.block(i, [j for j in PEERS if j != i])
            # Stagger startup by entry acknowledgements, keeping every
            # local timeout identical. Only the peers drive their clocks.
            self.start(i, delays[i], slot=1, timeout=5, gather_ms=gather)
            self.wait([i], "enter", 3)
        self.wait(ACTIVE, "enter", 4)
        # Only 1 knows the newer QC. Open that link first. Without this
        # evidence, 0's saved lock and fallback both select slot 1, which
        # cannot get a third prevote from the validator locked on slot 2.
        self.block(0, [2, 3])
        self.block(1, [2, 3])
        self.wait([0], "accept", 4, sender=1, phase="valid")
        for i in ACTIVE:
            self.block(i, [3])
        self.wait(ACTIVE, "decide", 4)
        if rejoin:
            self.rejoin(4)
        for i in ACTIVE:
            self.stop(i)
            self.assertEqual(self.verify(i)["round"], 4)

        rows = {i: self.events(i) for i in ACTIVE}
        entries = []
        for i, expected in enumerate(((0, 1), (2, 2), (None, None))):
            events = rows[i]
            first, fresh = [e for e in events if e["event"] == "enter"]
            self.assertEqual((first["round"], first["leader"], fresh["round"], fresh["leader"]),
                             (3, 3, 4, 0))
            for e in (first, fresh):
                self.assertTrue(e["fresh"])
                self.assertEqual((e["locked_round"], e["locked_slot"]), expected)
                self.assertEqual((e["valid_round"], e["valid_slot"]), expected)
                self.assertEqual(e["valid_digest"], proofs[i])
            self.assertEqual([(e["event"], e["round"], e["slot"]) for e in events
                              if e["event"] in PHASES], [("prevote", 4, 2), ("precommit", 4, 2)])
            entries.append(fresh)
        [offer] = [e for events in rows.values() for e in events if e["event"] == "propose"]
        self.assertEqual((offer["id"], offer["round"], offer["slot"], offer["justification_round"]),
                         (0, 4, 2, 2))
        announced = entries[0]["gather_ns"]
        self.assertEqual(announced, gather * 1_000_000)
        self.assertGreaterEqual(offer["round_elapsed_ns"], announced)
        received = next(e for e in rows[0] if e["event"] == "accept" and e["peer"] == 1)
        self.assertEqual((received["round"], received["local_round"], received["valid_round"],
                          received["phases"], received["slots"]), (4, 4, 2, ["valid"], [2]))
        [sent] = [e for e in rows[1] if e["event"] == "send" and e["peer"] == 0
                  and e["frame"] == received["frame"]]
        self.assertEqual((sent["delay_ms"], sent["valid_round"]), (delays[1][0], 2))
        # Receipt need not imply the peer has applied a buffered frame.
        # Check the proof is usable before the gather interval expires.
        [applied] = [e for e in rows[0] if e["event"] == "summary" and e["peer"] == 1
                     and e["valid_digest"] == proofs[1]]
        self.assertEqual((applied["round"], applied["valid_round"], applied["slot"]), (4, 2, 2))
        self.assertLessEqual(received["round_elapsed_ns"], applied["round_elapsed_ns"])
        self.assertLess(applied["round_elapsed_ns"], announced)
        for e in (sent, received, applied):
            self.assertEqual(e["valid_digest"], offer["justification_digest"])
        node = self.home[0] / "node"
        self.assertEqual((node / "lock-1-0-1.qc").read_bytes(), old)
        self.assertEqual((node / "switch-1-4-2.qc").read_bytes(), recent)
        # Report the observed skew on this one host's wall clock. All
        # assertions about gathering use only the proposer's own clock.
        starts = [e["wall_ns"] for e in entries]
        skew = max(starts) - min(starts)
        self.assertGreater(skew, 0)
        print(f"Missed proposer 3. Entry skew {skew / 1e6:.1f} ms. Proposer 0 received "
              f"QC2 at {received['round_elapsed_ns'] / 1e6:.1f} ms, proposed slot 2 at "
              f"{offer['round_elapsed_ns'] / 1e6:.1f} ms. All three verified both QCs.", flush=True)
        reports = self.write_traces(PEERS if rejoin else ACTIVE)
        from entry import analyze
        result = analyze(reports, self.pin, 1, 4, 2, 1)
        self.assertEqual(result["justification_round"], 2)
        self.assertIn("evidence_margin_ns", result)
        (reports / "entry.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, sort_keys=True), flush=True)
        return reports, result

    def rejoin(self, r, *, timeout=5, gather_ms=None):
        # Explicitly close every missed turn at the returning signer.
        # The late peer must never propose in its old slot on startup.
        for i in PEERS:
            self.block(i, [])
        keys("series-timeout", self.home[3] / "node", self.guard(3), 1, r - 1)
        self.start(3, [0, 0, 0, 0], timeout=timeout, gather_ms=gather_ms)
        self.wait([3], "decide", r)
        self.stop(3)
        late = self.verify(3)
        self.assertEqual((late["via"], late["round"]), ("relay", r))
        self.assertFalse(any(e["event"] in PHASES for e in self.events(3)))

    def write_traces(self, ids, directory=None):
        path = os.environ.get("VERTRA_ENTRY_REPORTS")
        reports = directory or (Path(path) if path else self.home[0].parent / "entry-observations")
        self.assertTrue(reports.is_absolute())
        reports.mkdir(mode=0o700, parents=True)
        for i in ids:
            dest = reports / f"v{i}"
            dest.mkdir(mode=0o700)
            (dest / "events-1.jsonl").write_bytes((self.home[i] / "events.jsonl").read_bytes())
        return reports

    def heal_after_partition(self):
        """Reopen two fresh round-five peers and a third still at round three."""
        old, recent = self.prepare_locks()
        for i in ACTIVE:
            home = self.home[i]
            keys("series-timeout", home / "node", home / "guard", 1, 2)
            self.block(i, [j for j in PEERS if j != i])
            self.start(i, [0] * 4, slot=1, timeout=2, gather_ms=1500)
            self.wait([i], "enter", 3)
            if i == 0:
                self.stop(i)
        # Only the two isolated followers time out through rounds 3 and 4.
        # Stop each before proposer 1 can reserve a vote in the new turn.
        for i in (1, 2):
            self.wait([i], "enter", 5)
            self.stop(i)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        delays = [[0, 105, 110, 0], [110, 0, 105, 0], [120, 110, 0, 0]]
        for i in ACTIVE:
            # The bound charges the slowest observed work four times.
            # Leave room for concurrent local proof checking at each stage.
            self.start(i, delays[i], slot=1, timeout=10, gather_ms=2500)
            self.wait([i], "enter", 3 if i == 0 else 5)
        # The first signed report is not enough to skip round four. Open
        # the second link only after observing that high-water mark. Keep
        # 2 isolated from 1 so its report has no newer certificate attached.
        self.block(0, [2, 3])
        self.block(1, [2, 3])
        self.wait([0], "ahead", 3, sender=1)
        self.assertFalse(any(e["event"] == "catchup" for e in self.events(0)))
        self.block(0, [3])
        self.block(2, [1, 3])
        self.wait([0], "enter", 5)
        for i in (1, 2):
            self.block(i, [3])
        from heal import analyze
        return self.finish_after_partition(old, recent, analyze, "heal")

    def stair_after_partition(self):
        """Successive two-sender jumps using one retained high-water mark."""
        old, recent = self.prepare_locks()
        for i in ACTIVE:
            home = self.home[i]
            keys("series-timeout", home / "node", home / "guard", 1, 2)
            self.block(i, [j for j in PEERS if j != i])
            self.start(i, [0] * 4, slot=1, timeout=2, gather_ms=1500)
            self.wait([i], "enter", 3)
            if not i:
                self.stop(i)
        for i in (1, 2):
            self.wait([i], "enter", 3 + i)
            self.stop(i)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        # Signer 0 would propose in round four. Its gather timer leaves
        # 1 time to close that round without any offer or vote.
        delays = [[0, 105, 110, 0], [110, 0, 105, 0], [120, 110, 0, 0]]
        for i in ACTIVE:
            self.start(i, delays[i], slot=1, timeout=6 if i == 1 else 15,
                       gather_ms=2500 if i == 1 else 9000)
            self.wait([i], "enter", 3 + i)
        self.block(0, [1, 3])
        self.block(2, [1, 3])
        self.wait([0], "ahead", 3, sender=2)
        self.assertFalse(any(e["event"] == "catchup" for e in self.events(0)))
        # Isolate 2 again until both jumps have happened. Its original
        # signed report must still count after the intermediate entry.
        self.block(2, [0, 1, 3])
        self.block(0, [2, 3])
        self.block(1, [2, 3])
        self.wait([0], "enter", 4)
        self.wait([0], "summary", 4, sender=1)
        self.wait([1], "timeout", 4)
        self.wait([0], "enter", 5)
        node = self.home[0] / "node"
        status = json.loads(subprocess.check_output(
            [KEYS, "series-status", node, self.guard(0)], timeout=10))
        self.assertEqual((status["round"], status["step"], status["locked_round"],
                          status["locked_candidate"]), (4, "closed", 0, 1))
        self.assertEqual((node / "valid-1.qc").read_bytes(), b"\x02" + recent)
        self.assertFalse((node / "switch-1-5-2.qc").exists())
        for i in ACTIVE:
            self.block(i, [3])
        from stair import analyze
        return self.finish_after_partition(old, recent, analyze, "stair")

    def finish_after_partition(self, old, recent, analyze, name):
        """Require three locally assembled decisions before opening the late link."""
        self.wait(ACTIVE, "decide", 5)
        self.rejoin(5)
        for i in ACTIVE:
            self.stop(i)
            final = self.verify(i)
            self.assertEqual((final["round"], final["via"]), (5, "votes"))
            node = self.home[i] / "node"
            self.assertEqual((node / "lock-1-5-2.qc").read_bytes(),
                             (self.decision(i) / "prevote.qc").read_bytes())
        node = self.home[0] / "node"
        self.assertEqual((node / "lock-1-0-1.qc").read_bytes(), old)
        self.assertEqual((node / "switch-1-5-2.qc").read_bytes(), recent)
        self.assertEqual((self.home[1] / "node/lock-1-2-2.qc").read_bytes(), recent)
        reports = self.write_traces(PEERS)
        result = analyze(reports, self.pin, clock_error_ms=1, timer_drift_ms=2)
        (reports / f"{name}.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, sort_keys=True), flush=True)
        self.assertEqual(result["finish_status"], "within_deadline")
        if name == "stair":
            self.assertEqual(result["total_finish_status"], "within_deadline")
        return reports, result

    def shared_after_partition(self, reports, *, expired):
        """Stage three fresh cursors, then leave all live clocks to the peers."""
        old, recent = self.prepare_locks()
        timeout, gather = 9, 3500
        delays = [[0, 75, 80, 0], [80, 0, 75, 0], [85, 80, 0, 0]]
        final = 6 if expired else 5
        # Unlike the unequal-timer fixture, C has a verified QC2 in both
        # runs. It remains unlocked. This lets it justify an offer in six
        # even if it has already stopped accepting round-five traffic.
        (self.home[2] / "node/valid-1.qc").write_bytes(b"\x02" + recent)
        for i in ACTIVE:
            home = self.home[i]
            keys("series-timeout", home / "node", self.guard(i), 1, 2 + i)
            self.block(i, [j for j in PEERS if i != j])

        def launch(i):
            self.start(i, delays[i], slot=1, timeout=timeout, gather_ms=gather)
            self.wait([i], "enter", 3 + i)

        # Only stagger process launches. Check the actual entry intervals
        # from the captured clock readings, independently of these waits.
        def stagger(seconds):
            end = monotonic_ns() + int(seconds * 1e9)
            while (remaining := end - monotonic_ns()) > 0:
                self.check_running()
                sleep(min(0.05, remaining / 1e9))

        if expired:
            launch(2)
            stagger(0.45)
        launch(1)
        stagger(6.2)
        if not expired:
            launch(2)
        launch(0)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        # C reports five to both lower peers. Only B can buffer that far.
        # Once the first report arrives, isolate C until A has jumped twice.
        self.block(0, [1, 3])
        self.block(1, [0, 3])
        self.block(2, [3])
        self.wait([0], "ahead", 3, sender=2)
        self.wait([1], "accept", 5, sender=2, phase="valid")
        self.assertFalse(any(e["event"] == "catchup" for e in self.events(0)))
        self.block(2, [0, 1, 3])
        self.block(0, [2, 3])
        self.block(1, [2, 3])
        self.wait([0], "summary", 4, sender=1)
        self.wait([1], "timeout", 4)
        self.wait([0], "enter", 5)
        node = self.home[0] / "node"
        status = json.loads(subprocess.check_output(
            [KEYS, "series-status", node, self.guard(0)], timeout=10))
        self.assertEqual((status["round"], status["step"], status["locked_round"],
                          status["locked_candidate"]), (4, "closed", 0, 1))
        self.assertFalse((node / "switch-1-5-2.qc").exists())
        self.assertEqual((node / "valid-1.qc").read_bytes(), b"\x02" + recent)
        if expired:
            self.wait([2], "enter", 6)
            self.assertFalse(any(e["event"] in PHASES for i in ACTIVE for e in self.events(i)))
            # This extra loss is for recovery only. C has already timed
            # out. A misses B's late proposal, so A's own alarm still runs.
            # B and A buffer C's backed round-six proposal independently.
            self.block(0, [1, 3])
            self.block(1, [0, 3])
            self.block(2, [3])
            self.wait([0, 1], "accept", 6, sender=2, phase="propose")
            self.wait([1], "prevote", 5)
            # This isolated vote will never be in a certificate. An exact
            # signer retry recovers its bytes before the cursor advances.
            home = self.home[1]
            share = home / "5.prevote"
            keys("series-vote", home / "node", self.guard(1), 5, "prevote",
                 home / "node/candidate-2.target", "-", share)
            self.assertEqual(sha256(share.read_bytes()).hexdigest(),
                             next(e["ballot_digest"] for e in self.events(1)
                                  if e["event"] == "prevote" and e["round"] == 5))
            self.wait([0], "timeout", 5)
            self.wait([0], "enter", 6)
            self.assertFalse(any(self.decision(i).exists() for i in PEERS))
        for i in ACTIVE:
            self.block(i, [3])
        self.wait(ACTIVE, "decide", final)
        self.rejoin(final, timeout=timeout, gather_ms=gather)
        for i in ACTIVE:
            self.stop(i)
            decision = self.verify(i)
            self.assertEqual((decision["round"], decision["via"]), (final, "votes"))
            self.assertEqual((self.home[i] / f"node/lock-1-{final}-2.qc").read_bytes(),
                             (self.decision(i) / "prevote.qc").read_bytes())
        self.assertEqual((node / "lock-1-0-1.qc").read_bytes(), old)
        self.assertEqual((node / f"switch-1-{final}-2.qc").read_bytes(), recent)
        self.assertEqual((self.home[1] / "node/lock-1-2-2.qc").read_bytes(), recent)
        if reports is not None:
            return self.write_traces(PEERS, reports)

    def catchup_after_misses(self):
        """Two failed turns, a two-report jump and a lost precommit."""
        old, recent = self.prepare_locks()
        delays = [0, 0, 0, 0]
        for i in ACTIVE:
            home = self.home[i]
            keys("series-timeout", home / "node", home / "guard", 1, 2)
            self.block(i, [j for j in PEERS if i != j])
            self.start(i, delays, slot=1, timeout=4, gather_ms=1500)
            self.wait([i], "enter", 3)
            if i == 0:
                self.stop(0)
        # The scheduled proposers (3 then 0) are both offline. Let the
        # two running signers close each turn on their own local timers.
        self.wait([1, 2], "enter", 5)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        # Lose all outbound traffic from 0, while allowing it to see
        # incoming proposals and votes. Listeners take only whole signed
        # frames. Stop this process after the actual precommit reservation.
        endpoints = self.home[0] / "endpoints.json"
        original = endpoints.read_bytes()
        addresses = json.loads(original)
        gates = []
        for i in (1, 2):
            gate = socket.socket()
            self.addCleanup(gate.close)
            gate.bind((HOST, 0))
            gate.listen(32)
            addresses[i]["port"] = gate.getsockname()[1]
            gates.append(gate)
        endpoints.write_text(json.dumps(addresses))
        self.block(0, [2, 3])
        self.start(0, delays, slot=1, timeout=4, gather_ms=1500)
        self.wait([0], "enter", 3)
        self.block(1, [2, 3])
        self.wait([0], "ahead", 3, sender=1)
        self.assertFalse(any(e["event"] == "catchup" for e in self.events(0)))
        for i in ACTIVE:
            self.block(i, [3])
        self.wait([0], "precommit", 5)
        self.stop(0)
        for gate in gates:
            gate.close()
        endpoints.write_bytes(original)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))
        node = self.home[0] / "node"
        self.assertEqual((node / "lock-1-0-1.qc").read_bytes(), old)
        self.assertEqual((node / "switch-1-5-2.qc").read_bytes(), recent)
        backing = (node / "lock-1-5-2.qc").read_bytes()
        keys("series-check", node / "roster", self.pin, 1, 5, "prevote",
             node / "candidate-2.target", node / "lock-1-5-2.qc")
        # A restart must also tolerate loss of the replaceable cache.
        # The durable lock proof and switch proof stay in place.
        (node / "valid-1.qc").unlink()
        self.start(0, delays, slot=1, timeout=4, gather_ms=1500)
        self.wait(ACTIVE, "decide", 5)
        self.rejoin(5)
        for i in ACTIVE:
            self.stop(i)
            self.assertEqual(self.verify(i)["round"], 5)
        self.assertEqual((node / "lock-1-5-2.qc").read_bytes(), backing)
        self.assertEqual((node / "switch-1-5-2.qc").read_bytes(), recent)
        reports = self.write_traces(PEERS)
        from catchup import analyze
        result = analyze(reports, self.pin)
        (reports / "catchup.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, sort_keys=True), flush=True)
        return reports, result


class ClusterTest(PeerHarness):
    def setUp(self):
        self.new_synthetic_cluster()

    def new_synthetic_cluster(self):
        temp = TemporaryDirectory(prefix="vertra-peers-")
        self.addCleanup(temp.cleanup)
        self.bind_peers(Path(temp.name), PIN.hex())
        for i, home in enumerate(self.home):
            for name in ("node", "guard", "registry"):
                (home / name).mkdir(mode=0o700)
            keys("keygen", home / "node/seed", home / f"registry/{i}.pub")
        public = [(home / f"registry/{i}.pub").read_bytes() for i, home in enumerate(self.home)]
        for i, home in enumerate(self.home):
            node = home / "node"
            for j, key in enumerate(public):
                if j != i:
                    (home / f"registry/{j}.pub").write_bytes(key)
            (node / "roster").write_bytes(b"".join(public))
            for slot in (1, 2):
                (node / f"candidate-{slot}.target").write_bytes(target(PIN, slot))
            keys("series-init", node, i, PIN.hex(), node / "roster", home / "guard")
            self.block(i, [j for j in PEERS if i // 2 != j // 2])

    def test_partition_restart_and_late_decision(self):
        for i in PEERS:
            self.start(i)
        self.wait(PEERS, "enter", 1)
        self.stop(3)
        self.stop(0)
        self.start(0)
        self.wait([0], "enter", 1)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        heal = monotonic_ns()
        for i in ACTIVE:
            self.block(i, [3])
        self.wait(ACTIVE, "decide", 1)
        agreed = monotonic_ns()
        self.assertFalse(self.decision(3).exists())
        for i in PEERS:
            self.block(i, [])
        restart = monotonic_ns()
        self.start(3)
        self.wait([3], "decide", 1)
        learned = monotonic_ns()
        for i in PEERS:
            self.stop(i)

        decisions = [self.verify(i) for i in PEERS]
        self.assertTrue(any(decisions[i]["via"] == "votes" for i in ACTIVE))
        self.assertEqual(decisions[3]["via"], "relay")
        # A single observer times the two intervals. Each process measures
        # its own entry-to-decision duration, with no cross-clock subtraction.
        local = [round(d["round_elapsed_ns"] / 1e6, 1) if "round_elapsed_ns" in d else None
                 for d in decisions]
        print(f"Observer saw three decisions {(agreed-heal)/1e6:.1f} ms after healing, "
              f"late decision {(learned-restart)/1e6:.1f} ms after restart. "
              f"Local round durations in ID order (ms) {local}", flush=True)

    def test_two_misses_jump_and_restart_after_switch(self):
        self.catchup_after_misses()

    def test_heal_after_partition(self):
        self.heal_after_partition()

    def test_stair_after_partition(self):
        self.stair_after_partition()

    def test_shared_after_partition(self):
        path = os.environ.get("VERTRA_ENTRY_REPORTS")
        root = Path(path) if path else self.home[0].parent / "shared-observations"
        self.assertTrue(root.is_absolute())
        root.mkdir(mode=0o700, parents=True)
        first = self.home[0].parent
        self.shared_after_partition(root / "feasible", expired=False)
        # Use fresh keys and guards. Never rewind the first run's signer.
        self.new_synthetic_cluster()
        self.shared_after_partition(root / "expired", expired=True)
        from shared import analyze
        report = analyze(root, self.pin, clock_error_ms=1, timer_drift_ms=2)
        (root / "shared.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report, sort_keys=True), flush=True)
        self.assertTrue(report["expired"]["expiry_forced"])
        from entry_journal import audit, capture
        for name, active in (("feasible", first), ("expired", self.home[0].parent)):
            timing = report[name]
            self.assertEqual(timing["finish_status"], "within_deadline")
            self.assertEqual(timing["total_finish_status"], "within_deadline")
            if getattr(self, "lean_replay", False):
                audit(active, root / name, timing, funded=False)
            else:
                with TemporaryDirectory() as tmp:
                    capture(active, Path(tmp), timing, funded=False)
        self.assertTrue(report["expired"]["timeout_before_earliest_offer"])

    def test_missed_proposer_gathers_newer_lock(self):
        self.missed_proposer()

    def test_delayed_links_recover_a_precommit_before_reordered_delivery(self):
        # The proposer reaches 0 and 2 on different schedules. Rotating the
        # two connected voters makes the interruption independent of a race
        # between a local kill and the next packet arriving.
        delays = [[0, 95, 0, 0], [310, 0, 580, 0], [0, 40, 0, 65], [0, 0, 25, 0]]
        for i in PEERS:
            self.start(i, delays[i])
        self.wait(PEERS, "enter", 1)
        self.wait([1], "accept", 1, sender=0, phase="prevote")
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))
        self.stop(3)

        # Retain 0's prevote at 1, but isolate 0 before 2 can prevote.
        # Only 1 sees three prevotes. No one can get 0's precommit yet.
        self.block(0, [1, 2, 3])
        self.block(2, [0, 3])
        self.block(1, [3])
        self.wait([1], "precommit", 1)
        self.stop(1)
        home = self.home[1]
        status = json.loads(subprocess.check_output(
            [KEYS, "series-status", home / "node", home / "guard"], timeout=10))
        r = status["round"]
        self.assertEqual((status["step"], status["locked_round"], status["locked_candidate"]),
                         ("precommit", r, 2))
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        self.start(1, delays[1])
        restarted = self.running[1].pid
        self.wait([1], "precommit", r)
        self.wait([1], "accept", r, sender=2, phase="precommit")
        self.assertFalse(self.decision(1).exists())
        self.block(0, [2, 3])
        self.wait(ACTIVE, "decide", r)
        for i in ACTIVE:
            self.stop(i)
            self.assertEqual(self.verify(i)["round"], r)

        rows = {i: self.events(i) for i in ACTIVE}
        contexts = [e for events in rows.values() for e in events if e["event"] == "context"]
        self.assertEqual(len(contexts), 4)
        self.assertEqual(len({e["scope"] for e in contexts}), 1)
        self.assertTrue(all(e["committee"] == PIN.hex() for e in contexts))
        sends = {}
        samples = set()
        for i, events in rows.items():
            for e in events:
                if e["event"] == "send" and e["round"] == r:
                    self.assertEqual(e["delay_ms"], delays[i][e["peer"]])
                    sends.setdefault((i, e["peer"], e["frame"]), e)
        for i, events in rows.items():
            for e in events:
                if e["event"] != "accept" or e["round"] != r or e["peer"] not in ACTIVE:
                    continue
                src = e["peer"]
                sent = sends[src, i, e["frame"]]
                self.assertEqual(len(bytes.fromhex(e["frame"])), 32)
                self.assertEqual((e["phases"], e["slots"]), (sent["phases"], sent["slots"]))
                self.assertEqual(e["slots"], [2] * len(e["phases"]))
                self.assertGreaterEqual(e["verify_ns"], 0)
                samples.update((src, i, phase) for phase in e["phases"])
        for spoke in (0, 2):
            self.assertIn((1, spoke, "propose"), samples)
            for phase in PHASES:
                self.assertIn((1, spoke, phase), samples)
                self.assertIn((spoke, 1, phase), samples)

        # Compare only one process's event order. Its first outward attempt
        # to 0 preceded the one to 2, yet 2's precommit was accepted first.
        post = [e for e in rows[1] if e["pid"] == restarted and e["round"] == r
                and "precommit" in e.get("phases", [])]
        for event, order in [("send", [0, 2]), ("accept", [2, 0])]:
            self.assertEqual([e["peer"] for e in post if e["event"] == event][:2], order)
        print(f"Reopened round {r} lock. Matched signed proposal and both voting phases "
              "on the active links despite reordered delivery.", flush=True)

    def test_heal_during_conflicting_retransmission_and_lock_change(self):
        # Only 0's two outgoing links pass through these test listeners. They
        # can lose or deliver whole TCP frames, never sign or change a ballot.
        endpoints = self.home[0] / "endpoints.json"
        addresses = json.loads(endpoints.read_text())
        gates, destinations = {}, {}
        for i in (1, 2):
            gate = gates[i] = socket.socket()
            self.addCleanup(gate.close)
            gate.bind((HOST, 0))
            gate.listen(32)
            gate.settimeout(3)
            destinations[i] = (HOST, addresses[i]["port"])
            addresses[i]["port"] = gate.getsockname()[1]
        endpoints.write_text(json.dumps(addresses))

        def deliver(i, phase):
            self.wait([0], "send", sender=i, phase=phase)
            sent = next(e for e in self.events(0) if e["event"] == "send" and
                        e["peer"] == i and phase in e["phases"])
            self.assertEqual(sent["round"], 0)
            self.assertEqual(sent["slots"], [1] * len(sent["phases"]))
            # Drop any queued heartbeat or older partial snapshot. Each
            # invocation consumes a separate connection from proposer 0.
            for _ in range(32):
                self.check_running()
                conn, _ = gates[i].accept()
                with conn, conn.makefile("rb") as stream:
                    conn.settimeout(2)
                    packet = stream.read(MAX_FRAME + 5)
                self.assertLessEqual(len(packet), MAX_FRAME + 4)
                self.assertEqual(int.from_bytes(packet[:4], "big"), len(packet) - 4)
                if sha256(packet[4:]).hexdigest() == sent["frame"]:
                    with socket.create_connection(destinations[i], timeout=2) as dest:
                        dest.sendall(packet)
                    return packet[4:]
            self.fail("proposer did not retransmit the expected snapshot")

        def status(i):
            home = self.home[i]
            return json.loads(subprocess.check_output(
                [KEYS, "series-status", home / "node", home / "guard"], timeout=10))

        def proof(i, r, slot, signers):
            node = self.home[i] / "node"
            path = node / f"lock-1-{r}-{slot}.qc"
            keys("series-check", node / "roster", PIN.hex(), 1, r,
                 "prevote", node / f"candidate-{slot}.target", path)
            data = path.read_bytes()
            self.assertEqual(tuple(data[-195::65]), signers)
            return data

        # 0 sees three prevotes for slot 1. Withhold its QC from 1 and 2.
        # The long local timeout keeps 0 in round 0 across the partition.
        for i, blocked in enumerate(([3], [2, 3], [1, 3], [0, 1, 2])):
            self.block(i, blocked)
            self.start(i, [0] * 4, slot=1 if i == 0 else 2, timeout=45 if i == 0 else 7)
        for i in (1, 2):
            deliver(i, "propose")
        self.wait([0], "precommit")
        first = status(0)
        self.assertEqual((first["step"], first["locked_round"], first["locked_candidate"]),
                         ("precommit", 0, 1))
        earlier = proof(0, 0, 1, (0, 1, 2))
        for i in (0, 1, 2):
            self.block(i, [j for j in PEERS if j != i])
        self.wait([1, 2, 3], "enter", 1)

        # Rotate the live links after 1 receives 2's prevote. Without 2's
        # precommit, a decision now requires 0 to reserve a newer lock.
        self.block(1, [0, 3])
        self.block(2, [0, 3])
        self.wait([1], "accept", 1, sender=2, phase="prevote")
        self.block(2, [0, 1, 3])
        self.block(1, [2, 3])
        self.block(0, [2, 3])
        stale = deliver(1, "precommit")
        self.assertIn(earlier, stale)
        msg, sig = self.home[1] / "stale.msg", self.home[1] / "stale.sig"
        msg.write_bytes(stale[:-64])
        sig.write_bytes(stale[-64:])
        keys("verify", self.home[1] / "registry/0.pub", msg, sig)

        self.block(1, [2])
        self.block(3, [0, 2])
        self.wait([1, 3], "precommit", 1)
        self.wait([0], "accept", 1, sender=1, phase="precommit")
        newer = proof(1, 1, 2, (1, 2, 3))
        locked = status(1)
        self.assertEqual((locked["step"], locked["locked_round"], locked["locked_candidate"]),
                         ("precommit", 1, 2))
        # Discard everything queued before observing the new lock, then
        # forward two new copies from the old proposer's real retry loop.
        for _ in range(64):
            if not select([gates[1]], [], [], 0)[0]:
                break
            gates[1].accept()[0].close()
        else:
            self.fail("stale backlog did not drain")
        for _ in range(2):
            self.assertEqual(deliver(1, "precommit"), stale)
        self.assertEqual(status(0), first)
        self.assertEqual(status(1), locked)
        self.assertEqual(proof(1, 1, 2, (1, 2, 3)), newer)
        self.assertFalse(any(self.decision(i).exists() for i in PEERS))

        # A second later-round sender lets 0 enter round 1. The same-round
        # slot-2 prevote QC suffices for a precommit without a new prevote.
        self.block(0, [2])
        self.block(3, [2])
        self.wait([0, 1, 3], "decide", 1)
        for i in PEERS:
            self.block(i, [])
        self.wait([2], "decide", 1)
        for i in PEERS:
            self.stop(i)
            self.assertEqual(self.verify(i, (1, 2, 3), (0, 1, 3))["round"], 1)
        final = status(0)
        self.assertEqual((final["step"], final["locked_round"], final["locked_candidate"]),
                         ("precommit", 1, 2))
        self.assertEqual(proof(0, 0, 1, (0, 1, 2)), earlier)
        self.assertEqual(proof(0, 1, 2, (1, 2, 3)), newer)
        self.assertEqual((self.home[0] / "node/valid-1.qc").read_bytes(), b"\x02" + newer)
        self.assertEqual([(e["event"], e["round"], e["slot"]) for e in self.events(0)
                          if e["event"] in PHASES],
                         [("prevote", 0, 1), ("precommit", 0, 1), ("precommit", 1, 2)])
        print("Stale slot-1 retransmissions left the round-1 lock intact. "
              "Proposer 0 retained both lock proofs and all four verified slot 2.", flush=True)


if __name__ == "__main__":
    if "--lean-replay" in sys.argv:
        sys.argv.remove("--lean-replay")
        ClusterTest.lean_replay = True
    unittest.main()
