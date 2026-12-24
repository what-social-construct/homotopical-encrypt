"""One unit-weight consensus peer at one height.

Each TCP connection carries one bounded, signed status update. There is no
trusted coordinator. Every peer runs its own timers, collects shares and
verifies certificates. The separate series signer owns the durable lock and
checks every vote against its two previously admitted targets. TCP carries
public bytes. This development transport does not hide peers or payloads.
Provision four ports or four IPv4 host/port objects in validator ID order.
Use local monotonic readings for intervals. Comparing wall clock samples
across hosts requires separate clock error bounds.
"""

import argparse
import asyncio
from functools import lru_cache
from hashlib import sha256
from ipaddress import IPv4Address
import json
import os
from pathlib import Path
from select import select
import signal
import socket
import stat
import struct
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic, monotonic_ns, time_ns

HOST = "127.0.0.1"
MAX_FRAME = 1536
MAX_EVENT = 640
MAX_LOG = 1024 * 1024
MAX_LINK_EVENTS = 4096
IO_TIMEOUT = 0.75
PEERS = range(4)
PHASES = ("prevote", "precommit")
ROUND = b"VERTRA_ROUND_V1"
CERT = b"VERTRA_QC_V1"
PROPOSAL = b"VERTRA_PROPOSAL_V1"
PEER = b"VERTRA_PEER_V1"
# Local peers emit exactly three shares per quorum in increasing ID order.
QC_SIZE = len(CERT) + 9 + 3 * 65
PROPOSE, PREVOTE, VALID, PRECOMMIT, DECIDE = range(5)
RECORD_NAMES = ("propose", "prevote", "valid", "precommit", "decide")


class InvalidMessage(ValueError):
    """Untrusted input. The event loop can discard this entire frame."""


def require(ok):
    if not ok:
        raise InvalidMessage("invalid peer message")


def u64(n):
    return n.to_bytes(8, "big")


def digest(data):
    return sha256(data).digest()


def clock_sample():
    """Bracket one wall reading with local ticks, retrying a long scheduling gap."""
    best = None
    for _ in range(3):
        before = monotonic_ns()
        wall = time_ns()
        after = monotonic_ns()
        width = after - before
        if best is None or width < best[0]:
            best = width, (before + after) // 2, wall
        if width <= 100_000:
            break
    # Keep actual wall readings. The observer still checks the declared
    # error bound and can reject a clock step or a poorly timed sample.
    return best[1:]


def proposal_scope(pin, height, roster, targets):
    return (PEER + bytes.fromhex(pin) + digest(roster) + u64(height)
            + digest(targets[1]) + digest(targets[2]))


def qc_round(qc):
    require(len(qc) == QC_SIZE and qc.startswith(CERT))
    return int.from_bytes(qc[len(CERT):len(CERT) + 8], "big")


def gather_ns(timeout, requested_ms):
    """Time from local entry to the earliest proposal, inside the phase timeout."""
    if not 0.2 <= timeout <= 120:
        raise ValueError("expected a phase timeout of 0.2..120 seconds")
    if requested_ms is None:
        return min(250_000_000, round(timeout * 200_000_000))
    if type(requested_ms) is not int or not 0 <= requested_ms * 1_000_000 < round(timeout * 1e9):
        raise ValueError("gather-ms must be nonnegative and shorter than the phase timeout")
    return requested_ms * 1_000_000


def precommit_window(args):
    """Only the staged local driver can budget a second full admission.

    A lock has its own wait in this exercise. Ordinary peers use their
    configured timeout for every phase, including after a precommit.
    """
    if not getattr(args, "staged_precommit", False):
        return args.timeout
    if (args.allow_remote or not args.measure or not args.trace_precommits
            or args.height != 2 or args.fd is None):
        raise ValueError("expected a staged local precommit peer")
    return 600


def bounded(path, limit):
    with path.open("rb") as f:
        data = f.read(limit + 1)
    require(len(data) <= limit)
    return data


def write_synced(path, data):
    with path.open("xb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def endpoints(path, allow_remote=False):
    """Only provisioned numeric addresses. No DNS or peer-supplied redirects."""
    def entry(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs) or set(obj) != {"host", "port"}:
            raise ValueError("each endpoint requires exactly one host and one port")
        return obj

    rows = json.loads(bounded(path, 1024), object_pairs_hook=entry)
    if not isinstance(rows, list) or len(rows) != len(PEERS):
        raise ValueError("expected four endpoints in validator ID order")
    if all(type(p) is int for p in rows):
        rows = [{"host": HOST, "port": p} for p in rows]
    result = []
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row["host"], str):
            raise ValueError("expected four ports or four IPv4 endpoints")
        host, port = IPv4Address(row["host"]), row["port"]
        if (str(host) != row["host"] or not host.packed[0] or
                host.is_multicast or host.is_reserved):
            raise ValueError("expected an explicit unicast IPv4 address")
        if not allow_remote and not host.is_loopback:
            raise ValueError("non-loopback endpoints require --allow-remote")
        if type(port) is not int or not 1 <= port <= 65535:
            raise ValueError("expected a port in 1..65535")
        result.append((str(host), port))
    if len(set(result)) != len(PEERS):
        raise ValueError("expected distinct host/port pairs")
    return result


def delays(path):
    """Optional local experiment, one outbound delay in ms per destination."""
    if path is None:
        return [0] * len(PEERS)
    values = json.loads(bounded(path, 256))
    if not (isinstance(values, list) and len(values) == len(PEERS) and
            all(type(n) is int and 0 <= n <= 60000 for n in values)):
        raise ValueError("expected four integer delays in 0..60000 ms")
    return values


def listen(endpoint, fd):
    if fd is None:
        server = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        server.bind(endpoint)
    else:
        server = socket.socket(fileno=fd)
        require(server.family == socket.AF_INET and server.getsockname() == endpoint)
    server.listen(16)
    server.setblocking(False)
    return server


def check_reservation_gate(args, fd, listener):
    """Only the staged loopback exercise may inherit this private socket pair."""
    if (args.allow_remote or not args.measure or (args.id, args.height, args.slot) != (3, 2, 1)
            or listener is None or fd <= 2 or fd == listener):
        raise ValueError("expected staged local height-two voter 3")
    with socket.socket(fileno=os.dup(fd)) as channel:
        if (channel.family != socket.AF_UNIX or channel.type != socket.SOCK_STREAM
                or channel.getsockname() or channel.getpeername()):
            raise ValueError("expected an unnamed local socket pair")


class Peer:
    def __init__(self, args, work):
        self.started_ns = monotonic_ns()
        self.entered = None
        self.events = getattr(args, "events", None)
        self.gather_ns = gather_ns(args.timeout, getattr(args, "gather_ms", None))
        self.precommit_window = precommit_window(args)
        delay_path = getattr(args, "delay_ms", None)
        self.delay_ms = delays(delay_path)
        self.measure = getattr(args, "measure", False) or delay_path is not None
        self.observed = set()
        # Bounded supplementary observations. Never count them as accepted links.
        self.samples_left = (16 if self.measure and getattr(args, "trace_retries", False)
                             and not getattr(args, "allow_remote", False) else 0)
        self.trace_precommits = (self.measure and getattr(args, "trace_precommits", False)
                                  and not getattr(args, "allow_remote", False))
        self.args, self.work = args, work
        self.node, self.guard, self.id = args.node, args.guard, args.id
        self.keys = os.environ.get("VERTRA_KEYS", "hcp-relay-keys")
        self.endpoints = endpoints(args.endpoints, getattr(args, "allow_remote", False))
        self.reservation_fd = getattr(args, "reservation_fd", None)
        self.after_one = getattr(args, "after_one", False)
        if self.after_one and self.reservation_fd is None:
            raise ValueError("missing staged delivery controller")
        if self.reservation_fd is not None:
            check_reservation_gate(args, self.reservation_fd, args.fd)
        require(len(args.pin) == 64 and bytes.fromhex(args.pin).hex() == args.pin)
        # Snapshot public inputs once. Never use a path or key supplied by a remote.
        roster = bounded(self.node / "roster", 128)
        require(len(roster) == 128)
        for i in PEERS:
            key = bounded(args.registry / f"{i}.pub", 32)
            require(key == roster[32 * i:32 * i + 32])
            (work / f"{i}.pub").write_bytes(key)
        (work / "roster").write_bytes(roster)
        self.targets = {}
        for slot in (1, 2):
            data = bounded(self.node / f"candidate-{slot}.target", 4096)
            self.targets[slot] = data
            self.target(slot).write_bytes(data)
        require(self.targets[1] != self.targets[2])
        self.scope = proposal_scope(args.pin, args.height, roster, self.targets)
        self.inbox = asyncio.Queue(maxsize=32)
        self.clients = set()
        self.outgoing = {}
        self.pending = {}
        self.progress = {}
        self.early = {}
        self.valid = None
        self.cache = self.node / f"valid-{args.height}.qc"
        self.destination = self.node / f"decision-{args.height}"
        self.decision = None
        self.last_body = self.frame = None
        self.broadcast_at = 0.0
        status = self.require_status()
        if self.reservation_fd is not None and (
                status["step"] != "idle" or self.cache.exists() or self.destination.exists()):
            raise RuntimeError("expected fresh signer before reservation test")
        self.round = (status["round"] or 0) + (status["step"] == "closed")
        self.verify(self.id, self.scope, self.sign(self.scope))
        if self.cache.exists():
            saved = bounded(self.cache, QC_SIZE + 1)
            require(len(saved) == QC_SIZE + 1)
            self.remember(saved[0], saved[1:], persist=False)
        if self.destination.exists():
            slot = int(bounded(self.destination / "slot", 1))
            pv, pc = [bounded(self.destination / f"{p}.qc", QC_SIZE) for p in PHASES]
            self.decision = (qc_round(pv), slot, pv, pc)
            self.check_qc(slot, self.decision[0], 0, pv)
            self.check_qc(slot, self.decision[0], 1, pc)
            self.round = self.decision[0]
        if self.measure:
            extra = ({"precommit_timeout_ns": round(self.precommit_window * 1_000_000_000)}
                     if self.precommit_window != args.timeout else {})
            self.event("context", committee=args.pin, scope=digest(self.scope).hex(),
                       timeout_ns=round(args.timeout * 1_000_000_000), **extra)
        if self.decision:
            self.event("reopen", slot=slot)
            self.log("reopened decision", slot)
        else:
            self.begin(self.round, status)

    def log(self, *parts):
        print(f"peer={self.id} height={self.args.height} round={self.round}", *parts, flush=True)

    def event(self, name, *, wire_round=None, started=None, sample=None, **fields):
        """One private JSONL file per peer and height, appendable across restarts."""
        if self.events is None:
            return
        now, wall = clock_sample() if sample is None else sample
        r = self.round if wire_round is None else wire_round
        if self.measure and started is not None:
            fields["verify_ns" if name == "accept" else "cost_ns"] = now - started
        if name == "enter":
            self.entered = r, now
        if self.entered and self.entered[0] == r:
            fields["round_elapsed_ns"] = now - self.entered[1]
        row = dict(event=name, id=self.id, height=self.args.height, round=r,
                   monotonic_ns=now, wall_ns=wall, elapsed_ns=now - self.started_ns,
                   pid=os.getpid(), **fields)
        # The local operator chooses this path. Refuse to append to signing
        # state, unrelated files, symbolic links or special files by mistake.
        flags = os.O_RDWR | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK
        fd = os.open(self.events, flags, 0o600)
        try:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or (info.st_size and os.pread(fd, 9, 0) != b'{"event":'):
                raise ValueError("expected a dedicated peer event file")
            if info.st_size > MAX_LOG - 2 * MAX_EVENT:
                self.events = None
                if info.st_size > MAX_LOG - MAX_EVENT:
                    return
                row["event"] = "truncated"
            data = (json.dumps(row, separators=(",", ":")) + "\n").encode("ascii")
            if len(data) > MAX_EVENT or os.write(fd, data) != len(data):
                raise OSError("failed to append a bounded peer event")
        finally:
            os.close(fd)

    def observe(self, name, other, frame, started=None):
        """First attempt or first usable, authenticated copy per link and process.

        A retry has identical signed bytes. Keep the earliest attempt even
        after failure so the observed interval includes any retry delay.
        Parse the immutable snapshot itself, since the local round may move.
        """
        if not self.measure or self.events is None:
            return
        identity = digest(frame).hex()
        key = name, other, identity
        if key in self.observed:
            return
        if len(self.observed) >= MAX_LINK_EVENTS:
            self.event("truncated")
            self.events = None
            return
        self.observed.add(key)
        offset = len(self.scope) + 1
        r = int.from_bytes(frame[offset:offset + 8], "big")
        offset += 8
        phases, slots = [], []
        extra = {"delay_ms": self.delay_ms[other]} if name == "send" else {}
        while offset < len(frame) - 64:
            tag, slot, size = struct.unpack_from(">BBH", frame, offset)
            phases.append(RECORD_NAMES[tag])
            slots.append(slot)
            if tag == VALID:
                qc = frame[offset + 4:offset + 4 + size]
                extra.update(valid_round=qc_round(qc), valid_digest=digest(qc).hex())
            offset += 4 + size
        self.event(name, wire_round=r, started=started, local_round=self.round, peer=other,
                   frame=identity, phases=phases, slots=slots, **extra)

    def target(self, slot):
        return self.work / f"{slot}.target"

    def command(self, *args, incoming=False):
        result = subprocess.run([self.keys, *map(str, args)], capture_output=True, timeout=10)
        if result.returncode:
            if incoming:
                raise InvalidMessage("signature or quorum verification failed")
            raise RuntimeError(result.stderr.decode(errors="replace").strip())
        return result.stdout

    def require_status(self):
        status = json.loads(self.command("series-status", self.node, self.guard, self.args.pin,
                                         self.work / "roster", self.target(1), self.target(2)))
        if status["id"] != self.id:
            raise RuntimeError("wrong local signer ID")
        if status["height"] != self.args.height:
            raise RuntimeError("signer has advanced to a different height")
        return status

    def sign(self, message):
        src, out = self.work / "message", self.work / "signature"
        src.write_bytes(message)
        out.unlink(missing_ok=True)
        self.command("sign", self.node / "seed", src, out)
        sig = bounded(out, 64)
        require(len(sig) == 64)
        return sig

    @lru_cache(maxsize=128)
    def verify(self, signer, message, sig):
        require(signer in PEERS and len(sig) == 64)
        src, signature = self.work / "msg", self.work / "sig"
        src.write_bytes(message)
        signature.write_bytes(sig)
        self.command("verify", self.work / f"{signer}.pub", src, signature, incoming=True)

    @lru_cache(maxsize=64)
    def check_qc(self, slot, r, phase, qc):
        require(slot in (1, 2) and qc_round(qc) == r)
        f = self.work / "check.qc"
        f.write_bytes(qc)
        self.command("series-check", self.work / "roster", self.args.pin, self.args.height,
                     r, PHASES[phase], self.target(slot), f, incoming=True)

    def remember(self, slot, qc, persist=True):
        r = qc_round(qc)
        self.check_qc(slot, r, 0, qc)
        if self.valid and r <= self.valid[0]:
            if r == self.valid[0] and slot != self.valid[1]:
                raise RuntimeError("inconsistent verified prevote quorums")
            return
        if persist:
            tmp = self.work / "valid"
            write_synced(tmp, bytes([slot]) + qc)
            os.replace(tmp, self.cache)
            sync_dir(self.node)
        self.valid = r, slot, qc

    def lock_path(self, r, slot):
        return self.node / f"lock-{self.args.height}-{r}-{slot}.qc"

    def switch_path(self, r, slot):
        # Index by the reservation, not the earlier round inside the proof.
        return self.node / f"switch-{self.args.height}-{r}-{slot}.qc"

    def read_lock(self, r, slot):
        try:
            saved = bounded(self.lock_path(r, slot), QC_SIZE)
            self.check_qc(slot, r, 0, saved)
            return saved
        except InvalidMessage as error:
            # A local disk fault must not be discarded as malformed traffic.
            raise RuntimeError("invalid retained lock certificate") from error

    def save_evidence(self, path, qc):
        """Keep the first checked copy. A competing write must be read back."""
        if not path.exists():
            tmp = self.work / "vote-proof"
            write_synced(tmp, qc)
            try:
                os.link(tmp, path)
            except FileExistsError:
                pass
            finally:
                tmp.unlink()
        # Also finish a directory sync interrupted just after linking the file.
        sync_dir(self.node)

    def retain(self, r, slot, qc):
        """Persist the justification before the signer reserves a lock."""
        self.check_qc(slot, r, 0, qc)
        self.save_evidence(self.lock_path(r, slot), qc)
        return self.read_lock(r, slot)

    def check_switch(self, r, slot, qc):
        locked, prior = self.locked
        k = qc_round(qc)
        require(prior not in (None, slot) and locked < k < r)
        self.check_qc(slot, k, 0, qc)

    def read_switch(self, r, slot):
        try:
            saved = bounded(self.switch_path(r, slot), QC_SIZE)
            self.check_switch(r, slot, saved)
            return saved
        except InvalidMessage as error:
            raise RuntimeError("invalid retained switch certificate") from error

    def restore_lock(self):
        r, slot = self.locked
        if r is None:
            return
        path = self.lock_path(r, slot)
        if path.exists():
            # A newer valid certificate remains eligible to justify a switch.
            self.remember(slot, self.read_lock(r, slot), persist=False)
        elif self.valid and self.valid[:2] == self.locked:
            # Upgrade a matching latest-certificate cache from an older peer.
            self.retain(r, slot, self.valid[2])
        else:
            raise RuntimeError("missing retained lock certificate")

    def finish(self, r, slot, pv, pc, via="votes"):
        started = monotonic_ns()
        self.check_qc(slot, r, 0, pv)
        self.check_qc(slot, r, 1, pc)
        staged = self.work / "decision"
        staged.mkdir()
        write_synced(staged / "prevote.qc", pv)
        write_synced(staged / "precommit.qc", pc)
        write_synced(staged / "slot", str(slot).encode("ascii"))
        sync_dir(staged)
        os.rename(staged, self.destination)
        sync_dir(self.node)
        self.decision = r, slot, pv, pc
        self.round = r
        self.event("decide", slot=slot, via=via, started=started)
        self.log("decided slot", slot)

    def proposal(self, r, slot, qc):
        return PROPOSAL + u64(r) + bytes([r % 4]) + digest(self.targets[slot]) + digest(qc)

    def verify_vote(self, signer, r, phase, slot, share):
        require(len(share) == 65 and share[0] == signer)
        self.verify(signer, ROUND + u64(r) + bytes([phase]) + self.targets[slot], share[1:])

    def interrupt(self, share):
        # Only the staged, local peer has this private socket. Nothing
        # received on it can release a vote or signal a different process.
        with socket.socket(fileno=self.reservation_fd) as channel:
            channel.settimeout(60)
            channel.sendall(share)
            if channel.recv(1) == b"K":
                os.kill(os.getpid(), signal.SIGKILL)
        raise RuntimeError("reservation controller disconnected or sent unexpected data")

    def cast(self, phase, slot, qc):
        started = monotonic_ns()
        if self.reservation_fd is not None and (self.round, phase, slot) != (1, 0, 1):
            raise RuntimeError("unexpected vote before reservation test")
        f, out = self.work / "justification", self.work / "share"
        if phase == 1:
            qc = self.retain(self.round, slot, qc)
        elif qc and self.locked[1] not in (None, slot):
            self.check_switch(self.round, slot, qc)
            self.save_evidence(self.switch_path(self.round, slot), qc)
            qc = self.read_switch(self.round, slot)
        if qc:
            f.write_bytes(qc)
        out.unlink(missing_ok=True)
        self.command("series-vote", self.node, self.guard, self.round, PHASES[phase],
                     self.target(slot), f if qc else "-", out)
        share = bounded(out, 65)
        self.verify_vote(self.id, self.round, phase, slot, share)
        if self.reservation_fd is not None and not self.after_one:
            self.interrupt(share)
        if phase == 0:
            self.prevote_proof = qc
        self.votes[phase][self.id] = (slot, share)
        self.deadline = monotonic() + (self.precommit_window if phase == 1 else self.args.timeout)
        self.event(PHASES[phase], slot=slot, started=started,
                   ballot_digest=digest(share).hex())
        self.log(PHASES[phase], slot)

    def begin(self, r, status=None):
        self.round = r
        status = status or self.require_status()
        self.locked = status["locked_round"], status["locked_candidate"]
        self.restore_lock()
        self.votes = [{}, {}]
        self.prevote_proof = b""
        self.offer = None
        self.abstain = False
        # Waiting to propose never extends the voting deadline. Process
        # incoming certificates and advertise our best one during the wait.
        # Use one sample for both the alarm and the entry record. Formatting
        # or hashing the evidence below can take time under load.
        sample = clock_sample()
        origin = sample[0]
        self.deadline = origin / 1e9 + self.args.timeout
        self.propose_at = (origin + self.gather_ns) / 1e9
        self.event("enter", sample=sample, leader=r % 4, gather_ns=self.gather_ns,
                   fresh=status["round"] is None or status["round"] < r,
                   locked_round=self.locked[0], locked_slot=self.locked[1],
                   valid_round=self.valid[0] if self.valid else None,
                   valid_slot=self.valid[1] if self.valid else None,
                   valid_digest=digest(self.valid[2]).hex() if self.valid else None)
        self.log("entered", "leader", r % 4)
        # Re-sign only the exact latest reservation. The signer rechecks the
        # justification and its durable guard, including after process restart.
        if status["round"] == r and status["step"] in PHASES:
            phase = PHASES.index(status["step"])
            slot = status["candidate"]
            if phase == 1:
                if not self.valid or self.valid[:2] != (r, slot):
                    raise RuntimeError("missing saved precommit evidence")
                self.cast(1, slot, self.valid[2])
            elif not self.valid or self.valid[0] < r:
                evidence = self.valid[2] if self.valid and self.valid[1] == slot else b""
                lock_round, lock_slot = self.locked
                if lock_slot not in (None, slot) and self.switch_path(r, slot).exists():
                    evidence = self.read_switch(r, slot)
                    self.remember(slot, evidence)
                if lock_slot in (None, slot) or (evidence and lock_round < qc_round(evidence)):
                    self.cast(0, slot, evidence)
                else:
                    # A legacy reservation may lack both copies of its evidence.
                    # Never substitute another prevote.
                    self.abstain = True
                    self.log("waiting for quorum or timeout after saved prevote")

    def advance(self, r, reason="timeout", *, reports=None):
        early = self.early if r == self.round + 1 else {}
        self.require_status()
        self.command("series-timeout", self.node, self.guard, self.args.height, r - 1)
        self.event(reason, next_round=r, **({"reports": reports} if reports else {}))
        self.begin(r)
        self.early = {}
        for sender, changes in early.items():
            self.apply_update(sender, changes)

    def quorum(self, phase, slot):
        shares = [sig for _, (v, sig) in sorted(self.votes[phase].items()) if v == slot]
        if len(shares) < 3:
            return None
        qc = CERT + u64(self.round) + bytes([phase]) + b"".join(shares[:3])
        self.check_qc(slot, self.round, phase, qc)
        return qc

    def step(self):
        if self.decision:
            return
        r = self.round
        lock_round, lock_slot = self.locked
        # A crash can leave a saved quorum and an earlier prevote, possibly
        # for another candidate. Resolve the quorum before proposing again.
        for slot in (1, 2):
            pv = self.quorum(0, slot)
            if pv:
                self.remember(slot, pv)
        if self.valid and self.valid[0] == r:
            _, slot, pv = self.valid
            # Verifying the final share can cross the deadline. A completed
            # decision needs no new signature and must survive that timeout.
            pc = self.quorum(1, slot)
            if pc:
                self.finish(r, slot, pv, pc)
                return
        now = monotonic()
        if now >= self.deadline:
            self.advance(r + 1)
            return
        if self.valid and self.valid[0] == r:
            _, slot, pv = self.valid
            if self.id not in self.votes[1]:
                self.cast(1, slot, pv)
                pc = self.quorum(1, slot)
                if pc:
                    self.finish(r, slot, pv, pc)
            return
        if self.abstain:
            return
        if (self.id == r % 4 and self.offer is None and now >= self.propose_at and
                self.id not in self.votes[1]):
            started = monotonic_ns()
            slot, qc = lock_slot or self.args.slot, b""
            if (self.valid and self.valid[0] < r and
                    (lock_slot in (None, self.valid[1]) or lock_round < self.valid[0])):
                slot, qc = self.valid[1:]
            if self.id in self.votes[0]:
                slot = self.votes[0][self.id][0]
                if not self.valid or self.valid[1] != slot:
                    qc = self.prevote_proof
            self.offer = slot, self.sign(self.proposal(r, slot, qc)) + qc
            self.event("propose", slot=slot, started=started,
                       justification_round=qc_round(qc) if qc else None,
                       justification_digest=digest(qc).hex() if qc else None)
            self.log("proposed", slot)
        if self.offer and self.id not in self.votes[0] and self.id not in self.votes[1]:
            slot, body = self.offer
            qc = body[64:]
            if lock_slot in (None, slot) or (qc and lock_round < qc_round(qc) < r):
                self.cast(0, slot, qc)

    def snapshot(self):
        """Sign one bounded update. The proposal and votes retain their own domains."""
        records = []
        if self.decision:
            _, slot, pv, pc = self.decision
            records.append((DECIDE, slot, pv + pc))
        else:
            if self.offer and self.id == self.round % 4:
                records.append((PROPOSE, *self.offer))
            if self.valid:
                records.append((VALID, *self.valid[1:]))
            for phase in (0, 1):
                if self.id in self.votes[phase]:
                    records.append((PREVOTE if phase == 0 else PRECOMMIT, *self.votes[phase][self.id]))
        body = self.scope + bytes([self.id]) + u64(self.round) + b"".join(
            struct.pack(">BBH", tag, slot, len(value)) + value for tag, slot, value in records)
        if self.last_body != body:
            self.last_body = body
            self.frame = body + self.sign(body)
            self.broadcast_at = 0.0
        return self.frame

    def receive(self, data, blocked):
        started = monotonic_ns()
        require(data.startswith(self.scope) and len(self.scope) + 9 + 64 <= len(data) <= MAX_FRAME)
        body, sig = data[:-64], data[-64:]
        offset = len(self.scope)
        sender, r = struct.unpack_from(">BQ", body, offset)
        if sender in blocked or sender == self.id:
            return
        self.verify(sender, body, sig)
        offset += 9
        changes = {}
        while offset < len(body):
            require(offset + 4 <= len(body))
            tag, slot, size = struct.unpack_from(">BBH", body, offset)
            offset += 4
            require(tag not in changes and slot in (1, 2) and offset + size <= len(body))
            value = body[offset:offset + size]
            offset += size
            if tag == PROPOSE:
                require(sender == r % 4 and len(value) in (64, 64 + QC_SIZE))
                prior = value[64:]
                self.verify(sender, self.proposal(r, slot, prior), value[:64])
                if prior:
                    require(qc_round(prior) < r)
                    self.check_qc(slot, qc_round(prior), 0, prior)
            elif tag in (PREVOTE, PRECOMMIT):
                self.verify_vote(sender, r, int(tag == PRECOMMIT), slot, value)
            elif tag == VALID:
                require(qc_round(value) <= r)
                self.check_qc(slot, qc_round(value), 0, value)
            elif tag == DECIDE:
                require(len(value) == 2 * QC_SIZE)
                self.check_qc(slot, r, 0, value[:QC_SIZE])
                self.check_qc(slot, r, 1, value[QC_SIZE:])
            else:
                raise InvalidMessage("unknown record")
            changes[tag] = (slot, value)
        if DECIDE in changes:
            require(len(changes) == 1)
            slot, pair = changes[DECIDE]
            self.observe("accept", sender, data, started)
            self.finish(r, slot, pair[:QC_SIZE], pair[QC_SIZE:], via="relay")
            return
        if r < self.round:
            # Only the combined loopback traces sample this discard. A TCP
            # close alone cannot tell the controller when we handled a retry.
            if self.samples_left and self.trace_precommits and PRECOMMIT in changes:
                self.samples_left -= 1
                slot, share = changes[PRECOMMIT]
                self.event("stale_precommit", peer=sender, reported_round=r, slot=slot,
                           frame=digest(data).hex(), ballot_digest=digest(share).hex(),
                           voters=sorted(i for i, (s, _) in self.votes[1].items() if s == slot))
            return
        if PRECOMMIT in changes:
            require(VALID in changes and changes[VALID][0] == changes[PRECOMMIT][0]
                    and qc_round(changes[VALID][1]) == r)
        # One authenticated high-water mark per sender. Repeats cannot
        # count twice, and a stale retry cannot replace a newer witness.
        if r > self.round and (sender not in self.progress or r > self.progress[sender][0]):
            identity = digest(data).hex()
            self.progress[sender] = (r, identity)
            if self.measure:
                self.event("ahead", peer=sender, reported_round=r, frame=identity)
        elif self.samples_left and r > self.round and self.progress[sender] == (r, digest(data).hex()):
            self.samples_left -= 1
            self.event("repeat", peer=sender, reported_round=r, frame=self.progress[sender][1])
        future = sorted(((reported, i, frame) for i, (reported, frame) in self.progress.items()
                         if reported > self.round), reverse=True)
        # A far-future report may guide catch-up without retaining any of
        # its votes. Measure only records applied now or held for next round.
        after = future[1][0] if len(future) >= 2 else self.round
        # A share can already be present from a larger snapshot. Check
        # whether this exact bare frame was seen before recording it.
        # Keep other retry observers (including the rejoin schedule) unchanged.
        previous = (self.samples_left and (self.args.height, self.id, sender) == (2, 1, 3)
                    and r == self.round == 1 and list(changes) == [PREVOTE]
                    and ("accept", sender, digest(data).hex()) in self.observed)
        if r in (after, after + 1):
            self.observe("accept", sender, data, started)
        if len(future) >= 2:
            self.advance(after, reason="catchup",
                         reports=[[i, n, frame] for n, i, frame in future[:2]])
        if r != self.round:
            # Retain only fully verified records for the immediate next round.
            # One entry per sender and tag bounds memory even on retransmission.
            # Sparse or older snapshots must not erase an early proposal or vote.
            if r == self.round + 1 and changes:
                pending = self.early.setdefault(sender, {})
                for tag, value in changes.items():
                    if tag not in pending or (tag == VALID and
                            qc_round(value[1]) > qc_round(pending[tag][1])):
                        pending[tag] = value
            return
        # Sample a verified, exact retransmission of a bare vote only once.
        # The normal insertion path still handles both copies.
        duplicate = previous and self.votes[0].get(sender) == changes[PREVOTE]
        if duplicate:
            before = dict(self.votes[0])
        track = self.trace_precommits and PRECOMMIT in changes and self.events is not None
        if track:
            key = ("precommit_support", sender, digest(data).hex())
            track = key not in self.observed and len(self.observed) < MAX_LINK_EVENTS
            if track:
                prior = dict(self.votes[1])
        self.apply_update(sender, changes)
        if track:
            # Compare verified shares, even when the two enclosing frames differ.
            self.observed.add(key)
            slot, share = changes[PRECOMMIT]
            self.event("precommit_support", peer=sender, slot=slot, frame=key[2],
                       ballot_digest=digest(share).hex(), unchanged=prior == self.votes[1],
                       retained=self.votes[1].get(sender) == (slot, share),
                       before=sorted(i for i, (s, _) in prior.items() if s == slot),
                       after=sorted(i for i, (s, _) in self.votes[1].items() if s == slot))
        if duplicate:
            frame = digest(data).hex()
            key = ("duplicate_prevote", sender, frame)
            if key not in self.observed and len(self.observed) < MAX_LINK_EVENTS:
                self.samples_left -= 1
                self.observed.add(key)
                slot, share = changes[PREVOTE]
                self.event("duplicate_prevote", peer=sender, slot=slot, frame=frame,
                           ballot_digest=digest(share).hex(), unchanged=before == self.votes[0],
                           voters=sorted(i for i, (s, _) in before.items() if s == slot))

    def apply_update(self, sender, changes):
        """Apply authenticated records only after entering their round."""
        if VALID in changes:
            slot, qc = changes[VALID]
            self.remember(slot, qc)
            # Receipt can precede application, especially for a buffered
            # future frame. Time the point when this evidence is usable.
            if (self.measure and self.events is not None and self.id == self.round % 4
                    and self.offer is None and qc_round(qc) < self.round):
                proof = digest(qc).hex()
                key = "summary", sender, self.round, proof
                if key not in self.observed:
                    if len(self.observed) >= MAX_LINK_EVENTS:
                        self.event("truncated")
                        self.events = None
                    else:
                        self.observed.add(key)
                        self.event("summary", peer=sender, slot=slot,
                                   valid_round=qc_round(qc), valid_digest=proof)
        if PROPOSE in changes:
            slot, proposal = changes[PROPOSE]
            if proposal[64:]:
                self.remember(slot, proposal[64:])
            if self.offer is None:
                self.offer = changes[PROPOSE]
        for phase, tag in enumerate((PREVOTE, PRECOMMIT)):
            if tag in changes:
                self.votes[phase].setdefault(sender, changes[tag])

    def blocked(self):
        try:
            data = json.loads(bounded(self.node / "blocked.json", 128))
            require(isinstance(data, list) and all(type(i) is int and i in PEERS for i in data))
            return set(data)
        except FileNotFoundError:
            return set()
        except (ValueError, OSError):
            # Never briefly open a blocked link during a partial config write.
            return set(PEERS)

    def connected(self, reader, writer):
        if len(self.clients) >= 16:
            writer.close()
            return
        task = asyncio.create_task(self.read_one(reader, writer))
        self.clients.add(task)
        task.add_done_callback(self.clients.discard)

    async def read_one(self, reader, writer):
        async def read():
            n = int.from_bytes(await reader.readexactly(4), "big")
            require(0 < n <= MAX_FRAME)
            frame = await reader.readexactly(n)
            require(await reader.read(1) == b"")
            self.inbox.put_nowait(frame)
        try:
            await asyncio.wait_for(read(), IO_TIMEOUT)
        except (InvalidMessage, OSError, EOFError, asyncio.TimeoutError, asyncio.QueueFull):
            pass
        finally:
            writer.close()

    async def send(self, i, frame):
        self.observe("send", i, frame)
        if self.delay_ms[i]:
            # One in-flight task per destination. Test delay does not consume
            # the connect/write budget or delay servicing any other link.
            await asyncio.sleep(self.delay_ms[i] / 1000)
            if i in self.blocked():
                return

        async def write():
            _, writer = await asyncio.open_connection(*self.endpoints[i], limit=MAX_FRAME)
            try:
                writer.write(len(frame).to_bytes(4, "big") + frame)
                await writer.drain()
            finally:
                writer.close()
        try:
            await asyncio.wait_for(write(), IO_TIMEOUT)
        except (OSError, asyncio.TimeoutError):
            pass  # The next status update retries the full current vote set.

    async def send_latest(self, i, frame):
        # A vote can become ready while the preceding phase is in flight.
        # Send the newest snapshot as soon as that link is free. Repeated
        # heartbeats neither build a backlog nor start a second connection.
        while True:
            await self.send(i, frame)
            newest = self.pending.pop(i, None)
            if newest is None or newest == frame or i in self.blocked():
                return
            frame = newest

    def broadcast(self, frame, blocked):
        for i in PEERS:
            if i == self.id or i in blocked:
                self.pending.pop(i, None)
                continue
            pending = self.outgoing.get(i)
            if pending is not None and not pending.done():
                self.pending[i] = frame
                continue
            if pending is not None:
                pending.result()
            self.outgoing[i] = asyncio.create_task(self.send_latest(i, frame))

    async def run(self, stop):
        listener = listen(self.endpoints[self.id], self.args.fd)
        async with await asyncio.start_server(self.connected, sock=listener, limit=MAX_FRAME):
            while not stop.is_set():
                if self.reservation_fd is not None and select([self.reservation_fd], [], [], 0)[0]:
                    raise RuntimeError("reservation controller disconnected or sent data")
                self.step()
                frame = self.snapshot()
                blocked = self.blocked()
                if self.after_one:
                    # Staged interruption after exactly one real TCP send.
                    # Suppress heartbeats and background retransmits until then.
                    if self.id in self.votes[0]:
                        if blocked != {0, 2}:
                            raise RuntimeError("expected only the first recipient to be connected")
                        await self.send(1, frame)
                        self.interrupt(self.votes[0][self.id][1])
                elif monotonic() >= self.broadcast_at:
                    self.broadcast_at = monotonic() + min(0.4, self.args.timeout / 5)
                    self.broadcast(frame, blocked)
                try:
                    data = await asyncio.wait_for(self.inbox.get(), 0.04)
                    if not self.decision:
                        self.receive(data, self.blocked())
                except InvalidMessage:
                    # A mismatched prefix is rejected before authentication. Log
                    # only the byte digest. Never infer a sender from these bytes.
                    # Sample the one-sender window only. Pending connections
                    # from a previous listener can predate the first report.
                    if (self.samples_left and not data.startswith(self.scope)
                            and any(r > self.round for r, _ in self.progress.values())):
                        self.samples_left -= 1
                        self.event("discard", reason="scope", frame=digest(data).hex())
                except asyncio.TimeoutError:
                    pass


async def main(args, *, test_dir=None):
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        loop.add_signal_handler(sig, stop.set)
    with TemporaryDirectory(prefix=".peer-", dir=test_dir or args.node) as work:
        await Peer(args, Path(work)).run(stop)


def cli(*, reservation_fd=None, test_dir=None, after_one=False, staged_precommit=False):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", type=Path)
    parser.add_argument("guard", type=Path)
    parser.add_argument("registry", type=Path)
    parser.add_argument("pin")
    parser.add_argument("id", type=int, choices=PEERS)
    parser.add_argument("height", type=int)
    parser.add_argument("endpoints", type=Path, help="JSON file of four ports or IPv4 host/port objects")
    parser.add_argument("--slot", type=int, choices=[1, 2], default=1)
    parser.add_argument("--timeout", type=float, default=2.0)
    parser.add_argument("--gather-ms", type=int, help="wait this many ms from entry before proposing")
    parser.add_argument("--fd", type=int)
    parser.add_argument("--allow-remote", action="store_true",
                        help="permit explicitly provisioned non-loopback IPv4 addresses")
    parser.add_argument("--events", type=Path, help="bounded JSONL timings for this peer and height")
    parser.add_argument("--measure", action="store_true", help="record authenticated frame timings in --events")
    parser.add_argument("--trace-retries", action="store_true",
                        help="sample loopback retries and, with --trace-precommits, stale precommits")
    parser.add_argument("--delay-ms", type=Path, help="test only: JSON array of four outbound delays in ms, enables measurement")
    parser.add_argument("--trace-precommits", action="store_true",
                        help="record distinct precommit support on measured loopback links")
    options = parser.parse_args()
    options.reservation_fd = reservation_fd
    options.after_one = after_one
    options.staged_precommit = staged_precommit
    if not 1 <= options.height < 2**64:
        parser.error("expected a positive uint64 height")
    try:
        gather_ns(options.timeout, options.gather_ms)
    except ValueError as error:
        parser.error(str(error))
    asyncio.run(main(options, test_dir=test_dir))


if __name__ == "__main__":
    cli()
