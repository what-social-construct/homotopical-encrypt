"""Replay the failed height-one turn into an idle height-two peer.

Run only with the station peers stopped. Temporary peers use the actual
signer homes, pinned targets and verifier. Only receive() runs, without a
socket or scheduler. The public result contains digests of the observations.
"""

import asyncio
from contextlib import contextmanager
from dataclasses import dataclass
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from dispatch import check, unique_fields
from peer import (InvalidMessage, MAX_LOG, PEERS, PREVOTE, PROPOSE, QC_SIZE, ROUND, VALID,
                  Peer, bounded, digest, proposal_scope, u64)


@dataclass(frozen=True)
class Saved:
    committee: str
    roster: bytes
    targets: tuple
    reports: tuple
    vote_frame: bytes
    share: bytes


def _files(root):
    """Compare the file sets, contents and identities before and after each probe."""
    files = {}
    for i in PEERS:
        home, guard = root / f"v{i}", root / f"guard-{i}"
        check(len(bounded(guard / "series.guard", 64)) == 64, "expected a committed guard")
        paths = [*guard.rglob("*"), *(home / "node").rglob("*"), *home.glob("events*.jsonl")]
        for path in paths:
            check(not path.is_symlink(), "unexpected link in local evidence")
            info = path.stat()
            # Only the signer needs to open its seed.
            value = None if path.is_dir() or path.name == "seed" else digest(bounded(path, MAX_LOG))
            files[path] = (info.st_ino, info.st_size, info.st_mtime_ns, value)
    return files


@contextmanager
def _workspace():
    # On Python 3.9 even constructing an unused asyncio.Queue needs a loop.
    # A station coordinator may be running this check in a worker thread.
    temporary = None
    try:
        asyncio.get_event_loop()
    except RuntimeError:
        temporary = asyncio.new_event_loop()
        asyncio.set_event_loop(temporary)
    try:
        with TemporaryDirectory(prefix="vertra-stale-") as directory:
            yield Path(directory)
    finally:
        if temporary is not None:
            asyncio.set_event_loop(None)
            temporary.close()


def _peers(root, pin, height, scratch):
    peers = []
    for i in PEERS:
        home = root / f"v{i}"
        node, guard = home / "node", root / f"guard-{i}"
        if height == 1:
            check((node / "decision-1").is_dir(), "expected a completed first height")
        else:
            # Refuse an existing reservation before Peer.begin can retry a cast.
            status = json.loads(subprocess.check_output(
                [os.environ.get("VERTRA_KEYS", "hcp-relay-keys"), "series-status", node, guard,
                 pin, node / "roster", node / "candidate-1.target", node / "candidate-2.target"], timeout=10))
            check(status == dict(id=i, height=2, round=None, step="idle", candidate=None,
                                 locked_round=None, locked_candidate=None)
                  and not (node / "valid-2.qc").exists() and not (node / "decision-2").exists(),
                  "expected idle admitted height two")
        directory = scratch / str(i)
        directory.mkdir()
        endpoints = home / "trust/peers.json"
        args = SimpleNamespace(id=i, pin=pin, height=height, node=node, guard=guard, timeout=60, slot=1,
                               registry=home / "registry", events=directory / "probe.jsonl", measure=True,
                               endpoints=endpoints if endpoints.is_file() else home / "endpoints.json")
        peers.append(Peer(args, directory))
    check(len({p.scope for p in peers}) == 1, "different station scopes")
    return peers


def _record(tag, data):
    return struct.pack(">BBH", tag, 2, len(data)) + data


def _frame(sender, payload):
    body = sender.scope + bytes([sender.id]) + u64(5) + payload
    return body + sender.sign(body)


def _trace(path):
    raw = bounded(path, MAX_LOG)
    check(raw.endswith(b"\n"), "incomplete events")
    return [json.loads(line, object_pairs_hook=unique_fields) for line in raw.splitlines()]


def _observed(root, old, scope):
    logs = [_trace(root / f"v{i}/events-1.jsonl") for i in range(3)]
    for i, rows in enumerate(logs):
        check(rows[0]["event"] == "context" and rows[0]["scope"] == digest(scope).hex()
              and rows[0]["committee"] == old.committee and
              all(e["id"] == i and e["height"] == 1 and e["pid"] == rows[0]["pid"] for e in rows),
              "wrong height-one event context")
    check_witnesses(logs, [digest(frame).hex() for frame in old.reports],
                    digest(old.vote_frame).hex(), digest(old.share).hex())


def check_witnesses(logs, reports, voted_frame, ballot_digest):
    """Match the replayed bytes to the original sends, receives and unique vote."""
    for sender, label, local in ((2, reports[0], 3), (1, reports[1], 4), (1, voted_frame, None)):
        phases = ["valid"] if local else ["propose", "valid", "prevote"]
        check(sum(e["event"] == "send" and e["peer"] == (0 if local else 2) and e["round"] == 5
                  and e["frame"] == label and e["phases"] == phases for e in logs[sender]) == 1,
              "no matching height-one send")
        if local:
            check(sum(e["event"] == "ahead" and e["peer"] == sender and e["reported_round"] == 5
                      and e["round"] == local and e["frame"] == label for e in logs[0]) == 1,
                  "missing first-height report witness")
    votes = [(e["id"], e["event"], e["slot"], e["ballot_digest"]) for rows in logs for e in rows
             if e["event"] in ("prevote", "precommit") and e["round"] == 5]
    check(votes == [(1, "prevote", 2, ballot_digest)], "wrong lone prevote")


def _authenticate(root, receiver, old):
    scope = proposal_scope(old.committee, 1, old.roster, dict(enumerate(old.targets, 1)))
    check(len(old.reports) == 2 and (receiver.work / "roster").read_bytes() == old.roster,
          "different height-one roster or missing reports")
    for sender, frame in ((2, old.reports[0]), (1, old.reports[1]), (1, old.vote_frame)):
        check(frame.startswith(scope + bytes([sender]) + u64(5)), "wrong original frame scope")
        receiver.verify(sender, frame[:-64], frame[-64:])
    check(len(old.share) == 65 and old.share[0] == 1 and
          old.vote_frame[:-64].endswith(_record(PREVOTE, old.share)), "wrong original vote bytes")
    # Verify the registered signature independently of the outer status frame.
    receiver.verify(1, ROUND + u64(5) + b"\x00" + old.targets[1], old.share[1:])
    _observed(root, old, scope)
    return scope


def capture(root: Path, pin: str) -> Saved:
    """Recover deterministic Ed25519 snapshots and require the original logged hashes."""
    before = _files(root)
    with _workspace() as scratch:
        receiver, proposer, high, _ = _peers(root, pin, 1, scratch)
        check(receiver.decision[:2] == (6, 2), "expected recovered round-six parent")
        qc = bounded(proposer.lock_path(2, 2), QC_SIZE)
        receiver.check_qc(2, 2, 0, qc)
        valid = _record(VALID, qc)
        share = bounded(root / "v1/5.prevote", 65)
        receiver.verify_vote(1, 5, 0, 2, share)
        offer = _record(PROPOSE, proposer.sign(proposer.proposal(5, 2, qc)) + qc)
        old = Saved(pin, (receiver.work / "roster").read_bytes(), (receiver.targets[1], receiver.targets[2]),
                    (_frame(high, valid), _frame(proposer, valid)),
                    _frame(proposer, offer + valid + _record(PREVOTE, share)), share)
        _authenticate(root, receiver, old)
    check(before == _files(root), "capture changed the signer homes")
    return old


def _reject(action, *args):
    try:
        action(*args)
    except InvalidMessage:
        return
    raise ValueError("old evidence was not rejected")


def _idle(receiver):
    check(receiver.round == 0 and not receiver.progress and not receiver.early and
          receiver.votes == [{}, {}] and receiver.offer is None and receiver.decision is None and
          receiver.locked == (None, None) and receiver.valid is None, "stale traffic changed peer state")


def probe(root: Path, pin: str, saved: Saved) -> dict:
    """Require exact rejection before any accepted traffic or signer state change."""
    check(saved.committee == pin, "different committee")
    before = _files(root)
    with _workspace() as scratch:
        receiver, proposer, high, _ = _peers(root, pin, 2, scratch)
        old_scope = _authenticate(root, receiver, saved)
        check(old_scope != receiver.scope, "height scope did not change")
        _idle(receiver)
        prior = _trace(receiver.events)
        for frame in (*saved.reports, saved.vote_frame):
            _reject(receiver.receive, frame, set())
            _idle(receiver)
        # A genuine current envelope cannot upgrade the original inner signature.
        # Keep the sender, round, phase and slot fixed. Only the target changes.
        _reject(receiver.verify_vote, 1, 5, 0, 2, saved.share)
        wrapped = _frame(proposer, _record(PREVOTE, saved.share))
        receiver.verify(1, wrapped[:-64], wrapped[-64:])
        _reject(receiver.receive, wrapped, set())
        _idle(receiver)
        check(_trace(receiver.events) == prior, "stale frame was observed or applied")
        check(before == _files(root), "stale traffic changed signer files")

        # The same senders must pass the same receive path at the new height.
        controls = []
        for sender in (high, proposer):
            frame = sender.snapshot()
            receiver.receive(frame, set())
            controls.append((sender.id, digest(frame).hex()))
        events = _trace(receiver.events)[len(prior):]
        check([(e["peer"], e["frame"]) for e in events] == controls and
              all(e["event"] == "accept" and e["round"] == e["local_round"] == 0 and
                  e["height"] == 2 and not e["phases"] for e in events), "missing current heartbeat")
        _idle(receiver)
    check(before == _files(root), "current controls changed signer files")
    return dict(schema="vertra-stale-v1", committee=pin, source_height=1, height=2, receiver=0,
                source_scope=digest(old_scope).hex(), scope=digest(receiver.scope).hex(),
                reports=[dict(sender=i, round=5, frame=digest(frame).hex())
                         for i, frame in zip((2, 1), saved.reports)],
                ballot_digest=digest(saved.share).hex(), ballot_signer=1, ballot_round=5, slot=2,
                voted_frame=digest(saved.vote_frame).hex(), original_prevote_verified=True,
                rewrapped_vote_rejected=True, stale_rejected=3, current_accepted=len(controls),
                controls=[dict(sender=i, round=0, frame=label) for i, label in controls],
                final_round=0, unchanged_guards=4, unchanged_nodes=4)
