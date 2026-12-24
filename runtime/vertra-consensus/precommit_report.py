"""Replay the local locked-precommit exercise against an independently pinned roster.

The verifier checks both certificate pairs and every forwarded signed frame.
Process lifetimes, disk checks and the controller's link order are observations.
They cannot be inferred from a certificate alone.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import struct
import subprocess
from tempfile import TemporaryDirectory

from dispatch import check, crypt, digest
from measure import decode, number
import peer
from provision import regular
from resend_trace import _load
from synthetic import PIN, successor, target


ACTIVE = (1, 2, 3)
OLD = "interrupted"


def sha(data):
    return sha256(data).hexdigest()


def decision_evidence(root, work, roster, committee, first, second, second_round):
    """Check both signed pairs and the interrupted voter's round-one lock."""
    public = work / "roster"
    public.write_bytes(roster)

    def verify(name, height, turn, phase, chosen, voters):
        raw = regular(root / name, peer.QC_SIZE)
        check(tuple(raw[-195::65]) == voters, "wrong certificate support")
        candidate, path = work / "target", work / name
        candidate.write_bytes(chosen)
        path.write_bytes(raw)
        result = subprocess.run([os.environ.get("VERTRA_KEYS", "hcp-relay-keys"), "series-check",
                                 public, committee, str(height), str(turn), phase, candidate, path],
                                capture_output=True, timeout=10)
        check(result.returncode == 0, f"invalid {name}")
        return raw

    pair = {}
    for height, turn, chosen, voters in ((1, 6, first, (0, 1, 2)), (2, second_round, second, ACTIVE)):
        for phase in peer.PHASES:
            pair[height, phase] = verify(f"{height}-{phase}.qc", height, turn, phase, chosen, voters)
    if second_round == 1:
        lock = regular(root / "lock.qc", peer.QC_SIZE)
        check(lock == pair[2, "prevote"], "lock differs from the checked prevote certificate")
    else:
        lock = verify("lock.qc", 2, 1, "prevote", second, ACTIVE)
    return pair, lock


def certificates(root, work, roster, committee, first, second):
    pair, _ = decision_evidence(root, work, roster, committee, first, second, 1)
    return pair


def shares(qc):
    records = qc[-65*len(ACTIVE):]
    return {i: records[j*65:(j+1)*65] for j, i in enumerate(ACTIVE)}


class FrameCheck:
    """Rebuild exact slot-one bodies and check each signature with the pinned sender key."""

    def __init__(self, root, work, roster, scope):
        self.folder = root / "frames"
        check(self.folder.is_dir() and not self.folder.is_symlink(), "expected a real frame directory")
        self.key, self.roster, self.scope = work / "sender.pub", roster, scope
        self.frames = {}

    def verify(self, sender, body, signature):
        self.key.write_bytes(self.roster[32*sender:32*(sender+1)])
        crypt("verify", self.key, body, signature)

    def proposal(self, name, turn, chosen, proof=b""):
        offer = regular(self.folder / name)
        start = len(self.scope) + 9 + 4
        signature = offer[start:start+64]
        sender = turn % 4
        body = peer.PROPOSAL + peer.u64(turn) + bytes([sender]) + peer.digest(chosen) + peer.digest(proof)
        self.verify(sender, body, signature)
        return peer.PROPOSE, signature + proof

    def frame(self, name, sender, turn, parts):
        raw = regular(self.folder / name)
        body = self.scope + bytes([sender]) + peer.u64(turn) + b"".join(
            struct.pack(">BBH", tag, 1, len(value)) + value for tag, value in parts)
        check(raw[:-64] == body, "signed frame disagrees with its certificates")
        self.verify(sender, body, raw[-64:])
        self.frames[name] = (sender, sha(raw), [peer.RECORD_NAMES[tag] for tag, _ in parts])

    def finish(self):
        check({f.name for f in self.folder.iterdir()} == set(self.frames), "unexpected frame set")
        return self.frames


def signed_frames(root, work, roster, scope, pv, pc, chosen):
    frames = FrameCheck(root, work, roster, scope)
    prevotes, precommits = shares(pv), shares(pc)
    proposal = frames.proposal("prevote-1", 1, chosen)
    for i in ACTIVE:
        lead = [proposal] if i == 1 else []
        vote = (peer.PREVOTE, prevotes[i])
        frames.frame(f"prevote-{i}", i, 1, lead + [vote])
        frames.frame(f"precommit-{i}", i, 1, lead + [(peer.VALID, pv), vote, (peer.PRECOMMIT, precommits[i])])
    frames.frame("retry", 3, 1, [(peer.VALID, pv), (peer.PRECOMMIT, precommits[3])])
    frames.frame("decide", 1, 1, [(peer.DECIDE, pv + pc)])
    return frames.finish()


def fields(row, **expected):
    # Distinguish booleans from numeric voter IDs, including inside lists.
    check(expected.keys() <= row.keys(), "incomplete " + expected.get("event", "restart") + " evidence")
    actual = {k: row[k] for k in expected}
    check(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
          "unexpected " + str(row.get("event", "restart")) + " evidence")


def trace(root, scope, frames, pv, pc, *, station_committee=None):
    """Consume five local logs in the controlled delivery order, without clock comparisons."""
    rows, sent, voters, pids = {}, {}, {}, {}
    funded = station_committee is not None
    # The funded fixture allows time for a second admission after locking.
    # Check the interrupted process too, which the timing summary omits.
    timers = dict(timeout_ns=30_000_000_000, precommit_timeout_ns=600_000_000_000) if funded else {}
    ballots = {"prevote": shares(pv), "precommit": shares(pc)}
    for key in (*peer.PEERS, OLD):
        i = 3 if key == OLD else key
        path = (root / f"v{i}" / ("interrupted-2.jsonl" if key == OLD else "events-2.jsonl")
                if funded else root / ("interrupted.jsonl" if key == OLD else f"v{i}.jsonl"))
        check(path.is_file() and not path.is_symlink(), "invalid event log")
        log = _load(path, i, station_committee if funded else PIN.hex(), int(not funded or key == 3))
        fields(log[0], scope=sha(scope), **timers)
        pids[key] = log[0]["pid"]
        rows[key] = iter(log[1:])
        voters[key] = set()
    check(len(set(pids.values())) == 5, "expected distinct peer processes")

    def take(key, event, turn=1, **expected):
        row = next(rows[key], None)
        check(row is not None, f"missing {event} at {key}")
        fields(row, event=event, round=turn, **expected)
        return row

    def enter(key):
        new = key == 3
        if funded and not new:
            take(key, "enter", 0, leader=0, fresh=True, locked_round=None, locked_slot=None,
                 valid_round=None, valid_slot=None, valid_digest=None)
            if key == 0:
                return
            take(key, "timeout", 0, next_round=1)
        n = 1 if new else None
        take(key, "enter", leader=1, fresh=not new, locked_round=n, locked_slot=n,
             valid_round=n, valid_slot=n, valid_digest=sha(pv) if new else None)

    def emitted(key, name):
        # A local broadcast records one first attempt per destination.
        i = 3 if key == OLD else key
        others = set(peer.PEERS) - {i}
        for _ in range(3):
            turn = 0 if funded and key == 0 and name == "empty" else 1
            row = take(key, "send", turn, local_round=turn)
            dest = number(row["peer"])
            check(dest in others, "unexpected or repeated directed send")
            others.remove(dest)
            if name in frames:
                sender, label, phases = frames[name]
                check(sender == i, "wrong frame origin")
                fields(row, frame=label, phases=phases, slots=[1]*len(phases))
                if "valid" in phases:
                    fields(row, valid_digest=sha(pv), valid_round=1)
                sent[key, dest, name] = label
            else:
                # Heartbeats and late relays were dropped at the controller.
                fields(row, phases=[] if name == "empty" else ["decide"],
                       slots=[] if name == "empty" else [1])
                digest(row["frame"])

    def vote(key, phase):
        i = 3 if key == OLD else key
        take(key, phase, slot=1, ballot_digest=sha(ballots[phase][i]))
        if phase == "precommit":
            voters[key].add(i)
        emitted(key, "retry" if key == 3 else f"{phase}-{i}")

    matched = []

    def deliver(src, dst, name):
        i, label, phases = frames[name]
        j = 3 if dst == OLD else dst
        check(sent.pop((src, j, name), None) == label, "missing matching directed send")
        row = take(dst, "accept", peer=i, frame=label, local_round=0 if funded and dst == 0 else 1,
                   phases=phases, slots=[1]*len(phases))
        matched.append((src, dst))
        if "precommit" in phases:
            fields(row, valid_round=1, valid_digest=sha(pv))
            before = sorted(voters[dst])
            voters[dst].add(i)
            after = sorted(voters[dst])
            take(dst, "precommit_support", peer=i, slot=1, frame=label, before=before, after=after,
                 ballot_digest=sha(ballots["precommit"][i]), retained=True, unchanged=before == after)

    for key in (1, 2, OLD):
        enter(key)
        if key == 1:
            take(1, "propose", slot=1, justification_round=None, justification_digest=None)
        else:
            emitted(key, "empty")
            deliver(1, key, "prevote-1")
        vote(key, "prevote")
    for key in (1, 2, OLD):
        if key != 2:
            deliver(2, key, "prevote-2")
        if key != OLD:
            deliver(OLD, key, "prevote-3")
        vote(key, "precommit")
    deliver(OLD, 1, "precommit-3")
    check(next(rows[OLD], None) is None, "extra action in interrupted process")
    restart = decode(regular(root / "restart.json"))
    fields(restart, interrupted_pid=pids[OLD], resumed_pid=pids[3],
           cursor=dict(id=3, height=2, round=1, step="precommit", candidate=1, locked_round=1,
                       locked_candidate=1), cache_removed=True, unchanged_reservation=True,
           conflict_refused=True)
    if funded:
        fields(restart, schema="vertra-station-precommit-v1", peer_signal=int(signal.SIGKILL),
               prevote_qc=sha(pv), reserved_digest=sha(ballots["precommit"][3]))
    else:
        fields(restart, signal=int(signal.SIGKILL), missing_lock_refused=True, corrupt_lock_refused=True)
    enter(3)
    vote(3, "precommit")
    for dest in (1, 2):
        deliver(3, dest, "retry")
    split = [sorted(voters[i]) for i in (1, 2)]
    check(split == [[1, 3], [2, 3]], "unexpected support at restart")
    for src, dst in ((1, 3), (2, 3), (1, 2), (2, 1)):
        deliver(src, dst, f"precommit-{src}")
    for i in ACTIVE:
        check(sorted(voters[i]) == list(ACTIVE), "decision before quorum")
        take(i, "decide", via="votes", slot=1)
        emitted(i, "decide" if i == 1 else "relay")
    enter(0)
    emitted(0, "empty")
    deliver(1, 0, "decide")
    take(0, "decide", via="relay", slot=1)
    emitted(0, "relay")
    check(all(next(it, None) is None for it in rows.values()), "unexpected trailing action")
    return dict(restart=restart, matched_receipts=len(matched), support_after_retry=split,
                duplicate_at=1, first_receipt_at=2, active=list(ACTIVE), late=0, **timers)


def synthetic_scope(root, roster_sha256):
    check(root.is_dir() and not root.is_symlink(), "expected an observation directory")
    roster = regular(root / "roster", 128)
    check(peer.digest(roster) == digest(roster_sha256), "roster approval mismatch")
    check(len({roster[n:n+32] for n in range(0, 128, 32)}) == 4, "repeated roster key")
    scope = peer.proposal_scope(PIN.hex(), 2, roster, {k: successor(k) for k in (1, 2)})
    return roster, scope


def analyze(root, roster_sha256):
    roster, scope = synthetic_scope(root, roster_sha256)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        pair = certificates(root, work, roster, PIN.hex(), target(PIN, 2), successor(1))
        pv, pc = pair[2, "prevote"], pair[2, "precommit"]
        frames = signed_frames(root, work, roster, scope, pv, pc, successor(1))
    observed = trace(root, scope, frames, pv, pc)
    return dict(schema="vertra-precommit-v1", roster_sha256=roster_sha256, committee=PIN.hex(),
                scope=sha(scope), height=2, round=1, slot=1, rounds=[6, 1],
                certificate_pair_sha256=[sha(pair[h, "prevote"] + pair[h, "precommit"]) for h in (1, 2)],
                lock_sha256=sha(pv), precommit_sha256=sha(shares(pc)[3]),
                original_frame=frames["precommit-3"][1], recovered_frame=frames["retry"][1], **observed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("roster_sha256")
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, IndexError, TypeError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.error(str(error) or "incomplete precommit evidence")
