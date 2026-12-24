"""Replay the public staggered precommit capture against an independent roster pin.

Signatures authenticate the frames and votes. The five local process histories
are operator observations. Never compare ticks from two different processes.
"""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from dispatch import check, digest
from measure import number
from observation import _read
import peer
from precommit_report import (ACTIVE, OLD, FrameCheck, decision_evidence, fields, sha,
                               shares, synthetic_scope)
from provision import regular
from resend_trace import parse_log
from synthetic import PIN, successor, target


TIMEOUT_NS = 7_000_000_000


def signed_frames(root, work, roster, scope, lock, pv, pc):
    frames = FrameCheck(root, work, roster, scope)
    chosen = successor(1)
    original = frames.proposal("prevote-1", 1, chosen)
    old = shares(lock)
    for i in ACTIVE:
        lead = [original] if i == 1 else []
        frames.frame(f"prevote-{i}", i, 1, lead + [(peer.PREVOTE, old[i])])

    # There is no prior precommit quorum. Verify the one forwarded share
    # directly, then require that identical record inside both signed frames.
    retry = regular(frames.folder / "retry")
    share = retry[-129:-64]
    check(len(share) == 65 and share[0] == 3, "wrong retry voter")
    frames.verify(3, peer.ROUND + peer.u64(1) + b"\x01" + chosen, share[1:])
    proof, vote = (peer.VALID, lock), (peer.PRECOMMIT, share)
    frames.frame("precommit-3", 3, 1, [proof, (peer.PREVOTE, old[3]), vote])
    frames.frame("retry", 3, 1, [proof, vote])

    # The proposal keeps the old proof when the separate VALID record changes.
    proposal = frames.proposal("r2-prevote-2", 2, chosen, lock)
    prevotes, precommits = shares(pv), shares(pc)
    for i in ACTIVE:
        lead = [proposal] if i == 2 else []
        ballot = (peer.PREVOTE, prevotes[i])
        frames.frame(f"r2-prevote-{i}", i, 2, lead + [proof, ballot])
        frames.frame(f"r2-precommit-{i}", i, 2,
                     lead + [(peer.VALID, pv), ballot, (peer.PRECOMMIT, precommits[i])])
    frames.frame("decide", 1, 2, [(peer.DECIDE, pv + pc)])
    return frames.finish(), share


def process_log(root, key, scope):
    i = 3 if key == OLD else key
    name = "interrupted.jsonl" if key == OLD else f"v{i}.jsonl"
    log = parse_log(_read(root / name, peer.MAX_LOG), i, PIN.hex(), int(i != 0), max_round=2)
    fields(log[0], scope=sha(scope), timeout_ns=TIMEOUT_NS)
    check("precommit_timeout_ns" not in log[0], "unexpected timer override")
    entered = None
    previous = log[0]["monotonic_ns"]
    for row in log:
        now = row["monotonic_ns"]
        number(row["wall_ns"])
        check(now >= row["elapsed_ns"], "invalid local clock origin")
        if row["event"] == "enter":
            entered = row["round"], now
        if entered and row["round"] == entered[0]:
            fields(row, round_elapsed_ns=now - entered[1])
        else:
            check("round_elapsed_ns" not in row, "elapsed time without round entry")
        if row["event"] in (*peer.PHASES, "propose", "decide"):
            check(number(row["cost_ns"]) <= now - previous, "action started before preceding event")
        elif row["event"] == "accept":
            # An ahead event can be logged inside receive(), before acceptance.
            check(number(row["verify_ns"]) <= row["elapsed_ns"], "verification before process start")
        previous = now
    return log


def trace(root, scope, frames, lock, share, pv, pc):
    logs = {key: process_log(root, key, scope) for key in (*peer.PEERS, OLD)}
    check(len({log[0]["pid"] for log in logs.values()}) == 5, "expected five peer processes")
    rows = {key: iter(log[1:]) for key, log in logs.items()}
    sent, matched = set(), []
    proofs = {1: sha(lock), 2: sha(pv)}
    ballots = {(1, "prevote"): shares(lock), (1, "precommit"): {3: share},
               (2, "prevote"): shares(pv), (2, "precommit"): shares(pc)}

    def take(key, event, turn, **expected):
        row = next(rows[key], None)
        check(row is not None, f"missing {event} at {key}")
        fields(row, event=event, round=turn, **expected)
        return row

    def enter(key, turn):
        locked = 1 if turn == 2 or key == 3 else None
        take(key, "enter", turn, leader=turn, fresh=not (key == 3 and turn == 1),
             gather_ns=0 if key else 6_000_000_000, locked_round=locked, locked_slot=locked,
             valid_round=locked, valid_slot=locked, valid_digest=proofs.get(locked))

    def packet(row, phases, turn):
        fields(row, phases=phases, slots=[1]*len(phases))
        if "valid" in phases:
            proof = turn if "precommit" in phases else 1
            fields(row, valid_round=proof, valid_digest=proofs[proof])
        else:
            check("valid_round" not in row and "valid_digest" not in row, "unexpected advertised proof")

    def broadcast(key, turn, *, name=None, dropped=None):
        # Every first attempt has a destination. Dropped snapshots were
        # never forwarded and have no signed body in the public capture.
        i = 3 if key == OLD else key
        others = set(peer.PEERS) - {i}
        label = None
        if name is not None:
            sender, label, phases = frames[name]
            check(sender == i, "wrong sender")
        else:
            phases = dropped
        for _ in range(3):
            row = take(key, "send", turn, local_round=turn, delay_ms=0)
            dest = number(row["peer"])
            check(dest in others, "unexpected or repeated directed send")
            others.remove(dest)
            if label is None:
                label = row["frame"]
                digest(label)
            fields(row, frame=label)
            packet(row, phases, turn)
            if name is not None:
                sent.add((name, dest))

    def accept(key, name, turn, *, local=None):
        i, label, phases = frames[name]
        dest = 3 if key == OLD else key
        check((name, dest) in sent, "missing matching directed send")
        sent.remove((name, dest))
        row = take(key, "accept", turn, peer=i, frame=label, local_round=turn if local is None else local)
        packet(row, phases, turn)
        matched.append((name, dest))

    def support(key, name, turn, before):
        i, label, _ = frames[name]
        accept(key, name, turn)
        return take(key, "precommit_support", turn, peer=i, slot=1, frame=label,
                    ballot_digest=sha(ballots[turn, "precommit"][i]), retained=True, unchanged=False,
                    before=sorted(before), after=sorted([*before, i]))

    def vote(key, phase, turn, name):
        i = 3 if key == OLD else key
        # The unforwarded round-one precommits at 1 and 2 have only a local digest.
        record = ballots[turn, phase].get(i)
        row = take(key, phase, turn, slot=1)
        if record is not None:
            fields(row, ballot_digest=sha(record))
            broadcast(key, turn, name=name)
        else:
            digest(row["ballot_digest"])
            lead = ["propose"] if i == 1 else []
            broadcast(key, turn, dropped=lead + ["valid", "prevote", "precommit"])
        return row["monotonic_ns"] - row["cost_ns"] + TIMEOUT_NS

    for key in (1, 2, OLD):
        enter(key, 1)
        if key == 1:
            take(key, "propose", 1, slot=1, justification_round=None, justification_digest=None)
        else:
            broadcast(key, 1, dropped=[])
            accept(key, "prevote-1", 1)
        vote(key, "prevote", 1, f"prevote-{3 if key == OLD else key}")

    cutoff = {}
    for key in (1, 2, OLD):
        if key != 2:
            accept(key, "prevote-2", 1)
        if key != OLD:
            accept(key, "prevote-3", 1)
        cutoff[key] = vote(key, "precommit", 1, "precommit-3" if key == OLD else None)
    support(1, "precommit-3", 1, [1])

    def timeout(i):
        observed = take(i, "timeout", 1, next_round=2)
        check(observed["monotonic_ns"] >= cutoff[i], "early timeout")
        enter(i, 2)
        broadcast(i, 2, dropped=["valid"])

    timeout(1)
    enter(3, 1)
    vote(3, "precommit", 1, "retry")
    check(("retry", 1) in sent, "missing retry to voter 1")
    stale = [take(1, "stale_precommit", 2, peer=3, reported_round=1, slot=1, voters=[],
                  frame=frames["retry"][1], ballot_digest=sha(share))["round_elapsed_ns"] for _ in range(2)]
    live = support(2, "retry", 1, [2])
    margin = cutoff[2] - live["monotonic_ns"]
    check(min(*stale, margin) > 0, "retry outside the staggered window")
    timeout(2)

    take(2, "propose", 2, slot=1, justification_round=1, justification_digest=proofs[1])
    vote(2, "prevote", 2, "r2-prevote-2")
    proposal, reply = frames["r2-prevote-2"][1], frames["r2-prevote-1"][1]
    take(3, "ahead", 1, peer=2, reported_round=2, frame=proposal)
    accept(3, "r2-prevote-2", 2, local=1)
    take(3, "repeat", 1, peer=2, reported_round=2, frame=proposal)
    accept(1, "r2-prevote-2", 2)
    vote(1, "prevote", 2, "r2-prevote-1")
    take(3, "ahead", 1, peer=1, reported_round=2, frame=reply)
    accept(3, "r2-prevote-1", 2, local=1)
    take(3, "catchup", 1, next_round=2, reports=[[2, 2, proposal], [1, 2, reply]])
    enter(3, 2)
    vote(3, "prevote", 2, "r2-prevote-3")
    accept(2, "r2-prevote-1", 2)
    for i in (1, 2):
        accept(i, "r2-prevote-3", 2)

    for i in ACTIVE:
        vote(i, "precommit", 2, f"r2-precommit-{i}")
    for i in ACTIVE:
        voters = [i]
        for j in ACTIVE:
            if i != j:
                support(i, f"r2-precommit-{j}", 2, voters)
                voters.append(j)
        take(i, "decide", 2, slot=1, via="votes")
        if i == 1:
            broadcast(i, 2, name="decide")
        else:
            broadcast(i, 2, dropped=["decide"])

    enter(0, 0)
    broadcast(0, 0, dropped=[])
    accept(0, "decide", 2, local=0)
    take(0, "decide", 2, slot=1, via="relay")
    broadcast(0, 2, dropped=["decide"])
    check(all(next(it, None) is None for it in rows.values()), "unexpected trailing action")
    return dict(matched_receipts=len(matched), timeout_ns=TIMEOUT_NS, stale_after_entry_ns=stale,
                support_before_deadline_ns=margin, active=list(ACTIVE), late=0)


def analyze(root, roster_sha256):
    roster, scope = synthetic_scope(root, roster_sha256)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        pair, lock = decision_evidence(root, work, roster, PIN.hex(), target(PIN, 2), successor(1), 2)
        pv, pc = pair[2, "prevote"], pair[2, "precommit"]
        frames, share = signed_frames(root, work, roster, scope, lock, pv, pc)
    observed = trace(root, scope, frames, lock, share, pv, pc)
    return dict(schema="vertra-staggered-v1", roster_sha256=roster_sha256, committee=PIN.hex(),
                scope=sha(scope), height=2, round=2, slot=1, rounds=[6, 2],
                certificate_pair_sha256=[sha(pair[h, "prevote"] + pair[h, "precommit"]) for h in (1, 2)],
                lock_sha256=sha(lock), precommit_sha256=sha(share), signed_frames=len(frames),
                original_frame=frames["precommit-3"][1], recovered_frame=frames["retry"][1], **observed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("roster_sha256")
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, IndexError, TypeError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.error(str(error) or "incomplete staggered evidence")
