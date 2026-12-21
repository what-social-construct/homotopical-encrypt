"""Check the four-peer catch-up and interrupted precommit experiment offline.

The input is operator telemetry emitted by the signature-checking peers. A
matching digest identifies the same recorded frame, but these logs alone
cannot authenticate a ballot. Only event order within one process and the
durable reservation observed on reopening are used. There is no common clock
or end-to-end deadline in this experiment.
"""

import argparse
import json
from pathlib import Path

from dispatch import check, digest, read
from measure import ACTIONS, decode, number
from peer import MAX_EVENT, MAX_LOG, PEERS, PHASES, RECORD_NAMES


# A process can send or receive many snapshots between these local steps.
FOLLOW = [("enter", 3), ("timeout", 3), ("enter", 4), ("timeout", 4), ("enter", 5)]
VOTE = [("prevote", 5), ("precommit", 5)]
DECIDE = [("decide", 5)]
SCHEDULE = [
    [[("enter", 3)], [("enter", 3), ("catchup", 3), ("enter", 5)] + VOTE,
     [("enter", 5), ("precommit", 5)] + DECIDE],
    [FOLLOW + [("propose", 5)] + VOTE + DECIDE],
    [FOLLOW + VOTE + DECIDE],
    [[("enter", 5)] + DECIDE],
]


def processes(path, i, committee, height):
    """Split at process startup, preserving append order even if clocks reset."""
    raw = read(path, MAX_LOG)
    check(raw.endswith(b"\n"), "incomplete event log")
    groups = []
    for line in raw.splitlines():
        check(len(line) < MAX_EVENT, "oversized event")
        e = decode(line)
        check(number(e["id"]) == i and number(e["height"]) == height, "wrong event origin")
        for field in ("pid", "round", "monotonic_ns", "elapsed_ns", "wall_ns"):
            number(e[field])
        if e["event"] == "context":
            check(e["committee"] == committee and number(e["timeout_ns"]) > 0, "wrong context")
            digest(e["scope"])
            groups.append([])
        check(groups, "missing process context")
        rows = groups[-1]
        if rows:
            prev = rows[-1]
            delta = e["monotonic_ns"] - prev["monotonic_ns"]
            check(e["pid"] == prev["pid"] and delta >= 0 and
                  e["elapsed_ns"] - prev["elapsed_ns"] == delta, "inconsistent local process clock")
        rows.append(e)
    check(len(groups) == len(SCHEDULE[i]) and len({g[0]["pid"] for g in groups}) == len(groups),
          "wrong restart count or repeated process id")
    for rows, expected in zip(groups, SCHEDULE[i]):
        steps = [(e["event"], e["round"]) for e in rows[1:]
                 if e["event"] not in ("send", "accept", "ahead", "summary")]
        check(steps == expected and rows[0]["round"] == expected[0][1], "wrong reservation sequence")
    return groups


def frame(e, i, proofs):
    """Check metadata that a peer extracts from an authenticated snapshot."""
    j = number(e["peer"])
    check(j in PEERS and j != i, "invalid peer")
    digest(e["frame"])
    phases, slots = e["phases"], e["slots"]
    check(type(phases) is list and type(slots) is list and len(phases) == len(slots) and
          all(p in RECORD_NAMES for p in phases) and len(set(phases)) == len(phases) and
          all(number(s) in (1, 2) for s in slots), "invalid phase records")
    records = dict(zip(phases, slots))
    k, proof = e.get("valid_round"), e.get("valid_digest")
    if "valid" in records:
        check(number(k) in proofs and k <= e["round"] and
              (records["valid"], proof) == proofs[k], "wrong advertised certificate")
    else:
        check(k is None and proof is None, "unexpected certificate fields")
    if "precommit" in records:
        check(k == 5, "precommit lacks backing")
    if "decide" in records:
        check(len(records) == 1, "mixed decision frame")
    for phase, slot in records.items():
        if phase != "valid":
            check(e["round"] == 5 and slot == 2, "wrong round or slot in frame")
    return (e["round"], tuple(phases), tuple(slots), k, proof)


def check_entry(e, i, index, timeout, proofs):
    check(number(e["leader"]) == e["round"] % 4 and number(e["gather_ns"]) < timeout,
          "invalid round entry")
    retry = i == 0 and index == 2
    lock = 5 if retry else (0, 2, None, None)[i]
    slot, proof = proofs.get(lock, (None, None))
    for key in ("locked_round", "valid_round", "locked_slot", "valid_slot"):
        if e[key] is not None:
            number(e[key])
    check(e["fresh"] is (not retry) and e["locked_round"] == e["valid_round"] == lock
          and e["locked_slot"] == e["valid_slot"] == slot and e["valid_digest"] == proof,
          "unexpected entry lock or backing")


def check_jump(e, reports, observed):
    pairs = e["reports"]
    check(number(e["next_round"]) == 5 and sorted(x[0] for x in reports) == [1, 2]
          and type(pairs) is list and len(pairs) == 2 and
          all(type(item) is list and len(item) == 3 and type(item[2]) is str and number(item[0]) in (1, 2)
              and number(item[1]) == 5 for item in pairs) and sorted(pairs) == sorted(reports),
          "catch-up requires two distinct matching reports")
    # Only the second high-water mark makes a two-round jump possible.
    # The first may have been discarded without buffering its contents.
    sender, _, identity = reports[-1]
    check(("accept", sender, identity) in observed, "missing jump-triggering frame")


def analyze(root: Path, committee: str, height: int = 1) -> dict:
    digest(committee)
    check(number(height) > 0, "invalid height")
    logs = [processes(root / f"v{i}/events-{height}.jsonl", i, committee, height) for i in PEERS]
    scopes = {rows[0]["scope"] for groups in logs for rows in groups}
    check(len(scopes) == 1, "different candidate scopes")
    # The two setup locks and the lock at recovery are the only backing
    # certificates in this schedule. Peers 2 and 3 start without a cache.
    proofs = {}
    for r, slot, rows in [(0, 1, logs[0][0]), (2, 2, logs[1][0]), (5, 2, logs[0][2])]:
        proof = next(e for e in rows if e["event"] == "enter")["valid_digest"]
        digest(proof)
        proofs[r] = (slot, proof)
    check(len({v[1] for v in proofs.values()}) == 3, "reused certificate digest")
    sent, received = {}, {}
    trapped = set()
    resumed_delivery = False
    reports, ballots, via = [], {}, {}
    ballot_events = 0
    timeouts = [0] * 4
    for i, groups in enumerate(logs):
        for index, rows in enumerate(groups):
            timeout = rows[0]["timeout_ns"]
            entry = None
            inbound = set()
            emitted = set()
            observed = set()
            for e in rows[1:]:
                kind, r, now = e["event"], e["round"], e["monotonic_ns"]
                if kind == "enter":
                    entry = e
                    check_entry(e, i, index, timeout, proofs)
                check(entry is not None, "event before entry")
                local = entry["round"]
                if r == local:
                    check(number(e["round_elapsed_ns"]) == now - entry["monotonic_ns"],
                          "inconsistent local round clock")
                else:
                    check(kind in ("send", "accept"), "event outside current round")
                if kind == "timeout":
                    check(number(e["next_round"]) == r + 1 and e["round_elapsed_ns"] >= timeout,
                          "premature or skipped timeout")
                    timeouts[i] += 1
                elif kind == "ahead":
                    check(i == 0 and index == 1 and r == 3 and number(e["peer"]) in (1, 2)
                          and number(e["reported_round"]) == 5, "unexpected future report")
                    digest(e["frame"])
                    reports.append([e["peer"], 5, e["frame"]])
                elif kind == "catchup":
                    check_jump(e, reports, observed)
                elif kind in ("send", "accept"):
                    metadata = frame(e, i, proofs)
                    j = e["peer"]
                    check(number(e["local_round"]) == local, "wrong link observation round")
                    link = (kind, j, e["frame"])
                    check(link not in observed, "duplicate frame observation in one process")
                    observed.add(link)
                    if kind == "send":
                        check(number(e["delay_ms"]) <= 60000 and r <= local, "invalid send")
                        check(all(p == "valid" or p in emitted for p in e["phases"]),
                              "send before local emission")
                        key = (i, j, e["frame"])
                        check(sent.setdefault(key, metadata) == metadata, "changed send metadata")
                        if i == 0 and index < 2:
                            trapped.add(key)
                    else:
                        number(e["verify_ns"])
                        check(r == 5 and j != 3 and (local == 5 or (i == 0 and index == 1)),
                              "unexpected delivery outside round five")
                        if local == 3:
                            check(len(reports) == 2 and reports[-1] == [j, 5, e["frame"]],
                                  "premature delivery before the two-report jump")
                        if i == 3:
                            check(e["phases"] == ["decide"], "late peer received a non-decision")
                        key = (j, i, e["frame"])
                        check(received.setdefault(key, metadata) == metadata, "changed receipt metadata")
                        inbound.update((j, p, e.get("valid_round")) for p in e["phases"])
                elif kind == "summary":
                    check(i == 1 and r == 5 and ("propose" not in emitted) and
                          (e["peer"], "valid", e["valid_round"]) in inbound and
                          proofs.get(e["valid_round"]) == (e["slot"], e["valid_digest"]),
                          "unmatched applied certificate")
                elif kind in ACTIONS:
                    check(number(e["slot"]) == 2 and number(e["cost_ns"]) <= e["round_elapsed_ns"],
                          "wrong local action")
                    if kind == "propose":
                        check(0 < entry["gather_ns"] <= e["round_elapsed_ns"] - e["cost_ns"] and
                              number(e["justification_round"]) == 2 and
                              e["justification_digest"] == proofs[2][1], "wrong proposal evidence or timing")
                    elif kind in PHASES:
                        ballot = e["ballot_digest"]
                        digest(ballot)
                        ballot_events += 1
                        check(ballots.setdefault((i, kind), ballot) == ballot, "changed retry ballot")
                        if kind == "prevote" and i != 1:
                            check((1, "propose", 2) in inbound, "missing backed proposal")
                        if kind == "precommit" and i == 0 and index == 1:
                            check({j for j, p, _ in inbound if p == "prevote"} == {1, 2},
                                  "missing incoming prevotes before the interrupted precommit")
                        if kind == "precommit" and i in (1, 2):
                            check(any(p == "valid" and k == 5 for _, p, k in inbound),
                                  "missing round-five backing from the restarted signer")
                            resumed_delivery |= (0, "precommit", 5) in inbound
                    else:
                        via[i] = e["via"]
                        if via[i] == "votes":
                            check(i != 3 and {j for j, p, _ in inbound if p == "precommit"}
                                  == {0, 1, 2} - {i}, "missing decision shares")
                        else:
                            check(via[i] == "relay" and any(p == "decide" for _, p, _ in inbound),
                                  "missing relayed decision")
                    emitted.add(kind)

    for j, r, identity in reports:
        record = sent.get((j, 0, identity))
        check(record and record[0] == r and "decide" not in record[1] and record[3] in (None, 2),
              "unmatched catch-up report")
    check(all(sent.get(link) == fields for link, fields in received.items()), "unmatched received frame")
    check(trapped.isdisjoint(received), "delivery from the interrupted process")
    check(resumed_delivery, "missing delivery after reopening")
    check("votes" in via.values(), "expected at least one locally assembled decision")
    check(len(set(ballots.values())) == 6, "expected six distinct ballot digests")
    return dict(schema="vertra-catchup-v1", committee=committee, scope=scopes.pop(), height=height,
                round=5, slot=2, process_counts=list(map(len, logs)), timeout_counts=timeouts,
                reports=sorted(reports), matched_frames=len(received), ballot_events=ballot_events,
                distinct_ballots=len(ballots), repeated_precommit_digest=ballots[0, "precommit"],
                via=[via[i] for i in PEERS], deadline_ns=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("--height", type=int, default=1)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(**vars(args)), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
