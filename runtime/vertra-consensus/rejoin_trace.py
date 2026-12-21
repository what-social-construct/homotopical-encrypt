"""Check the second-height peer observations using only each log's local order.

A station restart before peer launch leaves one measured peer process.
Only the first verified copy counts toward progress. The separate socket
diagnostics cover discarded traffic and repeated copies. The operator
supplies the earlier frame identities in stale.json.
"""

import argparse
import json
from pathlib import Path

from dispatch import check, digest, read
from entry import initial
from measure import ACTIONS, decode, number
from peer import MAX_EVENT, MAX_LOG, PEERS, PHASES, RECORD_NAMES


ACTIVE = (1, 2, 3)
LINK = ("send", "accept")
DIAGNOSTICS = ("discard", "repeat")


def _rows(path, i, pin, scope):
    raw = read(path, MAX_LOG)
    check(raw.endswith(b"\n"), "incomplete height-two trace")
    rows = []
    for line in raw.splitlines():
        check(len(line) < MAX_EVENT, "oversized event")
        e = decode(line)
        check(number(e["id"]) == i and number(e["height"]) == 2
              and (number(e["round"]) <= 1 or e["event"] in DIAGNOSTICS),
              "wrong event origin or round")
        check(i == 3 or e["event"] not in DIAGNOSTICS, "unexpected diagnostic source")
        pid, now, elapsed = (number(e[k]) for k in ("pid", "monotonic_ns", "elapsed_ns"))
        if rows:
            check(e["event"] != "context" and pid == rows[0]["pid"] and now >= rows[-1]["monotonic_ns"]
                  and now - rows[0]["monotonic_ns"] == elapsed - rows[0]["elapsed_ns"],
                  "expected one ordered peer process per station")
        else:
            check(e["event"] == "context" and e["round"] == 0 and e["committee"] == pin
                  and e["scope"] == scope and number(e["timeout_ns"]) > 0, "wrong height-two scope")
        rows.append(e)
    return [e for e in rows if e["event"] not in DIAGNOSTICS]


def _path(rows, i):
    steps = [(e["event"], e["round"]) for e in rows[1:] if e["event"] not in (*LINK, "ahead")]
    if i == 0:
        # The late proposer can cast at zero while its decision relay is in flight.
        check(steps in ([("enter", 0), ("decide", 1)],
                        [("enter", 0), ("propose", 0), ("prevote", 0), ("decide", 1)]),
              "unexpected late proposer path")
    else:
        advance = "catchup" if i == 3 else "timeout"
        actions = ACTIONS if i == 1 else ACTIONS[1:]
        check(steps == [("enter", 0), (advance, 0), ("enter", 1)] + [(p, 1) for p in actions],
              "unexpected active peer path")


def _events(rows, i, old, signatures, frames, sent, received):
    """Check local vote readiness and index every observed directed delivery."""
    _path(rows, i)
    local, emitted, accepted, ahead = None, set(), set(), set()
    for index, e in enumerate(rows[1:], 1):
        kind, r = e["event"], e["round"]
        if kind == "enter":
            check(initial(e) is None, "nonempty initial lock or eligible pool")
            local, entry = r, e["monotonic_ns"]
        check(local is not None, "missing peer entry")
        if kind in LINK:
            check(number(e["local_round"]) == local and local <= r <= local + 1, "incorrect wire round")
        elif kind == "decide" and i == 0:
            local = r
        else:
            check(r == local, "wrong local round")
        if kind == "timeout":
            check(number(e["next_round"]) == 1 and e["monotonic_ns"] - entry >= rows[0]["timeout_ns"],
                  "premature or incorrect timeout")
        elif kind == "catchup":
            check(number(e["next_round"]) == 1 and type(e["reports"]) is list, "wrong jump")
            for witness in e["reports"]:
                check(type(witness) is list and len(witness) == 3 and number(witness[0]) in (1, 2)
                      and number(witness[1]) == 1 and witness[2] not in old, "stale or malformed jump witness")
                digest(witness[2])
        elif kind == "ahead" or kind in LINK:
            j, label = number(e["peer"]), e["frame"]
            digest(label)
            check(j in PEERS and i != j and label not in old, "stale frame or wrong sender")
            if kind == "ahead":
                check(r == 0 and number(e["reported_round"]) == 1 and j not in ahead
                      and index + 1 < len(rows), "repeated or invalid high-water mark")
                following = rows[index + 1]
                check(following["event"] == "accept" and following["peer"] == j
                      and following["round"] == 1 and following["frame"] == label, "unmatched high-water mark")
                ahead.add(j)
                continue
            sending = kind == "send"
            a, b = (i, j) if sending else (j, i)
            phases, slots = e["phases"], e["slots"]
            check(type(phases) is list and type(slots) is list and len(phases) == len(slots)
                  and all(p in RECORD_NAMES for p in phases) and len(set(phases)) == len(phases)
                  and all(number(s) == 1 for s in slots), "wrong frame records")
            if "valid" in phases:
                check(number(e["valid_round"]) == r == 1 and "precommit" in phases,
                      "unexpected advertised evidence")
                digest(e["valid_digest"])
            else:
                check("valid_digest" not in e and "valid_round" not in e and "precommit" not in phases,
                      "missing or unannounced certificate")
            identity = (a, r, phases, slots, e.get("valid_round"), e.get("valid_digest"))
            check(frames.setdefault(label, identity) == identity, "changed frame identity")
            link = a, b, label
            table = sent if sending else received
            check(link not in table, "duplicate link observation")
            table.add(link)
            if sending:
                check(r == local and all(p == "valid" or (p, r) in emitted for p in phases),
                      "send before emission")
            else:
                check((r == local or j in ahead or phases == ["decide"]) and ("decide", 1) not in emitted,
                      "unexpected early or late acceptance")
                if "decide" in phases:
                    check(i == 0 and phases == ["decide"], "unexpected decision relay")
                accepted.update((j, r, p) for p in phases)
        elif kind in ACTIONS:
            check(number(e["slot"]) == 1, "wrong local ballot slot")
            if kind in PHASES:
                label = e["ballot_digest"]
                digest(label)
                check(label not in old and label not in signatures, "reused ballot")
                signatures.add(label)
            if kind == "prevote" and i != r % 4:
                check((1, 1, "propose") in accepted, "missing current proposal")
            if kind == "precommit":
                check(all((j, 1, "prevote") in accepted for j in ACTIVE if j != i) or
                      any(p == "valid" for _, _, p in accepted), "missing prevote evidence")
            if kind == "decide":
                if i == 0:
                    check(e["via"] == "relay" and any(p == "decide" for _, _, p in accepted),
                          "missing late relay")
                else:
                    check(e["via"] == "votes" and all((j, 1, "precommit") in accepted
                          for j in ACTIVE if j != i), "missing decision votes")
            emitted.add((kind, r))


def _jump(rows, marker):
    """The first accepted marker separates the two verified high-water marks."""
    before = []
    for e in rows:
        if e["event"] == "catchup":
            jump = e
            break
        if e["event"] == "accept" and (e["round"] == 1 or e["peer"] != 2):
            before.append(e)
    check([(e["peer"], e["round"]) for e in before] == [(2, 1), (1, 0), (1, 1)]
          and all(e["local_round"] == 0 and e["phases"] == [] for e in before)
          and before[1]["frame"] == marker, "missing or misplaced round-zero marker and reports")
    reports = [[e["peer"], 1, e["frame"]] for e in (before[0], before[2])]
    check(jump["reports"] == reports, "jump did not use the two current reports")
    return [dict(sender=i, round=r, frame=label) for i, r, label in reports]


def analyze(root: Path, pin: str, stale: dict):
    digest(pin)
    scope = stale["scope"]
    check(stale["schema"] == "vertra-stale-v1" and stale["committee"] == pin
          and number(stale["source_height"]) == 1 and number(stale["height"]) == 2
          and digest(stale["source_scope"]) != digest(scope), "wrong replay context")
    for key, turn in (("reports", 5), ("controls", 0)):
        check([(number(e["sender"]), number(e["round"])) for e in stale[key]] == [(2, turn), (1, turn)],
              "wrong replay sources")
    excluded = [e["frame"] for e in stale["reports"]] + [stale["voted_frame"]]
    controls = {e["sender"]: e["frame"] for e in stale["controls"]}
    old = excluded + [stale["ballot_digest"]]
    check(len({digest(v) for v in old + list(controls.values())}) == 6, "repeated replay identities")
    traces = [_rows(root / f"v{i}/events-2.jsonl", i, pin, scope) for i in PEERS]
    signatures, frames, sent, received = set(), {}, set(), set()
    for i, rows in enumerate(traces):
        _events(rows, i, set(old), signatures, frames, sent, received)
    check(received <= sent, "missing matching directed send")
    for label, (sender, r, phases, *_) in frames.items():
        if sender in controls and r == 0 and not phases:
            check(controls[sender] == label, "different signed round-zero heartbeat")
    reports = _jump(traces[3], controls[1])
    return dict(schema="vertra-rejoin-v1", committee=pin, height=2, scope=scope, round=1, slot=1,
                receiver=3, advances={"1": "timeout", "2": "timeout", "3": "catchup"},
                reports=reports, marker=dict(sender=1, round=0, frame=controls[1]),
                excluded_frames=excluded, active=list(ACTIVE), ballot_events=6,
                late_prevote=len(signatures) == 7, via=["relay", "votes", "votes", "votes"],
                matched_receipts=len(received))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    args = parser.parse_args()
    try:
        stale = decode(read(args.root / "stale.json", 64 * 1024))
        print(json.dumps(analyze(args.root, args.committee, stale), indent=2))
    except (ValueError, TypeError, KeyError, IndexError, OSError) as error:
        parser.error(str(error))
