"""Check the second-height prevote retry against a separately verified share digest.

Use five local event orders, the interruption boundary and matching directed
frames. No clock is compared across processes. The signer check supplies the
reservation digest. The operator logs alone cannot prove what was on disk.
"""

import argparse
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path

from dispatch import check, digest, read
from measure import ACTIONS, decode, number
from peer import MAX_EVENT, MAX_LOG, PEERS, PHASES


ACTIVE = (1, 2, 3)
LINK = ("send", "accept")


def _load(path, i, committee, start):
    return parse_log(read(path, MAX_LOG), i, committee, start, max_round=1)


def parse_log(raw, i, committee, start, *, max_round):
    check(raw.endswith(b"\n"), "incomplete peer trace")
    rows = []
    for line in raw.splitlines():
        check(len(line) < MAX_EVENT, "oversized event")
        row = decode(line)
        check(number(row["id"]) == i and number(row["height"]) == 2 and number(row["round"]) <= max_round,
              "wrong validator, height or round")
        pid, now, elapsed = (number(row[k]) for k in ("pid", "monotonic_ns", "elapsed_ns"))
        if not rows:
            check(row["event"] == "context" and row["round"] == start and row["committee"] == committee
                  and pid > 0 and number(row["timeout_ns"]) > 0, "wrong peer context")
            digest(row["scope"])
        else:
            check(row["event"] != "context" and pid == rows[0]["pid"] and now >= rows[-1]["monotonic_ns"]
                  and now - rows[0]["monotonic_ns"] == elapsed - rows[0]["elapsed_ns"],
                  "unexpected restart or local clock change")
        rows.append(row)
    return rows


def _path(rows, i, interrupted, reserved, partial):
    steps = [(e["event"], e["round"]) for e in rows[1:] if e["event"] not in LINK]
    if i == 0:
        check(steps in ([("enter", 0), ("decide", 1)],
                        [("enter", 0), ("propose", 0), ("prevote", 0), ("decide", 1)]),
              "unexpected late relay path")
    elif i == 3 and not interrupted:
        check(steps == [("enter", 1), ("prevote", 1), ("precommit", 1), ("decide", 1)]
              and rows[1]["event"] == "enter" and rows[2]["event"] == "prevote"
              and rows[2]["ballot_digest"] == reserved, "missing or changed immediate reservation retry")
    else:
        start = [("enter", 0), ("timeout", 0), ("enter", 1)]
        actions = [] if interrupted else [(p, 1) for p in (ACTIONS if i == 1 else ACTIONS[1:])]
        if partial and interrupted:
            actions = [("prevote", 1)]
        if partial and i == 1:
            actions.insert(2, ("duplicate_prevote", 1))
        check(steps == start + actions, "unexpected first-process actions")


def _packet(e, local, interrupted, partial):
    """The two-slot exercise uses only slot one and a single round-one QC."""
    i, peer, r = e["id"], number(e["peer"]), e["round"]
    check(peer in PEERS and i != peer and number(e["local_round"]) == local, "wrong directed link")
    check(i == 0 or local == 1, "active link before the first timeout")
    sending = e["event"] == "send"
    src, dst = (i, peer) if sending else (peer, i)
    check(r == local or (not sending and i == 0 and e["phases"] == ["decide"] and r == 1),
          "wrong wire round")
    label = e["frame"]
    digest(label)
    phases, slots = e["phases"], e["slots"]
    check(type(phases) is list and type(slots) is list and len(slots) == len(phases)
          and all(number(s) == 1 for s in slots), "wrong snapshot slots")
    proposal = ["propose"] if src == r else []
    check(phases in ([], proposal + ["prevote"], proposal + ["valid", "prevote", "precommit"], ["decide"]),
          "invalid snapshot contents")
    if "valid" in phases:
        check(number(e["valid_round"]) == r == 1, "wrong quorum round")
        digest(e["valid_digest"])
    else:
        check("valid_round" not in e and "valid_digest" not in e, "unexpected certificate metadata")
    if interrupted:
        if partial:
            check(not sending or (dst == 1 and phases == ["prevote"]), "unexpected initial delivery")
        else:
            check(not sending or (r == 1 and not phases), "interrupted peer sent more than a heartbeat")
        check("valid" not in phases and "decide" not in phases, "certificate before interrupted reservation")
    return (src, dst, label), (src, r, phases, slots, e.get("valid_digest"))


class Exchange:
    """The same inbound frame can be logged by both incarnations of peer 3."""

    def __init__(self, *, partial=False):
        self.partial = partial
        self.original_send = {}
        self.graph = TopologicalSorter()
        self.frames = {}
        self.sent = {}
        self.receipts = []
        self.signatures = set()
        self.certificates = set()
        self.delivered = set()

    def process(self, rows, reserved, *, interrupted=False):
        i, pid = rows[0]["id"], rows[0]["pid"]
        _path(rows, i, interrupted, reserved, self.partial)
        local, emitted, accepted, seen = None, set(), set(), set()
        for n, e in enumerate(rows[1:], 1):
            vertex = i, pid, n
            self.graph.add(vertex, (i, pid, n - 1))
            kind, r = e["event"], e["round"]
            if kind == "enter":
                fresh = i != 3 or interrupted
                check(e["fresh"] is fresh and number(e["leader"]) == r and
                      all(e[k] is None for k in ("locked_round", "locked_slot", "valid_round",
                                                "valid_slot", "valid_digest")), "wrong entry or retained evidence")
                local, entry = r, e["monotonic_ns"]
            check(local is not None, "event before peer entry")
            if kind in LINK:
                link, identity = _packet(e, local, interrupted, self.partial)
                src, dst, frame = link
                check(self.frames.setdefault(frame, identity) == identity, "changed frame identity")
                phases = e["phases"]
                if "valid" in phases:
                    self.certificates.add(e["valid_digest"])
                if kind == "send":
                    sends = self.original_send if self.partial and interrupted else self.sent
                    check(link not in sends and all(p == "valid" or (p, r) in emitted for p in phases),
                          "duplicate send or send before local emission")
                    sends[link] = vertex
                else:
                    check(link not in seen and ("decide", 1) not in emitted, "duplicate or late acceptance")
                    check("decide" not in phases or i == 0, "unexpected relay")
                    seen.add(link)
                    self.receipts.append((link, vertex))
                    accepted.update((src, r, p) for p in phases)
                    if src == 3 and "prevote" in phases:
                        self.delivered.add(dst)
                continue
            if kind == "duplicate_prevote":
                check(self.partial and i == 1 and number(e["peer"]) == 3 and number(e["slot"]) == 1
                      and e["ballot_digest"] == reserved and e["unchanged"] is True
                      and list(map(number, e["voters"])) == [1, 3]
                      and (3, 1, e["frame"]) in seen and (3, 1, "prevote") in accepted
                      and not any(src == 2 for src, _, _ in accepted), "invalid repeated prevote")
                self.duplicate = (3, 1, e["frame"]), vertex
            if kind == "decide" and i == 0:
                local = 1
            check(r == local, "event outside local round")
            if kind == "timeout":
                check(number(e["next_round"]) == 1 and e["monotonic_ns"] - entry >= rows[0]["timeout_ns"],
                      "early timeout or wrong next turn")
            if kind in ACTIONS:
                check(number(e["slot"]) == 1, "wrong action slot")
                if kind in PHASES:
                    ballot = digest(e["ballot_digest"])
                    if interrupted:
                        check(e["ballot_digest"] == reserved and (1, 1, "propose") in accepted,
                              "original prevote lacks proposal or differs from reservation")
                    else:
                        check(ballot not in self.signatures, "repeated ballot identity")
                        self.signatures.add(ballot)
                if kind == "prevote" and i == 2:
                    check((1, 1, "propose") in accepted, "missing proposal at voter two")
                if kind == "precommit":
                    check(all((j, 1, "prevote") in accepted for j in ACTIVE if i != j)
                          or any(p == "valid" for _, _, p in accepted), "missing prevote support")
                if kind == "decide":
                    if i == 0:
                        check(e["via"] == "relay" and any(p == "decide" for _, _, p in accepted),
                              "missing decision relay")
                    else:
                        check(e["via"] == "votes" and all((j, 1, "precommit") in accepted
                              for j in ACTIVE if j != i), "missing decision votes")
                emitted.add((kind, r))
        if interrupted:
            check((1, 1, "propose") in accepted, "missing original proposal before interruption")

    def reconcile(self, original, resumed):
        # The reservation bridges the processes. Receipt of the original
        # proposal does not populate the replacement's volatile voting pool.
        self.graph.add((3, resumed[0]["pid"], 0), (3, original[0]["pid"], len(original) - 1))
        for link, receipt in self.receipts:
            sends = self.original_send if link in self.original_send else self.sent
            check(link in sends, "missing matching directed send")
            self.graph.add(receipt, sends[link])
        if self.partial:
            self.order_handoff((3, resumed[0]["pid"], 0))
        try:
            self.graph.prepare()
        except CycleError as error:
            raise ValueError("impossible send and receipt order") from error
        check(len(self.certificates) == 1 and self.delivered == {1, 2}, "inconsistent quorum or missing retry")

    def order_handoff(self, restart):
        """Two equal frames, two senders' processes, one receiving process."""
        first, duplicate = self.duplicate
        second = (3, 2, first[2])
        heard = dict(self.receipts)
        check(set(self.original_send) == {first} and first in self.sent and second in self.sent
              and first in heard and second in heard, "missing original or recovered delivery")
        # The controller waits for each named receipt before opening the
        # next link. No process clock is compared with another.
        self.graph.add(restart, heard[first])
        self.graph.add(duplicate, self.sent[first])
        for (src, dst, _), vertex in self.sent.items():
            if {src, dst} == {2, 3}:
                self.graph.add(vertex, duplicate)
            if {src, dst} == {1, 2}:
                self.graph.add(vertex, heard[second])


def analyze(root: Path, committee: str, reserved_digest: str, *, partial=False):
    digest(committee)
    digest(reserved_digest)
    original = _load(root / "v3/interrupted-2.jsonl", 3, committee, 0)
    traces = [_load(root / f"v{i}/events-2.jsonl", i, committee, int(i == 3)) for i in PEERS]
    resumed = traces[3]
    scope = original[0]["scope"]
    check(all(rows[0]["scope"] == scope for rows in traces), "committee or proposal scope changed")
    check(original[0]["pid"] != resumed[0]["pid"], "same process reported as replacement")
    exchange = Exchange(partial=partial)
    exchange.process(original, reserved_digest, interrupted=True)
    for rows in traces:
        exchange.process(rows, reserved_digest)
    exchange.reconcile(original, resumed)
    schema = "vertra-handoff-trace-v1" if partial else "vertra-resend-v1"
    return dict(schema=schema, committee=committee, height=2, round=1, slot=1, scope=scope,
                restarted=3, interrupted_pid=original[0]["pid"], resumed_pid=resumed[0]["pid"],
                reserved_digest=reserved_digest, resumed_digest=resumed[2]["ballot_digest"],
                interrupted_heartbeats=sum(e["event"] == "send" and not e["phases"] for e in original),
                proposal_frame=next(e["frame"] for e in original if e["event"] == "accept"
                                    and "propose" in e["phases"]),
                active=list(ACTIVE), ballot_events=6, late_prevote=len(exchange.signatures) == 7,
                via=["relay", "votes", "votes", "votes"], matched_receipts=len(exchange.receipts),
                prevote_qc=next(iter(exchange.certificates)), resend_recipients=sorted(exchange.delivered))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("reserved_digest")
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(**vars(args)), indent=2))
    except (KeyError, IndexError, TypeError, OSError, ValueError) as error:
        parser.error(str(error))
