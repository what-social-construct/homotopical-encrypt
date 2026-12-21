"""Compare two successive catch-up steps with the three-level restart schedule.

The peer verifies signed frames. These operator logs can correlate first attempts,
verified high-water marks and retained digests, but cannot prove message origin,
a physical partition or future delivery. Every timed local interval stays within
one process. The final voting interval begins at proposer 1's entry to round 5.
"""

import argparse
import json
from pathlib import Path

from catchup import frame
from dispatch import check, digest, read
from entry import finish_status, initial, one, stamp, timed_summary
from heal import ACTIVE, FINAL, SETUP, ordered
from measure import ACTIONS, MS, assess_round, decode, interval, links, maximum, number, segment, skew
from peer import MAX_LOG, PEERS, PHASES


STEPS = [
    [("enter", 3), ("ahead", 3), ("ahead", 3), ("catchup", 3), ("enter", 4),
     ("ahead", 4), ("catchup", 4), ("enter", 5)] + FINAL,
    [("enter", 4), ("timeout", 4), ("enter", 5), ("propose", 5)] + FINAL,
    [("enter", 5)] + FINAL,
    [("enter", 5), ("decide", 5)],
]


def bounds(s, f, dc, r, a, d, p, first_gather, gather, short, long, drift):
    """Estimated upper durations include local measurement error. Timers are nominal."""
    j = f + dc + r
    first = s + j
    upper = s + short + drift + r
    budget = j + gather + drift + 4 * p + 3 * d
    margins = dict(first_jump_margin_ns=short - drift - first,
                   quiet_margin_ns=first_gather - (upper + j + drift),
                   high_expiry_margin_ns=long - (upper + short + drift),
                   gather_margin_ns=gather - drift - (j + a + d),
                   expiry_margin_ns=short - drift - budget)
    fits = first_gather <= long and all(
        v >= 0 if k == "gather_margin_ns" else v > 0 for k, v in margins.items())
    return dict(first_entry_bound_ns=first, proposer_entry_bound_ns=upper, join_bound_ns=j,
                round_bound_ns=budget, deadline_ns=budget if fits else None,
                total_deadline_ns=upper + budget if fits else None, **margins)


def process(path, i, committee, height, error):
    """Check the isolated preparation and exact sequence in the deciding incarnation."""
    rows, _, ambiguous = segment(path, i, committee, height, 2, 5, error)
    # segment validates the complete bounded log. Check the earlier process
    # separately so a repeated signature or restart cannot fill a missing step.
    full = [decode(line) for line in read(path, MAX_LOG).splitlines()]
    setup = full[:-len(rows)]
    check(not ambiguous and full[-len(rows):] == rows, "ambiguous restart trace")
    check([(e["event"], e["round"]) for e in setup] ==
          ([("context", 3)] + SETUP[:2*i+1] if i in ACTIVE else []), "wrong isolated setup")
    check(rows[0]["round"] == (3 + i if i in ACTIVE else 5), "unexpected restart round")
    check([(e["event"], e["round"]) for e in rows[1:] if e["event"] not in
           ("send", "accept", "summary")] == STEPS[i], "wrong post-restart schedule")
    if setup:
        check(setup[0]["pid"] != rows[0]["pid"], "expected a different process on restart")
    for group in (setup, rows):
        entry = None
        for e in group[1:]:
            kind = e["event"]
            if kind == "enter":
                entry = e
                initial(entry)
                check(number(e["gather_ns"]) < group[0]["timeout_ns"], "invalid gather timer")
            check(entry is not None, "missing local entry")
            if kind in ("send", "accept"):
                check(number(e["local_round"]) == entry["round"], "inconsistent link round")
            else:
                check(e["round"] == entry["round"], "unexpected local round")
            if e["round"] == entry["round"]:
                check(number(e["round_elapsed_ns"]) == stamp(e) - stamp(entry), "invalid round time")
            if kind == "timeout":
                check(number(e["next_round"]) == e["round"] + 1 and
                      e["round_elapsed_ns"] >= group[0]["timeout_ns"], "invalid local timeout")
            if kind in ACTIONS:
                check(e["slot"] == 2 and e["cost_ns"] <= e["round_elapsed_ns"], "wrong action")
                if kind in PHASES:
                    digest(e["ballot_digest"])
    return setup, rows


def jumps(traces, errors, drift):
    """Identify three reports and the two pairs selected from their per-key maxima."""
    rows = traces[0]
    marks = [e for e in rows if e["event"] == "ahead"]
    check([(number(e["peer"]), number(e["reported_round"])) for e in marks] ==
          [(2, 5), (1, 4), (1, 5)], "wrong signed report sequence")
    high, middle, latest = marks
    check(stamp(high) < stamp(middle) < stamp(latest), "report receipts are not strictly ordered")
    check(not any(a["event"] == "accept" and a["peer"] == 2 and a["local_round"] < 5
                  for a in rows), "early repeat of the high report")
    samples, work = [], []
    for e in marks:
        i, r = e["peer"], e["reported_round"]
        digest(e["frame"])
        sent = [s for s in traces[i] if s["event"] == "send" and s["peer"] == 0 and
                s["round"] == r and s["frame"] == e["frame"]]
        check(len(sent) == 1 and sent[0]["phases"] == ([] if i == 2 else ["valid"])
              and sent[0].get("valid_round") == (None if i == 2 else 2), "unmatched signed report")
        attempt = sent[0]
        local, remote = one(traces[i], "enter", r), one(rows, "enter", e["round"])
        check(ordered(remote, attempt, errors), "report sent before both entries")
        wait = min(stamp(attempt) - stamp(local) + drift, interval(remote, attempt, errors)[1])
        transit = interval(attempt, e, errors)
        check(0 < attempt["delay_ms"] * MS <= transit[1], "invalid delayed report")
        samples.append(dict(sender=i, round=r, frame=e["frame"], delay_ms=attempt["delay_ms"],
                            wait_ns=wait, transit_ns=transit, observed_ns=stamp(e) - stamp(rows[1])))
    for mark in (middle, latest):
        r = mark["reported_round"]
        jump = one(rows, "catchup", r - 1)
        claims = jump["reports"]
        check(number(jump["next_round"]) == r and type(claims) is list and len(claims) == 2 and
              all(type(x) is list and len(x) == 3 and number(x[0]) in (1, 2)
                  and number(x[1]) in (4, 5) and type(x[2]) is str for x in claims) and
              sorted(claims) == [[1, r, mark["frame"]], [2, 5, high["frame"]]],
              "jump does not retain the same distinct high sender")
        # A delayed copy at the current round is harmless. A different
        # accepted future frame would leave the first crossing ambiguous.
        trigger = [a for a in rows if a["event"] == "accept" and a["local_round"] == r - 1
                   and a["round"] > a["local_round"]]
        check(len(trigger) == 1 and trigger[0]["peer"] == 1 and trigger[0]["frame"] == mark["frame"]
              and rows.index(mark) < rows.index(trigger[0]) < rows.index(jump),
              "missing authenticated jump trigger")
        work.append(stamp(one(rows, "enter", r)) - stamp(mark))
    return samples, work


def evidence(logs, traces, entries):
    """The intermediate VALID changes the eligible pool while the old lock survives."""
    old, new = initial(traces[0][1]), initial(traces[1][1])
    check(old and new and old[:2] == (0, 1) and new[:2] == (2, 2), "wrong retained evidence")
    for i in PEERS:
        for e in logs[i][0] + traces[i]:
            if e["event"] != "enter":
                continue
            pool = new if i == 0 and e["round"] == 5 else (old, new, None, None)[i]
            check((e["locked_round"], e["locked_slot"]) == ((0, 1), (2, 2), (None, None),
                  (None, None))[i] and initial(e) == pool, "jump changed the lock or wrong certificate pool")
    offer = one(traces[1], "propose", 5)
    start = stamp(offer) - offer["cost_ns"]
    check(start >= stamp(entries[1]) + entries[1]["gather_ns"] and
          number(offer["justification_round"]) == 2 and offer["justification_digest"] == new[2],
          "wrong proposal timing or evidence")
    certs = {e["valid_digest"] for rows in traces.values() for e in rows
             if e["event"] == "send" and "precommit" in e["phases"]}
    check(len(certs) == 1, "inconsistent final prevote certificate")
    proofs = {0: old[1:], 2: new[1:], 5: (2, certs.pop())}
    check(len({digest(v[1]) for v in proofs.values()}) == 3, "reused certificate digest")
    frames = {}
    for i, rows in traces.items():
        emitted, received = set(), set()
        for e in rows:
            kind, r = e["event"], e["round"]
            if kind in ACTIONS:
                emitted.add(kind)
            if kind in ("send", "accept"):
                src = i if kind == "send" else e["peer"]
                identity = src, frame(e, i, proofs)
                check(frames.setdefault(e["frame"], identity) == identity, "changed signed frame identity")
                if kind == "send":
                    check(r == e["local_round"] and all(p == "valid" or p in emitted for p in e["phases"]),
                          "send before emission")
                else:
                    check("decide" not in emitted and e["peer"] in ACTIVE and
                          (r == e["local_round"] or (i == 0 and r == e["local_round"] + 1)) and
                          (i == 3) == ("decide" in e["phases"]) and
                          (r == 5 or (r == 4 and {i, src} == {0, 1})), "unexpected delivery")
                    if "valid" in e["phases"]:
                        received.add((src, r, e["valid_round"]))
            if kind == "summary":
                key = number(e["peer"]), r, number(e["valid_round"])
                check(key in received and (i, r) in ((0, 4), (1, 5)) and
                      (i != 1 or stamp(e) <= start) and (key[2], number(e["slot"]), e["valid_digest"]) == new,
                      "unmatched applied certificate")
    one(traces[0], "summary", 4)
    return new


def analyze(root: Path, committee: str, height=1, clock_error_ms=1, timer_drift_ms=2):
    digest(committee)
    check(number(height) > 0, "invalid height")
    errors = {i: number(clock_error_ms) * MS for i in PEERS}
    drift = number(timer_drift_ms) * MS
    logs = [process(root / f"v{i}/events-{height}.jsonl", i, committee, height, errors[i]) for i in PEERS]
    traces = {i: logs[i][1] for i in PEERS}
    scopes = {rows[0]["scope"] for rows in traces.values()}
    check(len(scopes) == 1, "different candidate scopes")
    starts = {i: traces[i][1] for i in ACTIVE}
    entries = {i: one(traces[i], "enter", 5) for i in ACTIVE}
    decisions = {i: one(traces[i], "decide", 5) for i in PEERS}
    via = [d["via"] for d in decisions.values()]
    check(via == ["votes"] * 3 + ["relay"], "wrong decision path")
    check(len({e["ballot_digest"] for rows in traces.values() for e in rows
               if e["event"] in PHASES}) == 6, "expected six distinct ballots")
    for i in ACTIVE:
        check(all(ordered(logs[i][0][-1], starts[j], errors) for j in ACTIVE) and
              ordered(decisions[i], traces[3][1], errors), "overlapping setup, restart or late entry")
        check(all(e["gather_ns"] == starts[i]["gather_ns"] for e in traces[i] if e["event"] == "enter"),
              "changed local gather timer")
    short, long = traces[1][0]["timeout_ns"], traces[0][0]["timeout_ns"]
    check(short < long == traces[2][0]["timeout_ns"], "wrong timeout profile")
    first_gather, gather = starts[0]["gather_ns"], starts[1]["gather_ns"]
    check(ordered(one(traces[0], "enter", 4), one(traces[1], "timeout", 4), errors)
          and ordered(entries[1], entries[0], errors), "wrong intermediate entry order")
    check(stamp(entries[0]) - stamp(one(traces[0], "enter", 4)) < first_gather,
          "intermediate proposer reached the gather cutoff")
    new = evidence(logs, traces, entries)
    stats, matches = links(traces, errors, set())
    check(not stats["unmatched_accepts"] and any(e["id"] == 3 for _, e, _ in matches),
          "unmatched frame or late relay")
    reports, work = jumps(traces, errors, drift)
    overrun = stamp(entries[1]) - stamp(starts[1]) - short
    r = max(*work, overrun) + drift
    f, dc = max(e["wait_ns"] for e in reports), max(e["transit_ns"][1] for e in reports)
    spread = skew(list(starts.values()), errors)
    summaries = [timed_summary(i, 1, entries, new, traces[1], matches, stamp(entries[1]) + gather)
                 for i in (0, 1)]
    check(all(summaries), "missing timely applied summary")
    a = max(x["local_ns"] for x in summaries) + 2 * drift
    phases = assess_round(ACTIVE, 5, 2, traces, matches, errors, gather_ns=gather)
    check(phases["budget_ns"] is not None, "incomplete individual vote delivery")
    p = phases["max_stage_ns"] + drift
    d = max(phases["max_emission_to_accept_ns"][1], *(x["delivery_ns"] for x in summaries))
    result = bounds(spread[1], f, dc, r, a, d, p, first_gather, gather, short, long, drift)
    elapsed = maximum([interval(entries[1], decisions[i], errors) for i in ACTIVE])
    # The voter already at five keeps its original alarm. The total
    # interval includes the middle voter's timeout and both catch-up steps.
    total = maximum([interval(first, decisions[i], errors) for first in starts.values() for i in ACTIVE])
    deadline = result["total_deadline_ns"]
    return dict(schema="vertra-stair-v1", committee=committee, scope=scopes.pop(), height=height, round=5,
                slot=2, proposer=1, responders=ACTIVE, fresh_rounds=[starts[i]["round"] for i in ACTIVE],
                via=via, ballot_events=6,
                reports=reports, jumps=[4, 5], retained_frame=reports[0]["frame"],
                matched_frames=stats["deliveries"], justification_round=2, summaries=summaries,
                clock_error_ms=clock_error_ms, timer_drift_ms=timer_drift_ms, short_timeout_ns=short,
                long_timeout_ns=long, intermediate_gather_ns=first_gather, gather_ns=gather,
                reopen_skew_ns=spread, max_report_wait_ns=f, max_report_delivery_ns=dc,
                jump_work_ns=work, timeout_overrun_ns=overrun, advance_ns=r,
                max_summary_work_ns=a, max_stage_ns=p, max_delivery_ns=d, elapsed_ns=elapsed, **result,
                finish_status=finish_status(elapsed, result["deadline_ns"]),
                total_elapsed_ns=total, total_finish_status=finish_status(total, deadline),
                total_margin_ns=deadline - total[1] if deadline is not None else None,
                assessment="sampled to three vote decisions from first restart entry and from proposer 1's round-five entry",
                assumptions=["honest peer records, pinned signer state and authenticated reports",
                             "absolute wall errors within clock_error_ms on each peer",
                             "local duration errors and timer drift each within timer_drift_ms"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("--height", type=int, default=1)
    parser.add_argument("--clock-error-ms", type=int, required=True)
    parser.add_argument("--timer-drift-ms", type=int, default=2)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(**vars(args)), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
