"""Check the partition and staggered restart exercise from frozen peer logs.

The peers verify the signed frames. This observer matches their local records
and samples timing margins. It cannot authenticate the logs, prove the clock
assumptions or establish future progress. Only the last three responsive
processes are timed. The partition, shutdown and late relay are outside it.
"""

import argparse
import json
from pathlib import Path

from catchup import check_jump, frame
from dispatch import check, digest, read
from entry import finish_status, initial, one, stamp, timed_summary
from measure import ACTIONS, MS, assess_round, decode, interval, links, maximum, number, skew
from peer import MAX_EVENT, MAX_LOG, PEERS, PHASES

ACTIVE = [0, 1, 2]
SETUP = [("enter", 3), ("timeout", 3), ("enter", 4), ("timeout", 4), ("enter", 5)]
FINAL = [("prevote", 5), ("precommit", 5), ("decide", 5)]
STEPS = [
    [("enter", 3), ("ahead", 3), ("ahead", 3), ("catchup", 3), ("enter", 5)] + FINAL,
    [("enter", 5), ("propose", 5)] + FINAL,
    [("enter", 5)] + FINAL,
    [("enter", 5), ("decide", 5)],
]


def bounds(s, f, dc, r, a, d, p, gather, timeout, drift):
    """Durations are upper estimates. Drift bounds early and late timer firing."""
    b = s + f + dc + r
    need = b + a + d
    budget = b + gather + drift + 4 * p + 3 * d
    enough = b + drift < timeout and need <= gather - drift and budget + drift < timeout
    return dict(entry_bound_ns=b, jump_margin_ns=timeout - drift - b,
                required_gather_ns=need, gather_margin_ns=gather - drift - need,
                round_bound_ns=budget, expiry_margin_ns=timeout - drift - budget,
                deadline_ns=budget if enough else None)


def load(path, i, committee, height, error):
    """Check both incarnations independently, including the partitioned setup."""
    raw = read(path, MAX_LOG)
    check(raw.endswith(b"\n"), "incomplete event log")
    groups = []
    for line in raw.splitlines():
        check(len(line) < MAX_EVENT, "oversized event")
        e = decode(line)
        check(number(e["id"]) == i and number(e["height"]) == height, "wrong event origin")
        for key in ("pid", "round", "elapsed_ns", "wall_ns", "monotonic_ns"):
            number(e[key])
        if e["event"] == "context":
            check(e["committee"] == committee and number(e["timeout_ns"]) > 0, "wrong context")
            digest(e["scope"])
            groups.append([])
        check(groups, "missing process context")
        rows = groups[-1]
        if rows:
            delta = stamp(e) - stamp(rows[-1])
            check(e["pid"] == rows[0]["pid"] and delta >= 0 and
                  delta == e["elapsed_ns"] - rows[-1]["elapsed_ns"], "inconsistent process clock")
        rows.append(e)
    check(len(groups) == (2 if i in ACTIVE else 1) and
          len({g[0]["pid"] for g in groups}) == len(groups), "unexpected restart sequence")
    for rows in groups:
        offsets = [e["wall_ns"] - stamp(e) for e in rows]
        check(max(offsets) - min(offsets) <= 2 * error, "wall clock outside declared error")
        setup = rows is not groups[-1]
        expected = (SETUP[:1] if i == 0 else SETUP) if setup else STEPS[i]
        check(rows[0]["round"] == expected[0][1] and
              [(e["event"], e["round"]) for e in rows[1:]
               if setup or e["event"] not in ("send", "accept", "summary")] == expected,
              "wrong partition or restart schedule")
        entry = None
        for e in rows[1:]:
            kind, r = e["event"], e["round"]
            if kind == "enter":
                entry = e
                initial(entry)
                check(number(e["gather_ns"]) < rows[0]["timeout_ns"], "invalid gather timer")
            check(entry is not None, "event before entry")
            if kind in ("send", "accept"):
                check(number(e["local_round"]) == entry["round"], "wrong local link round")
            else:
                check(r == entry["round"], "wrong active round")
            if r == entry["round"]:
                check(number(e["round_elapsed_ns"]) == stamp(e) - stamp(entry), "wrong local round clock")
            if kind == "timeout":
                check(number(e["next_round"]) == r + 1 and e["round_elapsed_ns"] >= rows[0]["timeout_ns"],
                      "premature timeout")
            if kind in ACTIONS:
                check(number(e["slot"]) == 2 and number(e["cost_ns"]) <= e["round_elapsed_ns"],
                      "unexpected action")
                if kind in PHASES:
                    digest(e["ballot_digest"])
    return groups


def reports(rows, traces, entries, errors, drift):
    """Match each high-water mark to the exact first attempt on that directed link."""
    marks = [e for e in rows if e["event"] == "ahead"]
    witnesses = [[number(e["peer"]), number(e["reported_round"]), e["frame"]] for e in marks]
    jump = one(rows, "catchup", 3)
    accepted = [e for e in rows if e["event"] == "accept" and e["local_round"] == 3]
    check(len(accepted) == 1 and rows.index(marks[-1]) < rows.index(accepted[0]) < rows.index(jump),
          "invalid jump-triggering receipt")
    check_jump(jump, witnesses, {("accept", e["peer"], e["frame"]) for e in accepted})
    samples = []
    for mark in marks:
        i = mark["peer"]
        sent = [e for e in traces[i] if e["event"] == "send" and e["peer"] == 0
                and e["frame"] == mark["frame"] and e["round"] == 5]
        check(len(sent) == 1 and sent[0]["phases"] == (["valid"] if i == 1 else [])
              and sent[0].get("valid_round") == (2 if i == 1 else None), "unmatched status report")
        attempt = sent[0]
        check(ordered(entries[0], attempt, errors),
              "report attempt not established after both restarts")
        # Waiting begins at the later of the two fresh entries.
        wait = min(stamp(attempt) - stamp(entries[i]) + drift,
                   interval(entries[0], attempt, errors)[1])
        transit = interval(attempt, mark, errors)
        check(0 < attempt["delay_ms"] * MS <= transit[1], "invalid delayed report")
        samples.append(dict(sender=i, frame=mark["frame"], round=5, wait_ns=wait,
                            delay_ms=attempt["delay_ms"], transit_ns=transit,
                            observed_ns=stamp(mark) - stamp(entries[0])))
    work = stamp(one(rows, "enter", 5)) - stamp(marks[-1]) + drift
    return samples, max(s["wait_ns"] for s in samples), max(s["transit_ns"][1] for s in samples), work


def ordered(before, after, errors):
    """Require separate intervals even at the extremes of the two clock errors."""
    return after["wall_ns"] - before["wall_ns"] >= errors[before["id"]] + errors[after["id"]]


def analyze(root: Path, committee: str, height=1, clock_error_ms=1, timer_drift_ms=0):
    digest(committee)
    check(number(height) > 0, "invalid height")
    errors = {i: number(clock_error_ms) * MS for i in PEERS}
    drift = number(timer_drift_ms) * MS
    logs = [load(root / f"v{i}/events-{height}.jsonl", i, committee, height, errors[i]) for i in PEERS]
    scopes = {g[0]["scope"] for groups in logs for g in groups}
    check(len(scopes) == 1, "different candidate scopes")
    traces = {i: logs[i][-1] for i in PEERS}
    starts = {i: traces[i][1] for i in ACTIVE}
    entries = {i: one(traces[i], "enter", 5) for i in ACTIVE}
    decisions = {i: one(traces[i], "decide", 5) for i in PEERS}
    timeout = traces[1][0]["timeout_ns"]
    gather = entries[1]["gather_ns"]
    for i in ACTIVE:
        check(traces[i][0]["timeout_ns"] == timeout and
              starts[i]["gather_ns"] == entries[i]["gather_ns"] == gather, "different final timers")
        check(all(ordered(logs[i][0][-1], starts[j], errors) for j in ACTIVE),
              "setup and restart intervals overlap")
        check(ordered(decisions[i], traces[3][1], errors), "late peer entered before final decisions")
    via = [decisions[i]["via"] for i in PEERS]
    check(via == ["votes"] * 3 + ["relay"], "wrong decision path")
    pools = {i: initial(entries[i]) for i in ACTIVE}
    check(pools[0] and pools[1] and pools[0][:2] == (0, 1) and pools[1][:2] == (2, 2)
          and pools[2] is None, "unexpected initial evidence")
    proofs = {v[0]: v[1:] for v in pools.values() if v}
    for i, groups in enumerate(logs):
        for rows in groups:
            for e in rows:
                if e["event"] == "enter":
                    check(initial(e) == pools.get(i) and e["locked_round"] == e["valid_round"] and
                          e["locked_slot"] == e["valid_slot"], "reopened with different lock or evidence")
    ballots = {e["ballot_digest"] for rows in traces.values() for e in rows if e["event"] in PHASES}
    check(len(ballots) == 6, "expected six different ballot digests")
    final = {e["valid_digest"] for rows in traces.values() for e in rows
             if e["event"] == "send" and "precommit" in e["phases"]}
    check(len(final) == 1, "missing or conflicting final prevote certificate")
    proofs[5] = (2, final.pop())
    check(len({v[1] for v in proofs.values()}) == 3, "reused certificate digest")
    for _, proof in proofs.values():
        digest(proof)
    offer = one(traces[1], "propose", 5)
    cutoff = stamp(entries[1]) + gather
    check(stamp(offer) - offer["cost_ns"] >= cutoff and number(offer["justification_round"]) == 2
          and offer["justification_digest"] == proofs[2][1], "wrong proposal backing or gather time")

    frames = {}
    for i, rows in traces.items():
        emitted, received = set(), set()
        for e in rows:
            kind = e["event"]
            if kind in ACTIONS:
                emitted.add(kind)
            if kind in ("send", "accept"):
                # A peer may broadcast one signed snapshot to several
                # destinations. Its sender and contents cannot change.
                identity = (i if kind == "send" else e["peer"], frame(e, i, proofs))
                check(frames.setdefault(e["frame"], identity) == identity, "changed signed frame identity")
                if kind == "send":
                    check(number(e["delay_ms"]) <= 60000 and e["round"] == e["local_round"] and
                          all(p == "valid" or p in emitted for p in e["phases"]), "send before emission")
                else:
                    number(e["verify_ns"])
                    check("decide" not in emitted and e["round"] == 5 and e["peer"] in ACTIVE and
                          (i == 3) == ("decide" in e["phases"]), "unexpected delivery")
                    if "valid" in e["phases"]:
                        received.add((e["peer"], e["valid_round"]))
            if kind == "summary":
                key = number(e["peer"]), number(e["valid_round"])
                check(i == 1 and key in received and key[1] in (0, 2) and
                      proofs[key[1]] == (number(e["slot"]), e["valid_digest"]) and
                      stamp(e) <= stamp(offer) - offer["cost_ns"], "unmatched applied evidence")
    stats, matches = links(traces, errors, set())
    check(not stats["unmatched_accepts"] and any(a["id"] == 3 and stamp(a) <= stamp(decisions[3])
          for _, a, _ in matches), "unmatched receipt or late relay")
    samples, f, dc, r = reports(traces[0], traces, starts, errors, drift)
    summaries = [timed_summary(i, 1, entries, v, traces[1], matches, cutoff)
                 for i, v in pools.items() if v]
    check(all(summaries), "missing timely applied summary")
    # Preparation and application are two separate local measurements.
    a = max(s["local_ns"] for s in summaries) + 2 * drift
    phases = assess_round(ACTIVE, 5, 2, traces, matches, errors, gather_ns=gather)
    check(phases["budget_ns"] is not None, "missing individual phase coverage")
    p = phases["max_stage_ns"] + drift
    d = max(phases["max_emission_to_accept_ns"][1], *(s["delivery_ns"] for s in summaries))
    spread = skew(list(starts.values()), errors)
    elapsed = maximum([interval(first, decisions[i], errors) for first in starts.values() for i in ACTIVE])
    result = bounds(spread[1], f, dc, r, a, d, p, gather, timeout, drift)
    return dict(schema="vertra-heal-v1", committee=committee, height=height, scope=scopes.pop(),
                round=5, slot=2, proposer=1, responders=ACTIVE, via=via, process_counts=list(map(len, logs)),
                fresh_rounds=[starts[i]["round"] for i in ACTIVE], reports=samples,
                matched_frames=stats["deliveries"], summaries=summaries, ballot_events=6,
                justification_round=2, clock_error_ms=clock_error_ms, timer_drift_ms=timer_drift_ms,
                timeout_ns=timeout, gather_ns=gather, reopen_skew_ns=spread, max_report_wait_ns=f,
                max_report_delivery_ns=dc, advance_ns=r, max_summary_work_ns=a,
                max_delivery_ns=d, max_stage_ns=p, elapsed_ns=elapsed, **result,
                finish_status=finish_status(elapsed, result["deadline_ns"]),
                assessment="sampled final restarts through three vote decisions",
                assumptions=["independent absolute wall clock errors within clock_error_ms",
                             "local duration errors and timer drift each within timer_drift_ms",
                             "honest complete peer logs and retained signer state"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("--height", type=int, default=1)
    parser.add_argument("--clock-error-ms", type=int, required=True)
    parser.add_argument("--timer-drift-ms", type=int, default=0)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(**vars(args)), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
