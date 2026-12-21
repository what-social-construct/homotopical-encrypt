"""Observe the same local timers under two different peer launch orders.

The peers authenticate the inputs. These unsigned operator records assume
honest logging and bounded clock error. Recovery at six also relies on a
separate, controlled link loss and on the vote timers being renewed.
"""

import argparse
import json
from pathlib import Path

from dispatch import check, digest, read
from entry import finish_status, initial, one, stamp, timed_summary
from heal import ACTIVE, ordered
from measure import ACTIONS, MS, assess_round, interval, links, maximum, number, segment
from peer import MAX_LOG, PEERS, PHASES

SCHEMA = "vertra-shared-v1"


def bounds(s, middle, high, f, dc, r, a, d, p, w, g, e):
    """Origin at B's initial entry. Middle and high are lower time bounds."""
    j = f + dc + r
    upper = w + e + r
    q = j + g + e + 4 * p + 3 * d
    margins = dict(first_jump_margin_ns=w - e - (s + j),
                   quiet_margin_ns=middle + g - (upper + j + e),
                   gather_margin_ns=g - (j + a + d + e),
                   expiry_margin_ns=w - e - q,
                   high_expiry_margin_ns=high + w - (upper + q + e))
    fits = all(v >= 0 if k == "gather_margin_ns" else v > 0 for k, v in margins.items())
    return dict(join_bound_ns=j, first_entry_bound_ns=s + j, proposer_entry_bound_ns=upper,
                round_bound_ns=q, deadline_ns=q if fits else None,
                total_deadline_ns=upper + q if fits else None, **margins)


def obstruction(gap, w, g, e):
    """Origin at C's initial entry. A tie leaves no strictly earlier proposal."""
    latest = w + e
    earliest = gap + w - e + g - e
    return dict(latest_alarm_ns=latest, earliest_proposal_ns=earliest,
                obstruction_margin_ns=earliest - latest, expiry_forced=latest <= earliest)


def recovery_bounds(a, b, r, f, dc, p, d, w, g, e):
    """RoundBuffered with origin at C6. A and B enter five in intervals a, b.

    L and H bracket A's entry after timing out at five. B has C's report
    already and jumps by J on A's report. K covers the gather and both
    local emissions at each proposer. The buffered offer removes a gather
    and an offer transmission from the work remaining after J.
    """
    lower = max(0, a[0] + w - e)
    upper = a[1] + w + e + r
    jump = upper + f + dc + r
    offer_vote = g + e + 2 * p
    finish = jump + 3 * p + 2 * d
    margins = dict(buffer_open_margin_ns=g - e - max(a[1], b[1]),
                   initial_vote_margin_ns=w - e - offer_vote,
                   buffered_margin_ns=lower - (offer_vote + d),
                   lone_prevote_margin_ns=lower - (b[1] + offer_vote),
                   lone_reset_margin_ns=b[0] + g + w - (jump + 2 * e),
                   leader_reset_margin_ns=g + w - (finish + 2 * e),
                   fresh_alarm_margin_ns=lower + w - (finish + e))
    fits = min(margins.values()) > 0
    return dict(earliest_a6_ns=lower, latest_a6_ns=upper, latest_b6_ns=jump,
                offer_vote_bound_ns=offer_vote, round_bound_ns=finish,
                leader_original_expires=w + e <= lower,
                lone_original_expires=b[1] + w + e <= lower,
                deadline_ns=finish if fits else None,
                total_deadline_ns=w + e + r + finish if fits else None, **margins)


def schedule(final):
    path = [[("enter", 3), ("ahead", 3), ("ahead", 3), ("catchup", 3), ("enter", 4),
             ("ahead", 4), ("catchup", 4), ("enter", 5)],
            [("enter", 4), ("ahead", 4), ("timeout", 4), ("enter", 5)],
            [("enter", 5)], [("enter", final), ("decide", final)]]
    if final == 6:
        path[0] += [("ahead", 5), ("timeout", 5), ("enter", 6)]
        path[1] += [("ahead", 5), ("propose", 5), ("prevote", 5), ("ahead", 5),
                    ("catchup", 5), ("enter", 6)]
        path[2] += [("timeout", 5), ("enter", 6)]
    path[final % 4].append(("propose", final))
    for i in ACTIVE:
        path[i] += [(p, final) for p in (*PHASES, "decide")]
    return path


def load(path, i, committee, height, final, error):
    rows, _, repeated = segment(path, i, committee, height, 2, final, error)
    check(not repeated and read(path, MAX_LOG).count(b"\n") == len(rows), "unexpected restart")
    steps = [(e["event"], e["round"]) for e in rows[1:] if e["event"] not in
             ("send", "accept", "summary", "repeat")]
    check(steps == schedule(final)[i] and rows[0]["round"] == steps[0][1], "wrong local schedule")
    entry = None
    for e in rows[1:]:
        kind, r = e["event"], e["round"]
        if kind == "enter":
            entry = e
            initial(e)
        check(entry is not None, "missing entry")
        if kind in ("send", "accept"):
            check(number(e["local_round"]) == entry["round"], "wrong local link round")
        else:
            check(r == entry["round"], "wrong local round")
        if r == entry["round"]:
            check(number(e["round_elapsed_ns"]) == stamp(e) - stamp(entry), "wrong round duration")
        if kind == "timeout":
            check(number(e["next_round"]) == r + 1 and e["round_elapsed_ns"] >= rows[0]["timeout_ns"],
                  "premature or skipped timeout")
        if kind in ACTIONS:
            check(e["slot"] == 2 and e["cost_ns"] <= e["round_elapsed_ns"], "wrong action")
            if kind in PHASES:
                digest(e["ballot_digest"])
    return rows


def check_evidence(traces, final, g):
    """Reopening or advancing can update the eligible pool without moving a lock."""
    old, new = initial(traces[0][1]), initial(traces[1][1])
    check(old and new and old[:2] == (0, 1) and new[:2] == (2, 2), "wrong setup certificates")
    last = {e["valid_digest"] for rows in traces.values() for e in rows
            if e["event"] == "send" and "precommit" in e["phases"]}
    check(len(last) == 1, "missing or conflicting final quorum")
    proofs = {0: old[1:], 2: new[1:], final: (2, last.pop())}
    check(len({digest(v[1]) for v in proofs.values()}) == 3, "reused certificate")
    frames = {}
    for i, rows in traces.items():
        emitted, votes, applied = set(), set(), set()
        for e in rows[1:]:
            kind, r = e["event"], e["round"]
            if kind == "enter":
                pool = old if i == 0 and r < 5 else (None if i == 3 else new)
                check(initial(e) == pool and (e["locked_round"], e["locked_slot"]) ==
                      ((0, 1), (2, 2), (None, None), (None, None))[i], "wrong lock or eligible pool")
            elif kind in ("send", "accept"):
                sending = kind == "send"
                src = i if sending else e["peer"]
                phases, k = e["phases"], e.get("valid_round")
                identity = (src, r, phases, e["slots"], k, e.get("valid_digest"))
                check(frames.setdefault(e["frame"], identity) == identity, "changed frame identity")
                check(all(s == (1 if r == 3 else 2) for s in e["slots"]), "wrong wire slot")
                if "valid" in phases:
                    check(k == (final if "precommit" in phases else 0 if r == 3 else 2)
                          and e["valid_digest"] == proofs[k][1], "invalid advertised quorum")
                else:
                    check(phases == ["decide"] or (src == 3 and not phases), "missing advertised quorum")
                if sending:
                    check(e["local_round"] == r and all(p == "valid" or (p, r) in emitted for p in phases),
                          "send before emission")
                else:
                    local = e["local_round"]
                    check(src in ACTIVE and local <= r <= local + 1 and ("decide", final) not in emitted
                          and (i == 3) == ("decide" in phases), "unexpected receipt")
                    for phase in phases:
                        votes.add((src, r, phase))
            elif kind == "summary":
                j = number(e["peer"])
                check((j, r) not in applied and (j, r, "valid") in votes and number(e["valid_round"]) == 2 and
                      (number(e["slot"]), e["valid_digest"]) == proofs[2] and (i, r) in ((0, 4), (1, 5))
                      and ("propose", r) not in emitted, "unmatched applied summary")
                applied.add((j, r))
            elif kind in ACTIONS:
                if kind == "propose":
                    check(i == r % 4 and e["round_elapsed_ns"] - e["cost_ns"] >= g and
                          number(e["justification_round"]) == 2 and e["justification_digest"] == new[2],
                          "wrong proposal backing or gather")
                if kind == "prevote" and i != r % 4:
                    check((r % 4, r, "propose") in votes, "missing proposal")
                if kind == "precommit":
                    # The peer may have learned an assembled QC before the
                    # last individual prevote reached this receiver.
                    check(all((j, r, "prevote") in votes for j in ACTIVE if j != i) or
                          any(k == r and p == "precommit" for _, k, p in votes),
                          "missing evidence before precommit")
                if kind == "decide":
                    if i == 3:
                        check(e["via"] == "relay" and any(p == "decide" for _, _, p in votes),
                              "missing late relay")
                    else:
                        check(e["via"] == "votes" and all((j, r, "precommit") in votes for j in ACTIVE if j != i),
                              "missing final vote evidence")
                emitted.add((kind, r))
        if i in (0, 1):
            check(((1, 4) if i == 0 else (2, 5)) in applied, "missing applied certificate")
    return new


def reports(traces, final, errors, drift):
    """Reconstruct the sender maxima at each jump, including the retained frame."""
    expected = {0: [(2, 5), (1, 4), (1, 5)], 1: [(2, 5)], 2: [], 3: []}
    if final == 6:
        expected[0].append((2, 6))
        expected[1].extend([(2, 6), (0, 6)])
    samples, work = [], []
    for i, rows in traces.items():
        ahead = [e for e in rows if e["event"] == "ahead"]
        check([(number(e["peer"]), number(e["reported_round"])) for e in ahead] == expected[i],
              "wrong report order")
        progress, accepted = {}, set()
        pending = None
        for e in rows:
            kind, r = e["event"], e["round"]
            if pending:
                # Each adjacent high-water mark is followed immediately by
                # admission of the same verified frame. A far report only
                # updates progress. It is never applied as a local message.
                check(kind == "accept" and (e["peer"], r, e["frame"]) == pending,
                      "missing triggering frame")
                pending = None
            if kind == "ahead":
                j, k = e["peer"], e["reported_round"]
                digest(e["frame"])
                sent = [s for s in traces[j] if s["event"] == "send" and s["peer"] == i
                        and s["round"] == k and s["frame"] == e["frame"]]
                check(len(sent) == 1 and k > r, "unmatched high-water mark")
                attempt = sent[0]
                transit = interval(attempt, e, errors)
                check(attempt["delay_ms"] and attempt["delay_ms"] * MS <= transit[1],
                      "inconsistent status delay")
                progress[j] = (k, e["frame"])
                last = e
                if k == r + 1:
                    pending = j, k, e["frame"]
                if i == 0 and k <= 5:
                    local, remote = one(traces[j], "enter", k), one(rows, "enter", r)
                    check(attempt["phases"] == ["valid"] and ordered(remote, attempt, errors),
                          "status sent before live endpoints")
                    wait = min(stamp(attempt) - stamp(local) + drift, interval(remote, attempt, errors)[1])
                    samples.append(dict(sender=j, round=k, frame=e["frame"], wait_ns=wait, transit_ns=transit))
            elif kind == "repeat":
                j, k = number(e["peer"]), number(e["reported_round"])
                check(k > r and progress.get(j) == (k, e["frame"]), "unmatched repeated report")
            elif kind == "accept":
                j = e["peer"]
                if r > e["local_round"]:
                    check(progress.get(j, (None,))[0] == r, "unexpected early receipt")
                check(not (i == 0 and j == 2 and e["local_round"] < 5), "repeated high report before jump")
                accepted.add((j, r, e["frame"]))
            elif kind == "catchup":
                claims = e["reports"]
                witnesses = [[j, k, label] for j, (k, label) in progress.items() if k > r]
                check(len(witnesses) == 2 and type(claims) is list and len(claims) == 2
                      and all(type(x) is list and len(x) == 3 and number(x[0]) in ACTIVE and
                              number(x[1]) in (4, 5, 6) and type(x[2]) is str for x in claims)
                      and sorted(claims) == sorted(witnesses) and
                      number(e["next_round"]) == min(x[1] for x in witnesses) == r + 1
                      and (last["peer"], last["reported_round"], last["frame"]) in accepted,
                      "wrong jump witnesses or missing trigger")
                if i == 0:
                    work.append(stamp(one(rows, "enter", r + 1)) - stamp(last))
    return samples, work


def recovery(traces, matches, errors, drift, w, g, total):
    """Measure retained reports, both buffered copies, and the deciding exchange.

    Use local clocks only within one process. Every cross-peer comparison
    includes independent endpoint errors. A reset occurs during the cast,
    just before the event is logged. Its safe lower bound is the end of the
    proposer's gather, even when the cast took appreciable time.
    """
    a, b, c = (traces[i] for i in ACTIVE)
    a5, b5, c5 = (one(rows, "enter", 5) for rows in (a, b, c))
    a6, b6, c6 = (one(rows, "enter", 6) for rows in (a, b, c))
    check(ordered(c6, b5, errors), "round-six origin after failed proposer entry")
    work = []
    for rows, entry, turn in ((b, b5, 5), (c, c6, 6)):
        offer, vote = one(rows, "propose", turn), one(rows, "prevote", turn)
        check(stamp(vote) - vote["cost_ns"] >= stamp(offer), "vote started before proposal")
        # Waiting past an early gather, signing, then casting are local work.
        work += [stamp(offer) - stamp(entry) - g + 2 * drift,
                 stamp(vote) - stamp(offer) + drift]
    check(ordered(one(b, "prevote", 5), a6, errors), "missing lone prevote before timeout entry")

    buffered = []
    for i in (0, 1):
        copies = [arrived for sent, arrived, _ in matches
                  if sent["id"] == 2 and arrived["id"] == i and sent["round"] == 6
                  and arrived["local_round"] == 5 and "propose" in sent["phases"]
                  and "prevote" in sent["phases"] and sent["valid_round"] == 2]
        check(len(copies) == 1 and ordered(copies[0], a6, errors), "missing buffered offer and prevote")
        buffered.append(dict(recipient=i, frame=copies[0]["frame"],
                             receipt_ns=interval(c6, copies[0], errors)))
    check(buffered[0]["frame"] == buffered[1]["frame"], "different buffered snapshots")

    # reports() has checked both signed frame identities against observed
    # sends, the distinct-sender pair and the precise trigger at B.
    high, trigger = [row for row in b if row["event"] == "ahead" and row["round"] == 5]
    check(high["peer"] == 2 and trigger["peer"] == 0 and ordered(high, a6, errors),
          "missing retained report at six")
    sent = next(row for row in a if row["event"] == "send" and row["peer"] == 1
                and row["frame"] == trigger["frame"])
    f = stamp(sent) - stamp(a6) + drift
    transit = interval(sent, trigger, errors)
    # A timer can ring E early. Its completion record includes the durable
    # close, and the following entry includes the recheck of retained locks.
    r = max(stamp(c6) - stamp(c5) - w + 2 * drift, stamp(a6) - stamp(a5) - w + 2 * drift,
            stamp(b6) - stamp(trigger) + drift)
    phases = assess_round(ACTIVE, 6, 2, traces, matches, errors, gather_ns=g)
    check(phases["budget_ns"] is not None, "missing timely individual votes at six")
    p = max(*work, phases["max_stage_ns"] + drift)
    d = phases["max_emission_to_accept_ns"][1]
    span_a, span_b = interval(c6, a5, errors), interval(c6, b5, errors)
    estimate = recovery_bounds(span_a, span_b, r, f, transit[1], p, d, w, g, drift)
    elapsed = maximum([interval(c6, one(rows, "decide", 6), errors) for rows in (a, b, c)])
    return dict(**estimate, a5_entry_ns=span_a, b5_entry_ns=span_b,
                buffered=buffered, recovery_reports=one(b, "catchup", 5)["reports"],
                report_wait_ns=f, report_delivery_ns=transit, advance_ns=r,
                max_stage_ns=p, max_delivery_ns=d, elapsed_ns=elapsed,
                finish_status=finish_status(elapsed, estimate["deadline_ns"]),
                total_finish_status=finish_status(total, estimate["total_deadline_ns"]))


def observe(root, committee, height, errors, drift, final):
    traces = {i: load(root / f"v{i}/events-{height}.jsonl", i, committee, height, final, errors[i])
              for i in PEERS}
    check(len({rows[0]["scope"] for rows in traces.values()}) == 1, "different scopes")
    w, g = traces[0][0]["timeout_ns"], number(traces[0][1]["gather_ns"])
    check(0 < g < w and all(rows[0]["timeout_ns"] == w and
          all(number(e["gather_ns"]) == g for e in rows if e["event"] == "enter")
          for rows in traces.values()), "unequal timers")
    starts = {i: traces[i][1] for i in ACTIVE}
    entries = {i: one(traces[i], "enter", 5) for i in ACTIVE}
    decisions = {i: one(traces[i], "decide", final) for i in ACTIVE}
    check(all(ordered(e, traces[3][1], errors) for e in decisions.values()), "early fourth peer")
    check(ordered(one(traces[0], "enter", 4), one(traces[1], "timeout", 4), errors) and
          ordered(entries[1], entries[0], errors) and
          stamp(entries[0]) - stamp(one(traces[0], "enter", 4)) < g, "intermediate entry or gather")
    new = check_evidence(traces, final, g)
    stats, matches = links(traces, errors, set())
    check(not stats["unmatched_accepts"], "unmatched accepted frame")
    samples, work = reports(traces, final, errors, drift)
    ballots = {e["ballot_digest"] for rows in traces.values() for e in rows if e["event"] in PHASES}
    check(len(ballots) == (6 if final == 5 else 7), "repeated ballot")
    origin = starts[1 if final == 5 else 2]
    total = maximum([interval(origin, d, errors) for d in decisions.values()])
    result = dict(scope=traces[0][0]["scope"], timeout_ns=w, gather_ns=g, round=final, slot=2,
                  proposer=final % 4, via=["votes"] * 3 + ["relay"], ballot_events=len(ballots),
                  matched_frames=stats["deliveries"], reports=samples, retained_frame=samples[0]["frame"],
                  total_elapsed_ns=total, first_peer=origin["id"])
    if final == 6:
        gap = interval(starts[2], starts[1], errors)
        timeout = one(traces[2], "timeout", 5)
        offer = one(traces[1], "propose", 5)
        check(ordered(starts[2], starts[1], errors) and ordered(starts[1], starts[0], errors)
              and ordered(timeout, entries[1], errors) and
              not any(e["event"] == "accept" and e["local_round"] == 5 for e in traces[2]),
              "high peer did not expire in isolation")
        check(not any(e["event"] == "accept" and "propose" in e["phases"] and e["round"] == 5
                      for e in traces[0]), "round-five proposal reached isolated peer")
        # The timeout record follows durable advancement work. It upper
        # bounds the actual alarm. Compare it with the earliest permissible
        # offer relative to B's measured entry, independently of boot order.
        completion_margin = interval(timeout, entries[1], errors)[0] + g - drift
        return dict(result, **obstruction(gap[0], w, g, drift), boot_gap_ns=gap,
                    **recovery(traces, matches, errors, drift, w, g, total),
                    timeout_completion_margin_ns=completion_margin,
                    timeout_before_earliest_offer=completion_margin >= 0,
                    timeout_to_proposal_ns=interval(timeout, offer, errors),
                    recovery="0 misses 1's round-five proposal, times out and supplies a second report at six")
    check(ordered(starts[1], starts[2], errors) and ordered(starts[2], starts[0], errors),
          "unexpected feasible launch order")
    s = interval(starts[1], starts[0], errors)[1]
    middle = interval(starts[1], one(traces[0], "enter", 4), errors)[0]
    high = interval(starts[1], starts[2], errors)[0]
    f = max(v["wait_ns"] for v in samples)
    dc = max(v["transit_ns"][1] for v in samples)
    # Wall duration and the alarm/gather can each contribute one error.
    # A report-triggered jump has no alarm, so it needs only the first.
    r = max(max(work) + drift, stamp(entries[1]) - stamp(starts[1]) - w + 2 * drift)
    summaries = [timed_summary(i, 1, entries, new, traces[1], matches, stamp(entries[1]) + g)
                 for i in ACTIVE]
    check(all(summaries), "missing timely summary")
    phases = assess_round(ACTIVE, 5, 2, traces, matches, errors, gather_ns=g)
    check(phases["budget_ns"] is not None, "missing individual voting phases")
    a = max(v["local_ns"] for v in summaries) + 2 * drift
    d = max(phases["max_emission_to_accept_ns"][1], *(v["delivery_ns"] for v in summaries))
    p = max(phases["max_stage_ns"] + drift,
            stamp(one(traces[1], "propose", 5)) - stamp(entries[1]) - g + 2 * drift)
    estimate = bounds(s, middle, high, f, dc, r, a, d, p, w, g, drift)
    elapsed = maximum([interval(entries[1], e, errors) for e in decisions.values()])
    return dict(result, **estimate, reopen_bound_ns=s, intermediate_lower_ns=middle, high_lower_ns=high,
                max_report_wait_ns=f, max_report_delivery_ns=dc, advance_ns=r, summaries=summaries,
                max_summary_work_ns=a, max_delivery_ns=d, max_stage_ns=p, elapsed_ns=elapsed,
                high_remaining_ns=w - drift - interval(starts[2], entries[1], errors)[1],
                finish_status=finish_status(elapsed, estimate["deadline_ns"]),
                total_finish_status=finish_status(total, estimate["total_deadline_ns"]))


def observe_one(path: Path, committee: str, expired: bool, height=1, clock_error_ms=1, timer_drift_ms=2):
    """Analyze a single pin and scope before that case's signer homes are released."""
    digest(committee)
    check(number(height) > 0 and type(expired) is bool, "invalid height or case")
    errors = {i: number(clock_error_ms) * MS for i in PEERS}
    drift = number(timer_drift_ms) * MS
    return dict(schema=SCHEMA, committee=committee, height=height,
                clock_error_ms=clock_error_ms, timer_drift_ms=timer_drift_ms,
                **observe(path, committee, height, errors, drift, 6 if expired else 5))


def combine(feasible, expired):
    """Pair results from observe_one, preserving each run's independent pin."""
    fields = ("schema", "height", "clock_error_ms", "timer_drift_ms", "timeout_ns", "gather_ns")
    check(feasible["schema"] == SCHEMA and (feasible["round"], expired["round"]) == (5, 6)
          and all(feasible[key] == expired[key] for key in fields)
          and feasible["scope"] != expired["scope"], "expected distinct scopes and common timer settings")
    for result in (feasible, expired):
        digest(result["committee"])
    return dict(schema=SCHEMA, committee=feasible["committee"], expired_committee=expired["committee"],
                height=feasible["height"], clock_error_ms=feasible["clock_error_ms"],
                timer_drift_ms=feasible["timer_drift_ms"], feasible=feasible, expired=expired,
                setup="separate rosters, staged cursors 3/4/5, locks 0/1 and 2/2, unlocked peer 2 caches QC2",
                isolation="2 reports five to 0 and 1, then stays isolated until 0 has jumped twice. "
                          "After expiry only, 0 and 1 lose contact until 0 times out at five.",
                assumptions=["honest complete peer logs, signature checks and continuing timer service",
                             "independent absolute wall errors within clock_error_ms",
                             "timer and local duration errors within timer_drift_ms",
                             "buffered records survive entry and each cast renews its local timer",
                             "sampled service bounds apply only to these schedules"])


def analyze(root: Path, committee: str, height=1, clock_error_ms=1, timer_drift_ms=2,
            *, expired_committee=None):
    pin = committee if expired_committee is None else expired_committee
    return combine(observe_one(root / "feasible", committee, False, height, clock_error_ms, timer_drift_ms),
                   observe_one(root / "expired", pin, True, height, clock_error_ms, timer_drift_ms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("--expired-committee", help="pin for the expired case if different")
    parser.add_argument("--height", type=int, default=1)
    parser.add_argument("--clock-error-ms", type=int, required=True)
    parser.add_argument("--timer-drift-ms", type=int, default=2)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(**vars(args)), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
