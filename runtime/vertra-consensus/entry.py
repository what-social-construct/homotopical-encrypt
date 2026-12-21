"""Compare three peer traces with the silent-proposer schedule in RoundEntry.

These operator observations use the exact process that decided at each peer.
They cannot establish whether the scheduled missing proposer was offline.
Local monotonic durations are assumed to advance at the model's tick rate.
Clock error bounds apply to cross-process wall timestamps. Delivery includes
authentication at the receiving peer.
"""

import argparse
import json
from pathlib import Path

from dispatch import check, digest
from measure import ACTIONS, MS, assess_round, interval, links, maximum, number, segment, skew
from peer import PEERS


def bounds(skew_ns, overrun, preparation, delivery, gather, stage, timeout):
    """All inputs are upper bounds in integer ticks, except the chosen timers."""
    entry = skew_ns + overrun
    needed = entry + preparation + delivery
    budget = entry + gather + 4 * stage + 3 * delivery
    return dict(entry_bound_ns=entry, required_gather_ns=needed,
                gather_margin_ns=gather - needed, round_bound_ns=budget,
                expiry_margin_ns=timeout - budget,
                deadline_ns=timeout + budget if gather >= needed and timeout > budget else None)


def finish_status(elapsed, deadline):
    """Compare both ends of the measured finish interval with the model bound."""
    if deadline is None:
        return "unassessed"
    earliest, latest = elapsed
    check(earliest <= deadline, "observed finish contradicts schedule")
    return "within_deadline" if latest <= deadline else "overlaps_deadline"


def one(rows, name, r):
    hits = [e for e in rows if e["event"] == name and e["round"] == r]
    check(len(hits) == 1, f"expected one {name} in round {r}")
    return hits[0]


def stamp(e):
    return e["monotonic_ns"]


def initial(entry):
    """Recover the advertised certificate and compare it with the durable lock."""
    current = entry["round"]
    check(entry["fresh"] is True and number(entry["leader"]) == current % 4,
          "expected a fresh reservation slot with the rotating proposer")
    lock, saved = entry["locked_round"], entry["valid_round"]
    if lock is not None:
        check(number(lock) < current and number(entry["locked_slot"]) in (1, 2),
              "invalid current lock")
    else:
        check(entry["locked_slot"] is None, "missing lock round")
    if saved is None:
        check(lock is None and entry["valid_slot"] is None and entry["valid_digest"] is None,
              "missing lock backing")
        return None
    check(number(saved) < current and number(entry["valid_slot"]) in (1, 2),
          "expected earlier prevote evidence")
    digest(entry["valid_digest"])
    check(lock is None or saved > lock or
          (saved == lock and entry["valid_slot"] == entry["locked_slot"]), "uncovered lock")
    return saved, entry["valid_slot"], entry["valid_digest"]


def timed_summary(i, leader, entries, evidence, rows, matches, cutoff):
    """Match the announced QC to an applied QC, including any pre-entry buffering."""
    k, slot, proof = evidence
    if i == leader:
        return dict(id=i, round=k, slot=slot, local_ns=0, delivery_ns=0, usable_ns=0)
    entry = stamp(entries[leader])
    applied = next((e for e in rows if e["event"] == "summary" and
                    e["round"] == entries[leader]["round"] and e["peer"] == i and
                    (e["valid_round"], e["slot"], e["valid_digest"]) == evidence), None)
    if applied is None or stamp(applied) > cutoff:
        return None
    for sent, arrived, transit in matches:
        if (sent["id"] != i or arrived["id"] != leader or sent["round"] != entries[i]["round"]
                or sent.get("valid_digest") != proof or sent.get("valid_round") != k
                or sent["slots"][sent["phases"].index("valid")] != slot):
            continue
        prep = stamp(sent) - stamp(entries[i])
        work = stamp(applied) - max(entry, stamp(arrived))
        check(prep >= 0 and work >= 0, "impossible certificate chronology")
        return dict(id=i, round=k, slot=slot, local_ns=prep + work, delivery_ns=transit[1],
                    usable_ns=stamp(applied) - entry)
    return None


def assess(traces, r, slot, errors, matches):
    """Check that no responder observed a proposal from the preceding turn."""
    check(0 < number(r) < 2**64 - 3 and number(slot) in (1, 2), "expected room for successor rotation")
    leader, missed = r % 4, (r - 1) % 4
    ids = [i for i in PEERS if i != missed]
    old, entries, pools, overruns, decisions = {}, {}, {}, [], {}
    timeout = number(traces[leader][0]["timeout_ns"])
    for i in ids:
        rows = traces[i]
        check(number(rows[0]["timeout_ns"]) == timeout, "different phase timeouts")
        before, after = one(rows, "enter", r - 1), one(rows, "enter", r)
        advance = one(rows, "timeout", r - 1)
        decisions[i] = one(rows, "decide", r)
        check(stamp(after) <= stamp(decisions[i]), "decision before successor entry")
        check(number(advance["next_round"]) == r and
              stamp(before) + timeout <= stamp(advance) <= stamp(after), "invalid timeout advance")
        # A peer can authenticate and buffer the proposal one turn early.
        # Its wire round identifies the proposal even before local entry.
        check(not any(e["round"] == r - 1 and (e["event"] in ACTIONS or
                      (e["event"] == "accept" and "propose" in e["phases"])) for e in rows),
              "expected a silent turn without a proposal or local vote")
        check(not any(e["event"] in ("catchup", "reopen") or
                      (e["event"] in ("enter", "timeout") and e not in (before, after, advance))
                      for e in rows
                      if stamp(before) <= stamp(e) <= stamp(decisions[i])),
              "expected one silent turn followed by the deciding round")
        # Do not filter by target until duplicate or misplaced actions
        # have been ruled out. Otherwise a conflicting vote disappears.
        actions = [e for e in rows if e["round"] == r and e["event"] in ACTIONS]
        check(len({e["event"] for e in actions}) == len(actions),
              "duplicate local action in the successor round")
        check(all(stamp(after) <= stamp(e) <= stamp(decisions[i]) and
                  (e["event"] != "propose" or i == leader) for e in actions),
              "action outside the successor turn or by the wrong proposer")
        initial(before)
        pools[i] = initial(after)
        # In this schedule all three honest responders closed r-1 without
        # voting. The fourth member alone cannot have formed a quorum there.
        check(pools[i] is None or pools[i][0] < r - 1, "certificate from the silent turn")
        check(all(before[key] == after[key] for key in ("locked_round", "locked_slot")),
              "lock changed during silent turn")
        old[i], entries[i] = before, after
        overruns.append(stamp(after) - stamp(before) - timeout)

    offer = one(traces[leader], "propose", r)
    gather = number(entries[leader]["gather_ns"])
    cutoff = stamp(entries[leader]) + gather
    check(gather < timeout and stamp(offer) - number(offer["cost_ns"]) >= cutoff,
          "proposal precedes gather cutoff or gather reaches expiry")
    check(offer["slot"] == slot, "proposal differs from the decision")
    prior_skew = skew(list(old.values()), errors)
    successor_skew = skew(list(entries.values()), errors)
    # The greatest pairwise duration is last decision minus first entry.
    # Only wall timestamps share an origin across processes.
    elapsed = maximum([interval(first, last, errors)
                       for first in old.values() for last in decisions.values()])
    answer = dict(round=r, slot=slot, responders=ids, missed_proposer=missed, proposer=leader,
                  timeout_ns=timeout, gather_ns=gather, prior_skew_ns=prior_skew,
                  successor_skew_ns=successor_skew, max_overrun_ns=max(overruns),
                  justification_round=offer["justification_round"], elapsed_ns=elapsed,
                  entry_bound_ns=prior_skew[1] + max(overruns), deadline_ns=None,
                  finish_status="unassessed")
    summaries = []
    for i, evidence in pools.items():
        if evidence is None:
            continue
        summary = timed_summary(i, leader, entries, evidence, traces[leader], matches, cutoff)
        if summary is None:
            return dict(answer, incomplete=f"no timely matched summary from validator {i}")
        summaries.append(summary)
    # Additional arrivals are allowed. Check that the actual choice used
    # the newest eligible evidence available before proposal construction.
    known = [pools[leader]] if pools[leader] else []
    accepted = set()
    for e in traces[leader]:
        if e["round"] != r:
            continue
        if e["event"] == "accept" and "valid_digest" in e:
            advertised = e["slots"][e["phases"].index("valid")]
            accepted.add((e["peer"], e["valid_round"], advertised, e["valid_digest"]))
        elif e["event"] == "summary":
            check(stamp(entries[leader]) <= stamp(e) <= stamp(offer) - offer["cost_ns"],
                  "applied evidence outside proposal selection")
            check(number(e["peer"]) in PEERS and e["peer"] != leader and
                  number(e["valid_round"]) < r - 1 and number(e["slot"]) in (1, 2),
                  "invalid applied evidence")
            digest(e["valid_digest"])
            check((e["peer"], e["valid_round"], e["slot"], e["valid_digest"]) in accepted,
                  "applied evidence has no matching authenticated receipt")
            known.append((e["valid_round"], e["slot"], e["valid_digest"]))
    if known:
        newest = max(k for k, _, _ in known)
        check((number(offer["justification_round"]), slot, offer["justification_digest"]) in known
              and offer["justification_round"] == newest and
              all(s == slot for k, s, _ in known if k == newest), "wrong proposal backing")
    else:
        check(offer["justification_round"] is None and offer["justification_digest"] is None,
              "unobserved proposal backing")

    local = max((s["local_ns"] for s in summaries), default=0)
    delivery = max((s["delivery_ns"] for s in summaries), default=0)
    answer.update(summaries=summaries, max_summary_work_ns=local, max_summary_delivery_ns=delivery,
                  evidence_margin_ns=gather - answer["entry_bound_ns"] - local - delivery)
    if any(decisions[i]["via"] != "votes" for i in ids):
        return dict(answer, incomplete="a decision arrived as a complete certificate")
    phases = assess_round(ids, r, slot, traces, matches, errors, gather_ns=gather)
    if phases["budget_ns"] is None:
        return dict(answer, incomplete=phases["incomplete"])
    delivery = max(delivery, phases["max_emission_to_accept_ns"][1])
    stage = phases["max_stage_ns"]
    answer.update(max_stage_ns=stage, max_delivery_ns=delivery,
                  **bounds(prior_skew[1], max(overruns), local, delivery, gather, stage, timeout))
    if answer["deadline_ns"] is None:
        answer["incomplete"] = "insufficient gather interval or phase timeout"
    answer["finish_status"] = finish_status(elapsed, answer["deadline_ns"])
    return answer


def analyze(root, committee, height, r, slot, clock_error_ms):
    digest(committee)
    check(number(height) > 0 and number(r) > 0, "expected positive height and successor round")
    ids = [i for i in PEERS if i != (r - 1) % 4]
    errors = {i: number(clock_error_ms) * MS for i in ids}
    traces, repeated = {}, set()
    for i in ids:
        path = root / f"v{i}/events-{height}.jsonl"
        rows, _, ambiguous = segment(path, i, committee, height, slot, r, errors[i])
        traces[i] = rows
        repeated.update(ambiguous)
    check(len({rows[0]["scope"] for rows in traces.values()}) == 1, "different candidate scopes")
    stats, matches = links(traces, errors, repeated)
    return dict(schema="vertra-entry-v1", committee=committee, height=height,
                scope=traces[ids[0]][0]["scope"], clock_error_ms=clock_error_ms,
                matched_frames=stats["deliveries"], **assess(traces, r, slot, errors, matches))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("height", type=int)
    parser.add_argument("round", type=int)
    parser.add_argument("slot", type=int, choices=(1, 2))
    parser.add_argument("--clock-error-ms", type=int, required=True, help="absolute error per peer")
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(args.root, args.committee, args.height, args.round,
                                 args.slot, args.clock_error_ms), indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))
