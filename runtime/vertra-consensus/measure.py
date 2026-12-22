"""Compare a pinned four-station exercise. Operator observations are not certificates."""

import argparse
from collections import defaultdict
from ipaddress import IPv4Address
import json
from pathlib import Path

from dispatch import Context, check, digest, read, unique_fields
from peer import MAX_EVENT, MAX_LOG, PEERS, RECORD_NAMES
from preflight import MAX_REPORT, validate_report

MS = 1_000_000
ACTIONS = ("propose", "prevote", "precommit", "decide")


def decode(data):
    value = json.loads(data, object_pairs_hook=unique_fields)
    check(type(value) is dict, "expected a JSON object")
    return value


def number(value):
    check(type(value) is int and 0 <= value < 2**64, "expected an unsigned integer")
    return value


def interval(start, end, errors):
    """Wall-clock interval with independent absolute error on both endpoints."""
    uncertainty = errors[start["id"]] + errors[end["id"]]
    delta = end["wall_ns"] - start["wall_ns"]
    check(delta + uncertainty >= 0, "receive precedes send outside clock uncertainty")
    return [max(0, delta - uncertainty), delta + uncertainty]


def maximum(bounds):
    return [max(column) for column in zip(*bounds)] if bounds else None


def skew(entries, errors):
    """Largest pairwise entry difference. A singleton has zero skew."""
    bounds = []
    for a in entries:
        for b in entries:
            if a["id"] != b["id"] and a["wall_ns"] >= b["wall_ns"]:
                bounds.append(interval(b, a, errors))
    return maximum(bounds) or [0, 0]


def segment(path, i, committee, height, slot, expected_round, clock_error):
    """Use just the process that decided. Never bridge a restart with a local clock."""
    raw = read(path, MAX_LOG)
    check(raw.endswith(b"\n"), "incomplete event log")
    processes = []
    decisions = []
    scopes = set()
    origins = {}
    repeated = set()
    for line in raw.splitlines():
        check(len(line) < MAX_EVENT, "oversized event")
        e = decode(line)
        check(number(e["id"]) == i and number(e["height"]) == height, "wrong event origin")
        for field in ("pid", "round", "monotonic_ns", "wall_ns", "elapsed_ns"):
            number(e[field])
        kind = e["event"]
        check(kind != "truncated", "event log reached its limit")
        if kind == "context":
            check(e["committee"] == committee, "wrong event committee")
            digest(e["scope"])
            scopes.add(e["scope"])
            check(number(e["timeout_ns"]) > 0, "wrong timeout")
            if "precommit_timeout_ns" in e:
                check(number(e["precommit_timeout_ns"]) > 0, "wrong precommit timeout")
            processes.append([])
        check(processes, "missing measured process context")
        rows = processes[-1]
        if rows:
            check(e["pid"] == rows[0]["pid"] and e["monotonic_ns"] >= rows[-1]["monotonic_ns"]
                  and e["monotonic_ns"] - rows[0]["monotonic_ns"] == e["elapsed_ns"] - rows[0]["elapsed_ns"],
                  "inconsistent local clock or process")
        if kind in ("accept", "send"):
            check(number(e["peer"]) in PEERS and e["peer"] != i, "invalid link")
            digest(e["frame"])
            phases, slots = e["phases"], e["slots"]
            check(type(phases) is list and type(slots) is list and len(phases) == len(slots)
                  and all(p in RECORD_NAMES for p in phases) and len(set(phases)) == len(phases)
                  and all(number(s) in (1, 2) for s in slots), "invalid phase records")
            if "valid_round" in e or "valid_digest" in e:
                check("valid" in phases and number(e["valid_round"]) <= e["round"],
                      "invalid advertised certificate")
                digest(e["valid_digest"])
            if kind == "accept":
                number(e["verify_ns"])
            else:
                check(number(e["delay_ms"]) <= 60000, "invalid injected delay")
            link = (i, e["peer"]) if kind == "send" else (e["peer"], i)
            key = (*link, e["frame"])
            if origins.setdefault(key, len(processes)) != len(processes):
                repeated.add(key)
        if kind in ACTIONS:
            check(number(e["slot"]) in (1, 2), "invalid action slot")
            number(e["cost_ns"])
        if kind == "decide":
            check(e["round"] == expected_round and e["slot"] == slot and e["via"] in ("votes", "relay"),
                  "decision disagrees with receipt")
            decisions.append((rows, e))
        rows.append(e)
    check(len(scopes) == 1 and len(decisions) == 1, "expected one scope and one decision per validator")
    rows, decision = decisions[0]
    offsets = [e["wall_ns"] - e["monotonic_ns"] for e in rows]
    check(max(offsets) - min(offsets) <= 2 * clock_error, "wall clock moved outside declared error")
    entries = [e for e in rows if e["event"] == "enter" and e["round"] == expected_round]
    if entries:
        elapsed = decision["monotonic_ns"] - entries[0]["monotonic_ns"]
        check(len(entries) == 1 and number(decision.get("round_elapsed_ns")) == elapsed,
              "inconsistent round time")
    else:
        check(decision["via"] == "relay" and "round_elapsed_ns" not in decision, "missing round entry")
    return rows, decision, repeated


def links(traces, errors, ambiguous):
    """Pair exact frames on a directed link. An unmatched attempt says nothing about delivery."""
    sent, received = {}, {}
    for i, rows in traces.items():
        for e in rows:
            if e["event"] not in ("send", "accept"):
                continue
            sending = e["event"] == "send"
            a, b = (i, e["peer"]) if sending else (e["peer"], i)
            table = sent if sending else received
            key = a, b, e["frame"]
            check(key not in table, "duplicate frame observation")
            table[key] = e
    matches = []
    for key, arrival in received.items():
        if key not in sent or key in ambiguous:
            continue
        attempt = sent[key]
        check(all(attempt.get(k) == arrival.get(k)
                  for k in ("round", "phases", "slots", "valid_round", "valid_digest")),
              "frame metadata disagrees across peers")
        bounds = interval(attempt, arrival, errors)
        matches.append((attempt, arrival, bounds))
    summary = dict(deliveries=len(matches), ambiguous_frames=len(ambiguous),
                   unmatched_accepts=len(received) - len(matches),
                   unmatched_attempts=len(sent) - len(matches),
                   max_attempt_to_accept_ns=maximum([m[2] for m in matches]),
                   max_verify_ns=max((m[1]["verify_ns"] for m in matches), default=None),
                   injected_ms=sorted({m[0]["delay_ms"] for m in matches}))
    # A long attempt to reach an absent peer can be an empty status frame.
    # A single snapshot can also carry both kinds of vote.
    samples = defaultdict(list)
    for attempt, _, bounds in matches:
        for phase in attempt["phases"] or ["heartbeat"]:
            samples[phase].append(bounds)
    summary["by_phase"] = {k: dict(deliveries=len(v), max_attempt_to_accept_ns=maximum(v))
                           for k, v in samples.items()}
    return summary, matches


def assess_round(ids, r, slot, traces, matches, errors, *, gather_ns=0):
    """Check timing coverage of a single, explicitly identified responsive set.

    A certificate can arrive before the individual shares. A valid decision in
    that case need not yield a complete trace of the buffered round in Lean.
    """
    actions = {}
    for i in ids:
        for e in traces[i]:
            name = e["event"]
            if e["round"] == r and (name == "enter" or (name in ACTIONS and e["slot"] == slot)):
                check((i, name) not in actions, "duplicate local action")
                actions[i, name] = e
    leader = r % 4
    out = dict(ids=ids, round=r, proposer=leader, budget_ns=None)
    if not ids:
        return dict(out, entry_skew_ns=None, incomplete="all decisions were learned by relay")
    if not all((i, "enter") in actions for i in ids):
        return dict(out, incomplete="missing round entry")
    entries = [actions[i, "enter"] for i in ids]
    out["entry_skew_ns"] = skew(entries, errors)
    if len(ids) < 3 or leader not in ids:
        return dict(out, incomplete="no deciding quorum including the proposer")
    if (leader, "propose") not in actions or not all(
            (i, phase) in actions for i in ids for phase in ACTIONS[1:]):
        return dict(out, incomplete="missing proposal or individual vote")
    # Earliest authenticated copy of each required phase, including snapshots
    # that carry multiple phases. Monotonic timestamps are local to the receiver.
    arrivals = {}
    for attempt, accepted, _ in matches:
        a, b = attempt["id"], accepted["id"]
        if a not in ids or b not in ids or attempt["round"] != r:
            continue
        for name, choice in zip(attempt["phases"], attempt["slots"]):
            if choice == slot and (a, name) in actions and name != "decide":
                check(attempt["monotonic_ns"] >= actions[a, name]["monotonic_ns"], "send before emission")
                arrivals.setdefault((a, b, name), accepted)

    def local(i, phase):
        return actions[i, phase]["monotonic_ns"]

    work = [local(leader, "propose") - local(leader, "enter") - gather_ns]
    deliveries = []
    missing = late = 0
    for phase, next_phase in zip(ACTIONS, ACTIONS[1:]):
        for b in ids:
            ready = local(b, "enter" if phase == "propose" else phase)
            for a in ([leader] if phase == "propose" else ids):
                if a == b:
                    ready = max(ready, local(a, phase))
                    continue
                arrival = arrivals.get((a, b, phase))
                if arrival is None:
                    missing += 1
                    continue
                deliveries.append(interval(actions[a, phase], arrival, errors))
                ready = max(ready, arrival["monotonic_ns"])
            duration = local(b, next_phase) - ready
            if duration < 0:
                late += 1
            work.append(duration)
    out.update(missing_links=missing, early_transitions=late,
               max_emission_to_accept_ns=maximum(deliveries))
    if missing or late or min(work) < 0:
        return dict(out, incomplete="not all required individual records observed before the next action")
    p = max(work)
    d = out["max_emission_to_accept_ns"][1]
    out.update(max_stage_ns=p, budget_ns=out["entry_skew_ns"][1] + gather_ns + 4 * p + 3 * d)
    return out


def preflights(root, committee, height, *, require_separation=False):
    """Compare all four public checks before delivery, without opening any private home."""
    digest(committee)
    check(number(height) > 0, "invalid height")
    configs = []
    for i in PEERS:
        path = root / f"v{i}" / f"preflight-{height}.json"
        cfg = validate_report(decode(read(path, MAX_REPORT)))
        check(cfg["id"] == i and cfg["committee"] == committee and cfg["signer_height"] in (height - 1, height),
              "wrong preflight identity, committee or signer height")
        configs.append(cfg)
    check(len({c["configuration_sha256"] for c in configs}) == 1, "different trust configurations")
    for key in ("tls_sha256", "signing_key_sha256"):
        check(len({c[key] for c in configs}) == 4, "repeated validator identity")
    check(len({c[k] for c in configs for k in ("peer", "intake")}) == 8, "endpoint collision")
    separate = all(c["guard_distinct_device"] for c in configs)
    hosts = len({c["host"] for c in configs})
    domains = len({c[k] for c in configs for k in ("failure_domain", "guard_domain")})
    if require_separation:
        addresses = [IPv4Address(c[k].split(":")[0]) for c in configs for k in ("peer", "intake")]
        check(separate and hosts == 4 and domains == 8 and not any(ip.is_loopback for ip in addresses)
              and len(set(addresses[::2])) == 4, "separate hosts and guard domains required")
    return configs, dict(declared_hosts=hosts, declared_domains=domains, separate_devices=separate,
                         configuration_sha256=configs[0]["configuration_sha256"])


def analyze(root, committee, height, parent, checkpoint, *, require_separation=False):
    context = Context(committee, height, parent)
    digest(checkpoint)
    configs, placement = preflights(root, committee, height, require_separation=require_separation)
    traces, errors, peers = {}, {}, []
    ambiguous = set()
    participants, entered = defaultdict(list), defaultdict(list)
    common = None
    for i, cfg in enumerate(configs):
        home = root / f"v{i}"
        errors[i] = cfg["clock_uncertainty_ms"] * MS
        receipt = decode(read(home / f"receipt-{height}.json"))
        check(number(receipt["id"]) == i and receipt["committee"] == committee and receipt["parent"] == parent,
              "wrong receipt context")
        result = receipt["result"]
        for field in ("checkpoint", "history", "state"):
            digest(result[field])
        check(result["height"] == str(height) and result["checkpoint"] == checkpoint, "wrong checkpoint or height")
        slot = int(result["live"]) - 2 * (height - 1)
        r = number(int(result["round"]))
        check(slot in (1, 2) and result["live"] == str(int(result["live"])) and result["round"] == str(r),
              "invalid receipt target or round")
        rows, decision, repeated = segment(home / f"events-{height}.jsonl", i, context.committee,
                                           height, slot, r, errors[i])
        ambiguous.update(repeated)
        previous = home / f"interrupted-{height}.jsonl"
        if previous.exists():
            # An identical signed frame from the earlier process may already
            # have been accepted before this process started. Exclude the
            # ambiguous link from latency calculations, even on one host.
            earlier = set()
            for line in read(previous, MAX_LOG).splitlines():
                check(len(line) < MAX_EVENT, "oversized interrupted event")
                event = decode(line)
                check(number(event["id"]) == i and number(event["height"]) == height,
                      "wrong interrupted event origin")
                if event["event"] == "send":
                    earlier.add((i, number(event["peer"]), event["frame"]))
            ambiguous.update((i, e["peer"], e["frame"]) for e in rows if e["event"] == "send"
                             and (i, e["peer"], e["frame"]) in earlier)
        check(receipt.get("scope") == rows[0]["scope"], "receipt and candidate scope differ")
        check(cfg["checked_at_ms"] * MS <= rows[0]["wall_ns"] + 2 * errors[i],
              "preflight postdates the deciding process")
        traces[i] = rows
        frozen = {k: result[k] for k in ("history", "state", "spent", "live")}
        frozen["scope"] = rows[0]["scope"]
        if common is None:
            common = frozen
        check(common == frozen, "different targets, histories or successors")
        entered[r].extend(e for e in rows if e["event"] == "enter" and e["round"] == r)
        if decision["via"] == "votes":
            participants[r].append(i)
        timings = {k: None if receipt[k] is None else number(receipt[k])
                   for k in ("intake_ns", "admission_ns", "commit_ns")}
        if "precommit_timeout_ns" in rows[0]:
            timings["precommit_timeout_ns"] = rows[0]["precommit_timeout_ns"]
        costs = {e["event"]: e["cost_ns"] for e in rows if e["event"] in ACTIONS and e["round"] == r}
        peers.append(dict(id=i, via=decision["via"], round=r, process_ns=decision["elapsed_ns"],
                          action_cost_ns=costs,
                          round_ns=decision.get("round_elapsed_ns"), clock_error_ns=errors[i],
                          timeout_ns=rows[0]["timeout_ns"], **timings))
    summary, matches = links(traces, errors, ambiguous)
    rounds = []
    for r, entries in sorted(entered.items()):
        group = assess_round(participants[r], r, slot, traces, matches, errors)
        group["entered_ids"] = [e["id"] for e in entries]
        group["all_entry_skew_ns"] = skew(entries, errors) if entries else None
        rounds.append(group)
    return dict(schema="vertra-observations-v1", committee=committee, height=height, parent=parent,
                checkpoint=checkpoint, **common, **placement,
                peers=peers, links=summary, rounds=rounds)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    parser.add_argument("committee")
    parser.add_argument("height", type=int)
    parser.add_argument("parent", nargs="?")
    parser.add_argument("checkpoint", nargs="?")
    parser.add_argument("--preflight-only", action="store_true")
    parser.add_argument("--require-separation", action="store_true")
    try:
        args = vars(parser.parse_args())
        if args.pop("preflight_only"):
            if args.pop("parent") is not None or args.pop("checkpoint") is not None:
                parser.error("preflight takes only the report directory, committee and height")
            _, result = preflights(**args)
        else:
            if args["checkpoint"] is None:
                parser.error("supply both parent and checkpoint pins")
            result = analyze(**args)
        print(json.dumps(result, indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
