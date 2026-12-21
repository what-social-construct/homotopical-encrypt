"""Cross-check a funded station restart from the original three public pins.

Run after the issuer, both relays and the two object mirrors disconnect.
These observations diagnose one local schedule. Only the ledger and signer
checks in the live exercise establish the payment and reservation evidence.
"""

import argparse
import json
from pathlib import Path
import signal

from dispatch import check, digest, read
import follow_report
from follow_report import record
from measure import decode, number
from peer import MAX_LOG, PHASES
import rejoin_trace


ACTIVE = rejoin_trace.ACTIVE


def messages(root, i):
    return [decode(line) for line in read(root / f"v{i}/events-2.jsonl", MAX_LOG).splitlines()]


def ballot_hashes(events):
    votes = [e for e in events if e["event"] in PHASES]
    check([(e["event"], number(e["round"]), number(e["slot"])) for e in votes] ==
          [(phase, 1, 1) for phase in PHASES], "unexpected ballot sequence")
    return [e["ballot_digest"] for e in votes]


def expected_state(i):
    return dict(id=i, height=2, round=1, step="precommit", candidate=1, locked_round=1, locked_candidate=1)


def verify_socket(events, trace):
    """The single receiver's clock orders all the relevant incoming frames."""
    reports = trace["reports"]
    first, second = [next(n for n, e in enumerate(events)
                          if e["event"] == "ahead" and e["frame"] == row["frame"]) for row in reports]
    marker = next(n for n, e in enumerate(events)
                  if e["event"] == "accept" and e["frame"] == trace["marker"]["frame"])
    dropped, repeats = [], []
    for index, e in enumerate(events):
        if e["event"] == "discard":
            check(first < index < marker and number(e["round"]) == 0 and e["reason"] == "scope",
                  "unexpected scope rejection")
            dropped.append((index, e["frame"]))
        elif e["event"] == "repeat":
            check(first < index < second and number(e["round"]) == 0 and number(e["peer"]) == 2 and
                  number(e["reported_round"]) == 1 and e["frame"] == reports[0]["frame"],
                  "different repeated report")
            repeats.append(index)
    check([label for _, label in dropped] == trace["excluded_frames"] and len(dropped) == 3,
          "old frames missing or reordered on the socket")
    check(any(dropped[-1][0] < index < marker for index in repeats) and marker < second,
          "missing exact retry between stale traffic and the marker")
    jump = next(e for e in events if e["event"] == "catchup")
    elapsed = jump["monotonic_ns"] - events[1]["monotonic_ns"]
    check(0 < elapsed < number(events[0]["timeout_ns"]), "receiver alarm did not cover the jump")
    return dict(discarded=len(dropped), repeated=len(repeats), jump_elapsed_ns=elapsed,
                timeout_ns=events[0]["timeout_ns"])


def verify_restart(info, chain, receipt, delivery):
    check(info["schema"] == "vertra-station-restart-v1" and number(info["exit_signal"]) == signal.SIGKILL
          and info["idle_before_launch"] is True, "missing abrupt process restart")
    verify_readmission(info, chain, receipt, delivery)


def verify_readmission(info, chain, receipt, delivery):
    check(info["committee"] == chain["committee"]
          and number(info["receiver"]) == 3 and number(info["height"]) == 2
          and info["parent"] == chain["first"]["checkpoint"] and info["prior_history"] == chain["first"]["history"]
          and info["admission"] == receipt["admission"], "wrong readmission")
    check(number(info["first_pid"]) > 0 and number(info["restart_pid"]) > 0 and
          info["first_pid"] != info["restart_pid"], "missing station restart")
    check(all(info[k] is True for k in ("unchanged_inbox", "unchanged_guard", "unchanged_parent",
                                       "unchanged_targets")),
          "restart did not preserve admission")
    item = delivery["recipients"][3]
    check(number(item["id"]) == 3 and item["submission_sha256"] == info["submission_sha256"]
          and list(map(number, info["attempts"])) == [1, 2]
          and number(item["attempts"]["backup"]) == 2 and number(item["attempts"]["relay"]) == 0,
          "different submission or backup retries")


def verify_reservations(rows, chain, events):
    check(rows["schema"] == "vertra-reservations-v1" and rows["committee"] == chain["committee"]
          and rows["checkpoint"] == chain["second"]["checkpoint"]
          and rows["certificate_pair_sha256"] == chain["certificate_pair_sha256"]
          and len(rows["active"]) == 3, "different comparison history or certificates")
    for i, row in zip(ACTIVE, rows["active"]):
        state = row["status"]
        check(state == expected_state(i) and all(type(v) is int for k, v in state.items() if k != "step")
              and row["history"] == chain["second"]["history"] and row["scope"] == chain["scope"]
              and row["ballots"] == ballot_hashes(events[i]), "reservation differs from the active signers")
        for value in row["ballots"]:
            digest(value)


def analyze(root, committee, first_checkpoint, second_checkpoint):
    chain = follow_report.analyze(root, committee, first_checkpoint, second_checkpoint, retry_station=3)
    trace = rejoin_trace.analyze(root, committee, record(root / "stale.json"))
    restart = record(root / "restart.json")
    verify_restart(restart, chain, record(root / "v3/receipt-2.json"), record(root / "delivery-2.json"))
    events = {i: messages(root, i) for i in ACTIVE}
    verify_reservations(record(root / "reservations.json"), chain, events)
    socket = verify_socket(events[3], trace)
    return dict(schema="vertra-funded-rejoin-v1", chain=chain, restart=restart, socket=socket,
                trace=trace, uninterrupted=[1, 2], reservation=expected_state(3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for name in ("committee", "first_checkpoint", "second_checkpoint"):
        parser.add_argument(name)
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, ValueError, IndexError, TypeError, OSError, StopIteration) as error:
        parser.error(str(error) or "incomplete rejoin evidence")
