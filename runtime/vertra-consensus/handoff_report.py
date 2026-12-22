"""Reconcile a single-recipient restart against both payments and approved relay leaves.

This offline check verifies signed route material and the public station
records. The live run additionally checks private signer state, actual TLS
refusals, packet signatures, both quorum pairs and both wallet restores.
"""

import argparse
import json
from pathlib import Path

from dispatch import check, digest
import follow_report
from follow_report import record
from measure import number
import rejoin_report
import resend_report
import resend_trace


def check_delivery(events, restart):
    """Bind both sends to the same verified frame and each receiver's own order."""
    broadcast = resend_report.verify_broadcast(restart, events)
    frame = broadcast["frame"]
    sender = events[3]
    sends = [e["peer"] for e in sender if e["event"] == "send" and e["frame"] == frame]
    check(sends == [1, 2], "unexpected recovered delivery order")
    first, second = events[1], events[2]
    copies = [e for e in first if e["event"] == "duplicate_prevote"]
    check(len(copies) == 1 and copies[0]["frame"] == frame and
          copies[0]["ballot_digest"] == restart["reserved_digest"],
          "duplicate differs from the first delivery")
    repeats = first.index(copies[0])
    check(not any(e["event"] in ("precommit", "decide") or
                  e["event"] in ("send", "accept") and e["peer"] == 2 for e in first[:repeats]),
          "early quorum or exchange with the isolated voter")
    initial = next(e for e in second if e["event"] == "accept")
    check(initial["peer"] == 3 and initial["frame"] == frame and
          not any(e["event"] in ("prevote", "precommit", "decide") for e in second[:second.index(initial)]),
          "voter two did not receive the retry first")
    return dict(**broadcast, before_interruption=[1], first_receipt_after_restart=[2],
                duplicate_at=1, unchanged_support=list(map(number, copies[0]["voters"])))


def analyze(root, committee, first_checkpoint, second_checkpoint, before_backup, after_backup,
            before_configuration):
    import rotation_report
    check(digest(before_backup) != digest(after_backup), "expected different backup pins")
    change = rotation_report.analyze(root, committee, first_checkpoint, second_checkpoint,
                                     before_backup=before_backup, after_backup=after_backup,
                                     before_configuration=before_configuration)
    chain = follow_report.analyze(root, committee, first_checkpoint, second_checkpoint,
                                  retry_station=3, rotation=change)
    restart = record(root / "restart.json")
    rejoin_report.verify_readmission(restart, chain, record(root / "v3/receipt-2.json"),
                                     record(root / "delivery-2.json"))
    trace = resend_trace.analyze(root, committee, restart["reserved_digest"], partial=True)
    resend_report.verify_interruption(restart, chain, trace, schema="vertra-station-handoff-v1")
    events = {i: rejoin_report.messages(root, i) for i in resend_trace.ACTIVE}
    rejoin_report.verify_reservations(record(root / "reservations.json"), chain, events)
    delivery = check_delivery(events, restart)
    return dict(schema="vertra-funded-handoff-v1", chain=chain, rotation=change, restart=restart,
                trace=trace, broadcast=delivery, reservation=rejoin_report.expected_state(3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for name in ("committee", "first_checkpoint", "second_checkpoint", "before_backup", "after_backup",
                 "before_configuration"):
        parser.add_argument(name)
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, ValueError, IndexError, TypeError, OSError, StopIteration) as error:
        parser.error(str(error) or "incomplete handoff evidence")
