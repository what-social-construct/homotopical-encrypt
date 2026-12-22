"""Compare a funded prevote retry with the two pinned payments and signing records.

The live exercise checks the signer reservation, the signed packet and the
quorum bytes. This observer binds their reported hashes to the peer logs,
readmission and subsequent replay. It needs only the public observations.
"""

import argparse
import json
from pathlib import Path
import signal

from dispatch import check, digest
import follow_report
from follow_report import record
from measure import number
import rejoin_report
import resend_trace


def verify_interruption(info, chain, trace, *, schema="vertra-station-resend-v1"):
    check(info["schema"] == schema and "exit_signal" not in info
          and "idle_before_launch" not in info, "expected a post-reservation interruption")
    check(number(info["peer_signal"]) == signal.SIGKILL
          and number(info["interrupted_pid"]) == trace["interrupted_pid"]
          and len({info["first_pid"], info["restart_pid"], trace["interrupted_pid"], trace["resumed_pid"]}) == 4,
          "wrong interrupted peer or station identity")
    cursor = info["cursor"]
    check(cursor == dict(id=3, height=2, round=1, step="prevote", candidate=1,
                         locked_round=None, locked_candidate=None)
          and all(type(cursor[k]) is int for k in ("id", "height", "round", "candidate")),
          "unexpected interrupted reservation")
    check(info["unchanged_reservation"] is True and info["conflict_refused"] is True,
          "missing conflict refusal or reservation continuity")
    check(trace["scope"] == chain["scope"] and info["reserved_digest"] == trace["resumed_digest"]
          and info["prevote_qc"] == trace["prevote_qc"], "different target, ballot or quorum")


def verify_broadcast(info, events):
    """The first sends must carry the bare retry. A later quorum snapshot also
    includes the vote, so merely counting snapshots containing it is insufficient.
    """
    label = info["broadcast_frame"]
    digest(label)
    for recipient in (1, 2):
        first = next((e for e in events[3] if e["event"] == "send" and e["peer"] == recipient), None)
        check(first is not None and first["frame"] == label and first["phases"] == ["prevote"]
              and first["slots"] == [1] and first["round"] == first["local_round"] == 1,
              "first broadcast differs from the reissued prevote")
        copies = [e for e in events[recipient] if e["event"] == "accept"
                  and e["peer"] == 3 and e["frame"] == label]
        check(len(copies) == 1 and copies[0]["phases"] == ["prevote"] and copies[0]["slots"] == [1]
              and copies[0]["round"] == copies[0]["local_round"] == 1,
              "missing directed acceptance of the reissued prevote")
    return dict(sender=3, round=1, slot=1, frame=label, recipients=[1, 2])


def analyze(root, committee, first_checkpoint, second_checkpoint):
    chain = follow_report.analyze(root, committee, first_checkpoint, second_checkpoint, retry_station=3)
    restart = record(root / "restart.json")
    rejoin_report.verify_readmission(restart, chain, record(root / "v3/receipt-2.json"),
                                     record(root / "delivery-2.json"))
    trace = resend_trace.analyze(root, committee, restart["reserved_digest"])
    verify_interruption(restart, chain, trace)
    events = {i: rejoin_report.messages(root, i) for i in resend_trace.ACTIVE}
    rejoin_report.verify_reservations(record(root / "reservations.json"), chain, events)
    broadcast = verify_broadcast(restart, events)
    return dict(schema="vertra-funded-resend-v1", chain=chain, restart=restart, trace=trace,
                broadcast=broadcast, uninterrupted=[1, 2], reservation=rejoin_report.expected_state(3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for name in ("committee", "first_checkpoint", "second_checkpoint"):
        parser.add_argument(name)
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, ValueError, IndexError, TypeError, OSError, StopIteration) as error:
        parser.error(str(error) or "incomplete resend evidence")
