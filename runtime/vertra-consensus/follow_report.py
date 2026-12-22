"""Cross-check a two-height operator record against three independent pins.

These local observations are diagnostic. Only the ledger and registered
signature verifiers validate payment evidence.
"""

import argparse
import json
from pathlib import Path

from dispatch import MAX_ATTEMPTS, check, digest, read
from history import validate
import measure
from peer import MAX_LOG, PEERS
from shared import observe_one
from stale import check_witnesses


def record(path):
    return measure.decode(read(path, 64 * 1024))


def delivery(row, summary, *, retry_station=None):
    for field in ("committee", "height", "parent", "checkpoint"):
        check(row[field] == summary[field], "delivery for a different payment")
    digest(row["observation_sha256"])
    recipients = row["recipients"]
    check(measure.number(row["attempt_limit"]) == MAX_ATTEMPTS and
          [measure.number(r["id"]) for r in recipients] == list(PEERS), "wrong relay coverage")
    check(len({digest(r["submission_sha256"]) for r in recipients}) == 4, "repeated submission")
    for i, item in enumerate(recipients):
        attempts = item["attempts"]
        check(set(attempts) == {"relay", "backup"}
              and measure.number(attempts["backup"]) == 1 + int(i == 1) + int(i == retry_station)
              and measure.number(attempts["relay"]) == int(i == 1 or (i == 0 and row["height"] == 1)),
              "wrong backup delivery or retries")


def station_rows(root, pin, height, parent, checkpoint, expected_round, late, *, retry_station=None,
                 partial=False, locked=False):
    summary = measure.analyze(root, pin, height, parent, checkpoint)
    check(summary == record(root / f"summary-{height}.json"), "station summary differs from traces")
    # In a partial delivery the pre-crash and post-crash sends have
    # identical bytes. Only the five-log checker can pair their receipts.
    links = summary["links"]
    # With a locked retry, the three original deliveries (two prevotes
    # and a precommit) come from the interrupted log. The recovered
    # envelope omits the prevote, so none of the three is ambiguous.
    check(links["unmatched_accepts"] == (3 if locked else int(partial))
          and (not locked or links["ambiguous_frames"] == 0)
          and (not partial or links["ambiguous_frames"] == 1) and all(
        item["round"] == expected_round and item["via"] == ("relay" if i == late else "votes")
        for i, item in enumerate(summary["peers"])), "unexpected vote or late relay")
    configs, _ = measure.preflights(root, pin, height)
    check(all(c["signer_height"] == height - 1 for c in configs), "wrong prior signer height")
    rows = [record(root / f"v{i}/receipt-{height}.json") for i in PEERS]
    result, admission = rows[0]["result"], rows[0]["admission"]
    check(all(row["admission"] == admission and row["result"] == result for row in rows),
          "inconsistent admissions or decisions")
    validated = validate(result, height, expected_round=expected_round)
    fields = admission.split()
    check(len(fields) == 4 and fields[:2] == ["ready", f"height={height}"]
          and fields[2].startswith("first=") and fields[3].startswith("second="), "missing funded admission")
    choices = [x.split("=", 1)[1] for x in fields[2:]]
    check(digest(choices[0]) != digest(choices[1]) and
          choices[validated["slot"] - 1] == validated["state"], "admitted successor differs")
    delivery(record(root / f"delivery-{height}.json"), summary, retry_station=retry_station)
    return summary, configs, validated


def check_probe(row, first, second, events):
    check(row["schema"] == "vertra-stale-v1" and row["committee"] == first["committee"] == second["committee"]
          and row["source_scope"] == first["scope"] != second["scope"] == row["scope"],
          "probe belongs to another roster or height")
    required = dict(source_height=1, height=2, receiver=0, ballot_signer=1, ballot_round=5, slot=2,
                    stale_rejected=3, current_accepted=2, final_round=0, unchanged_guards=4, unchanged_nodes=4)
    check(all(measure.number(row[k]) == value for k, value in required.items())
          and row["original_prevote_verified"] is True and row["rewrapped_vote_rejected"] is True,
          "incomplete stale replay check")
    for name, turn in (("reports", 5), ("controls", 0)):
        check([(measure.number(item["sender"]), measure.number(item["round"])) for item in row[name]]
              == [(2, turn), (1, turn)], "expected both distinct sending keys")
    labels = [item["frame"] for item in row["reports"] + row["controls"]]
    check(len({digest(value) for value in labels + [row["voted_frame"]]}) == 5,
          "repeated frame digest")
    digest(row["ballot_digest"])
    check_witnesses(events, labels[:2], row["voted_frame"], row["ballot_digest"])


def check_recovery(row, first, second):
    check(row["schema"] == "vertra-routed-recovery-v1" and
          row["committee"] == first["committee"] == second["committee"] and
          row["parent"] == first["checkpoint"] == second["parent"] and row["target"] == second["checkpoint"]
          and row["history"] == second["history"] and row["state"] == second["state"]
          and list(map(measure.number, row["rounds"])) == [6, 1]
          and list(map(measure.number, row["spent"])) == [0, 2] and row["live"] == 3
          and row["height"] == 2 and measure.number(row["wallet_bit"]) == 1,
          "reader disagrees with the payment chain")
    pairs = row["certificate_pair_sha256"]
    check(len(pairs) == 2 and len({digest(s) for s in pairs}) == 2
          and all(row[k] is True for k in ("certificates_equal", "providers_offline",
                                         "prefix_retained_before_successor")),
          "missing prior check or certificate comparison")


def analyze(root, committee, first_checkpoint, second_checkpoint, *, retry_station=None,
            rotation=None):
    check(digest(first_checkpoint) != digest(second_checkpoint), "expected two checkpoint pins")
    a, before, first = station_rows(root, committee, 1, "genesis", first_checkpoint, 6, 3)
    locked = rotation is not None and "installation" in rotation
    b, after, second = station_rows(root, committee, 2, first_checkpoint, second_checkpoint, 1, 0,
                                    retry_station=retry_station, partial=rotation is not None and not locked,
                                    locked=locked)
    if rotation is not None:
        check(retry_station == 3 and
              a["configuration_sha256"] == rotation["before_configuration"] !=
              rotation["after_configuration"] == b["configuration_sha256"],
              "relay change disagrees with the two preflights")
    for i in PEERS:
        check((rotation is not None or before[i]["configuration_sha256"] == after[i]["configuration_sha256"])
              and all(before[i][k] == after[i][k] for k in
                      ("signing_key_sha256", "tls_sha256", "peer", "intake")),
              "station identity or configuration changed")
    timing = observe_one(root, committee, True)
    check(record(root / "round-six.json") == timing and timing["expiry_forced"]
          and timing["timeout_before_earliest_offer"]
          and timing["finish_status"] == timing["total_finish_status"] == "within_deadline",
          "round-six timing not established")
    journal = record(root / "journal.json")
    check(journal["schema"] == "vertra-entry-journal-v1" and journal["funded"] is True
          and journal["committee"] == committee and journal["scope"] == a["scope"]
          and (journal["height"], journal["slot"], journal["round"], journal["journals"], journal["ballots"])
          == (1, 2, 6, 4, 15) and journal["rejected"] == ["missing_switch", "replaced_switch"],
          "wrong funded round-six journal")
    events = [[measure.decode(line) for line in read(root / f"v{i}/events-1.jsonl", MAX_LOG).splitlines()]
              for i in range(3)]
    probe = record(root / "stale.json")
    check_probe(probe, a, b, events)
    recovery = record(root / "recovery-2.json")
    check_recovery(recovery, a, b)
    return dict(schema="vertra-follow-v1", committee=committee, configuration=a["configuration_sha256"],
                validators=list(PEERS), rounds=[6, 1], first=first, second=second,
                source_scope=a["scope"], scope=b["scope"], prior_ballots=journal["ballots"],
                old_frames_rejected=probe["stale_rejected"], rewrapped_vote_rejected=True,
                current_controls=probe["current_accepted"], via_backup=[4, 4],
                certificate_pair_sha256=recovery["certificate_pair_sha256"], wallet_bit=recovery["wallet_bit"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for field in ("committee", "first_checkpoint", "second_checkpoint"):
        parser.add_argument(field)
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (OSError, KeyError, ValueError, TypeError, IndexError) as error:
        parser.error(str(error))
