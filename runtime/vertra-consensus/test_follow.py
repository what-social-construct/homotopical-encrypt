"""Offline checks of the evidence joining the two funded station runs."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from dispatch import MAX_ATTEMPTS
import follow_report as report
import measure
from preflight import SCHEMA
from test_shared import PIN, Schedule, tag


FIRST, SECOND = tag("parent"), tag("child")


class FollowingTest(unittest.TestCase):
    def write(self, name, row):
        (self.root / name).write_text(json.dumps(row))

    def change(self, name, **fields):
        row = report.record(self.root / name)
        self.write(name, dict(row, **fields))

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        old = Schedule(6)
        # The proposer sent the isolated vote to the peer that had already left.
        old.emit(1, "send", 5, 335, peer=2, local_round=5, delay_ms=3,
                 phases=["propose", "valid", "prevote"], slots=[2]*3, frame=tag("vote"),
                 valid_round=2, valid_digest=tag(2))
        # Keep the fixture's gaps comfortably above the observer's default error.
        for rows in old.rows:
            for e in rows:
                for k in e:
                    if k.endswith("_ns"):
                        e[k] *= 5
        old.write(self.root)
        self.write("round-six.json", report.observe_one(self.root, PIN, True))
        self.write("journal.json", dict(schema="vertra-entry-journal-v1", committee=PIN, scope=tag(6),
            funded=True, height=1, slot=2, round=6, journals=4, ballots=15,
            rejected=["missing_switch", "replaced_switch"]))
        self.write("stale.json", dict(schema="vertra-stale-v1", committee=PIN, source_scope=tag(6),
            scope=tag(1), source_height=1, height=2, receiver=0, ballot_signer=1, ballot_round=5,
            slot=2, stale_rejected=3, current_accepted=2, final_round=0, unchanged_guards=4,
            unchanged_nodes=4, original_prevote_verified=True, rewrapped_vote_rejected=True,
            reports=[dict(sender=i, round=5, frame=tag(i, 5, ("valid",))) for i in (2, 1)],
            controls=[dict(sender=i, round=0, frame=tag(i)) for i in (2, 1)],
            ballot_digest=tag(1, 5, "prevote"), voted_frame=tag("vote")))
        self.write("recovery-2.json", dict(schema="vertra-routed-recovery-v1", committee=PIN,
            parent=FIRST, target=SECOND, height=2, history=tag("history", 2), state=tag("state", 2),
            rounds=[6, 1], live=3, spent=[0, 2], certificate_pair_sha256=[tag("a"), tag("b")],
            certificates_equal=True, providers_offline=True, prefix_retained_before_successor=True,
            wallet_bit=1))
        for height, turn, parent, target in ((1, 6, "genesis", FIRST), (2, 1, FIRST, SECOND)):
            recipients = []
            state = tag("state", height)
            choices = [tag("other"), state] if height == 1 else [state, tag("other")]
            for i in range(4):
                self.write(f"v{i}/preflight-{height}.json", dict(schema=SCHEMA, id=i, committee=PIN,
                    signing_key_sha256=tag("key", i), tls_sha256=tag("tls", i),
                    configuration_sha256=tag("config"), peer=f"127.0.0.1:{4000+i}",
                    intake=f"127.0.0.1:{5000+i}", host="local", failure_domain="shared",
                    guard_domain="shared", guard_distinct_device=False, checked_at_ms=1000,
                    clock_uncertainty_ms=1, signer_height=height-1))
                self.write(f"v{i}/receipt-{height}.json", dict(id=i, committee=PIN, parent=parent,
                    scope=tag(turn), intake_ns=1, admission_ns=2, commit_ns=3,
                    admission=f"ready height={height} first={choices[0]} second={choices[1]}",
                    result=dict(height=str(height), checkpoint=target, round=str(turn), state=state,
                                history=tag("history", height), live=str(height+1),
                                spent="0" if height == 1 else "0,2")))
                recipients.append(dict(id=i, submission_sha256=tag("submission", height, i),
                    attempts=dict(backup=1+int(i == 1), relay=int(i == 1 or (i == 0 and height == 1)))))
                if height == 2:
                    # No claim about complete phase timing at this height.
                    events = [dict(event="context", committee=PIN, scope=tag(1), timeout_ns=100),
                              dict(event="enter"), dict(event="decide", slot=1, cost_ns=1,
                                  round_elapsed_ns=1, via="relay" if i == 0 else "votes")]
                    path = self.root / f"v{i}/events-2.jsonl"
                    path.write_text("".join(json.dumps(dict(e, id=i, pid=i+1, height=2, round=1,
                        elapsed_ns=t, monotonic_ns=t, wall_ns=10**10+t))+"\n" for t, e in enumerate(events)))
            self.write(f"delivery-{height}.json", dict(committee=PIN, parent=parent, height=height,
                checkpoint=target, recipients=recipients, attempt_limit=MAX_ATTEMPTS,
                observation_sha256=tag("ticks", height)))
            self.write(f"summary-{height}.json", measure.analyze(self.root, PIN, height, parent, target))

    def read(self):
        return report.analyze(self.root, PIN, FIRST, SECOND)

    def test_follow_one_roster_to_bob(self):
        result = self.read()
        self.assertEqual(result["rounds"], [6, 1])
        self.assertEqual(result["second"]["balances"], dict(Alice=0, Bob=7, Carol=0))

    def test_independent_pins(self):
        for pins in ((PIN, SECOND, FIRST), (PIN, FIRST, FIRST), (tag("other"), FIRST, SECOND)):
            with self.subTest(pins=pins), self.assertRaises(ValueError):
                report.analyze(self.root, *pins)

    def test_replaced_signer_between_heights(self):
        self.change("v0/preflight-2.json", signing_key_sha256=tag("new"))
        with self.assertRaisesRegex(ValueError, "identity"):
            self.read()

    def test_wrong_admission_even_if_unanimous(self):
        for i in range(4):
            self.change(f"v{i}/receipt-2.json", admission="hold observation=Undetermined")
        with self.assertRaisesRegex(ValueError, "admission"):
            self.read()

    def test_repeated_or_mislabeled_reports(self):
        path = "stale.json"
        prior = report.record(self.root / path)
        for key, value in (("scope", tag(6)), ("ballot_digest", tag("other")), ("final_round", 5),
                           ("controls", prior["controls"][:1]*2), ("rewrapped_vote_rejected", False),
                           ("voted_frame", tag("another send")), ("unchanged_guards", 3)):
            self.write(path, {**prior, key: value})
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.read()

    def test_retry_cannot_replace_missing_backup_delivery(self):
        path = "delivery-2.json"
        row = report.record(self.root / path)
        row["recipients"][3]["attempts"] = dict(backup=0, relay=1)
        self.write(path, row)
        with self.assertRaisesRegex(ValueError, "backup"):
            self.read()

    def test_reader_must_preserve_both_payments(self):
        path = "recovery-2.json"
        prior = report.record(self.root / path)
        for key, value in (("prefix_retained_before_successor", False), ("rounds", [5, 1]),
                           ("certificate_pair_sha256", [tag("a")]*2), ("parent", SECOND),
                           ("providers_offline", False), ("wallet_bit", True)):
            self.write(path, {**prior, key: value})
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.read()

    def test_incomplete_journal(self):
        self.change("journal.json", ballots=14)
        with self.assertRaisesRegex(ValueError, "journal"):
            self.read()


if __name__ == "__main__":
    unittest.main()
