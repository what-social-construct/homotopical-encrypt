"""Offline checks for the funded restart receipt and receive order."""

from copy import deepcopy
import unittest

from follow_report import delivery
from rejoin_report import (expected_state, verify_reservations, verify_restart, verify_socket)
import test_rejoin_trace as fixture
from test_shared import PIN, tag
from dispatch import MAX_ATTEMPTS


class RejoinEvidence(unittest.TestCase):
    def setUp(self):
        self.first, self.second = tag("parent"), tag("child")
        self.chain = dict(committee=PIN, first=dict(checkpoint=self.first, history=tag("prior")),
                          second=dict(checkpoint=self.second, history=tag("tip")),
                          scope=tag("scope"), certificate_pair_sha256=[tag("one"), tag("two")])
        self.receipt = dict(admission="ready height=2 first=a second=b")
        self.delivery = dict(committee=PIN, height=2, parent=self.first, checkpoint=self.second,
                             observation_sha256=tag("ticks"), attempt_limit=MAX_ATTEMPTS,
                             recipients=[dict(id=i, submission_sha256=tag(i),
                                              attempts=dict(backup=1+int(i in (1, 3)), relay=int(i == 1)))
                                         for i in range(4)])
        self.restart = dict(schema="vertra-station-restart-v1", committee=PIN, height=2, receiver=3,
                            parent=self.first, prior_history=tag("prior"), **self.receipt,
                            first_pid=42, restart_pid=45, exit_signal=9, submission_sha256=tag(3),
                            attempts=[1, 2], unchanged_inbox=True, unchanged_guard=True, unchanged_parent=True,
                            unchanged_targets=True, idle_before_launch=True)
        self.comparison = dict(schema="vertra-reservations-v1", committee=PIN, checkpoint=self.second,
                               certificate_pair_sha256=self.chain["certificate_pair_sha256"],
                               active=[dict(status=expected_state(i), scope=tag("scope"), history=tag("tip"),
                                            ballots=[tag(i, phase) for phase in ("prevote", "precommit")])
                                       for i in (1, 2, 3)])
        self.events = {i: [dict(event=phase, round=1, slot=1, ballot_digest=tag(i, phase))
                           for phase in ("prevote", "precommit")] for i in (1, 2, 3)}

    def test_retry_is_additional_only_on_the_restart_path(self):
        delivery(self.delivery, self.delivery, retry_station=3)
        with self.assertRaisesRegex(ValueError, "retries"):
            delivery(self.delivery, self.delivery)
        verify_restart(self.restart, self.chain, self.receipt, self.delivery)
        self.delivery["recipients"][3]["attempts"]["backup"] = 1
        with self.assertRaisesRegex(ValueError, "retries"):
            verify_restart(self.restart, self.chain, self.receipt, self.delivery)

    def test_same_process_changed_submission_or_mutated_state(self):
        changes = dict(first_pid=45, restart_pid=0, exit_signal=15, submission_sha256=tag(2),
                       attempts=[True, 2], prior_history=tag("another"), admission="hold", receiver=1)
        changes.update({k: False for k in self.restart if k.startswith(("unchanged", "idle"))})
        for key, value in changes.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify_restart({**self.restart, key: value}, self.chain, self.receipt, self.delivery)

    def test_distinct_ballots_and_matching_locks_at_one_tip(self):
        verify_reservations(self.comparison, self.chain, self.events)
        for column, value in (("scope", tag("wrong")), ("history", tag("prior")),
                              ("ballots", [tag(1, "prevote"), tag(3, "precommit")]),
                              ("status", dict(expected_state(3), locked_round=0)),
                              ("status", dict(expected_state(3), candidate=True))):
            changed = deepcopy(self.comparison)
            changed["active"][2][column] = value
            with self.subTest(column=column), self.assertRaises(ValueError):
                verify_reservations(changed, self.chain, self.events)
        self.events[1].append(self.events[1][0])
        with self.assertRaisesRegex(ValueError, "sequence"):
            verify_reservations(self.comparison, self.chain, self.events)


class ReceptionOrder(unittest.TestCase):
    def setUp(self):
        trial = fixture.RejoinTest()
        trial.setUp()
        self.trace = trial.report()
        self.rows = trial.rows[3]
        self.rows[0]["timeout_ns"] = 2000
        self.drops = [dict(event="discard", frame=digest, round=0, reason="scope")
                      for digest in self.trace["excluded_frames"]]
        self.repeat = dict(event="repeat", peer=2, round=0, reported_round=1,
                           frame=self.trace["reports"][0]["frame"])
        self.marker = self.rows.index(trial.marker)
        self.rows[self.marker:self.marker] = [*self.drops, self.repeat]

    def test_order_only_uses_receiver_clock(self):
        result = verify_socket(self.rows, self.trace)
        self.assertEqual((result["discarded"], result["repeated"]), (3, 1))

    def test_gaps_and_reordering_cannot_establish_a_retry(self):
        for index in range(self.marker, self.marker+4):
            with self.subTest(index=index), self.assertRaises(ValueError):
                verify_socket(self.rows[:index] + self.rows[index+1:], self.trace)
        self.rows[self.marker:self.marker+4] = [self.repeat, *self.drops]
        with self.assertRaisesRegex(ValueError, "retry"):
            verify_socket(self.rows, self.trace)

    def test_changed_frame_or_claimed_sender(self):
        for field, value in (("frame", tag("new")), ("peer", 1), ("reported_round", 5)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "repeated"):
                verify_socket([dict(e, **{field: value}) if e is self.repeat else e for e in self.rows],
                              self.trace)
        self.drops[-1]["frame"] = self.drops[0]["frame"]
        with self.assertRaisesRegex(ValueError, "old frames"):
            verify_socket(self.rows, self.trace)

    def test_alarm_must_still_be_live(self):
        self.rows[0]["timeout_ns"] = verify_socket(self.rows, self.trace)["jump_elapsed_ns"]
        with self.assertRaisesRegex(ValueError, "alarm"):
            verify_socket(self.rows, self.trace)


if __name__ == "__main__":
    unittest.main()
