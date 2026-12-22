"""Offline second-height retry fixtures with independent process clocks."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from resend_trace import ACTIVE, analyze


def tag(*fields):
    return sha256(repr(fields).encode()).hexdigest()


PIN, SCOPE, RESERVED = tag("committee"), tag("scope"), tag(3, 1, "prevote")
OLD = -1


class ResendTest(unittest.TestCase):
    def emit(self, p, kind, r=1, **fields):
        e = dict(id=3 if p == OLD else p, pid=100 + p, height=2, round=r, event=kind, **fields)
        self.rows[p].append(e)
        return e

    def enter(self, p, r):
        return self.emit(p, "enter", r, leader=r, fresh=p != 3, locked_round=None, locked_slot=None,
                         valid_round=None, valid_slot=None, valid_digest=None)

    def cast(self, p, phase, r=1):
        return self.emit(p, phase, r, slot=1, ballot_digest=tag(p, r, phase))

    def packet(self, sender, receiver, *phases):
        src, dst = (3 if p == OLD else p for p in (sender, receiver))
        packet = dict(frame=tag(src, phases), phases=list(phases), slots=[1] * len(phases))
        if "valid" in phases:
            packet.update(valid_round=1, valid_digest=tag("prevote QC"))
        sent = self.emit(sender, "send", peer=dst, local_round=1, **packet)
        accepted = self.emit(receiver, "accept", peer=src, local_round=int(receiver != 0), **packet)
        return sent, accepted

    def setUp(self):
        self.rows = {i: [] for i in (OLD, 0, 1, 2, 3)}
        for p in self.rows:
            self.emit(p, "context", int(p == 3), committee=PIN, scope=SCOPE, timeout_ns=100)
            if p != 3:
                self.enter(p, 0)
                if p != 0:
                    self.emit(p, "timeout", 0, next_round=1)
                    self.enter(p, 1)
        self.beat, self.heard = self.packet(OLD, 1)
        self.emit(1, "propose", slot=1)
        self.cast(1, "prevote")
        self.packet(1, 2, "propose", "prevote")
        self.cast(2, "prevote")
        self.packet(2, 1, "prevote")
        self.send_offer, self.offer = self.packet(1, OLD, "propose", "prevote")
        self.reopen = self.enter(3, 1)
        self.retry = self.cast(3, "prevote")
        self.send_retry, self.heard_retry = self.packet(3, 1, "prevote")
        self.packet(3, 2, "prevote")
        # Peer 1 reuses its signed snapshot. Two processes at peer 3
        # independently record acceptance of that same directed send.
        self.repeated = self.offer.copy()
        self.repeated["pid"] = self.retry["pid"]
        self.rows[3].append(self.repeated)
        self.packet(2, 3, "prevote")
        for i in ACTIVE:
            self.cast(i, "precommit")
        for i in ACTIVE:
            for j in ACTIVE:
                if i != j:
                    prefix = ["propose"] if i == 1 else []
                    self.packet(i, j, *prefix, "valid", "prevote", "precommit")
        for i in ACTIVE:
            self.emit(i, "decide", slot=1, via="votes")
        self.emit(0, "propose", 0, slot=1)
        self.cast(0, "prevote", 0)
        self.packet(1, 0, "decide")
        self.emit(0, "decide", slot=1, via="relay")

    def report(self, reserved=RESERVED):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for p, rows in self.rows.items():
                home = root / f"v{3 if p == OLD else p}"
                home.mkdir(exist_ok=True)
                for n, row in enumerate(rows):
                    # The resumed clock is deliberately earlier than the dead one.
                    row.update(monotonic_ns=(5 - p) * 10000 + n * 100, elapsed_ns=n * 100)
                name = "interrupted-2.jsonl" if p == OLD else "events-2.jsonl"
                (home / name).write_text("".join(json.dumps(row) + "\n" for row in rows))
            return analyze(root, PIN, reserved)

    def test_replays_exact_reservation_before_new_traffic(self):
        result = self.report()
        self.assertEqual(result["schema"], "vertra-resend-v1")
        self.assertEqual(result["reserved_digest"], result["resumed_digest"])
        self.assertEqual(result["resumed_digest"], RESERVED)
        self.assertEqual(result["resend_recipients"], [1, 2])
        self.assertEqual(result["interrupted_heartbeats"], 1)
        self.assertEqual(result["proposal_frame"], self.offer["frame"])
        self.assertEqual(result["ballot_events"], 6)
        self.assertTrue(result["late_prevote"])
        self.assertEqual(result["via"], ["relay", "votes", "votes", "votes"])
        self.assertEqual(result["matched_receipts"], 15)
        self.rows[OLD].remove(self.beat)
        self.rows[1].remove(self.heard)
        self.rows[0] = [e for e in self.rows[0] if e["event"] not in ("prevote", "propose")]
        result = self.report()
        self.assertEqual(result["interrupted_heartbeats"], 0)
        self.assertFalse(result["late_prevote"])

    def test_later_quorum_cannot_substitute_for_the_retried_round(self):
        self.rows[2][-1]["round"] = 2
        with self.assertRaisesRegex(ValueError, "height or round"):
            self.report()

    def test_active_links_remain_closed_until_timeout(self):
        self.rows[1].insert(2, dict(self.heard, round=0, local_round=0))
        with self.assertRaisesRegex(ValueError, "active link"):
            self.report()

    def test_no_original_vote_or_outgoing_ballot(self):
        self.cast(OLD, "prevote")
        with self.assertRaisesRegex(ValueError, "first-process"):
            self.report()
        self.rows[OLD].pop()
        self.emit(OLD, "send", peer=2, local_round=1, frame=tag("wrong"), phases=["prevote"], slots=[1])
        with self.assertRaisesRegex(ValueError, "heartbeat"):
            self.report()

    def test_original_proposal_and_restarted_inbox_are_both_needed(self):
        self.rows[OLD].remove(self.offer)
        with self.assertRaisesRegex(ValueError, "original proposal"):
            self.report()
        self.rows[OLD].append(self.offer)
        self.rows[3].remove(self.repeated)
        with self.assertRaisesRegex(ValueError, "prevote support"):
            self.report()

    def test_new_context_not_fresh_must_retry_immediately(self):
        for row, field, change in ((self.rows[3][0], "round", 0), (self.reopen, "fresh", True),
                                   (self.reopen, "locked_slot", 1), (self.retry, "slot", 2),
                                   (self.retry, "ballot_digest", tag("another ballot"))):
            prior = row[field]
            row[field] = change
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()
            row[field] = prior
        with self.assertRaisesRegex(ValueError, "reservation retry"):
            self.report(tag("other reserved share"))
        self.rows[3].remove(self.repeated)
        self.rows[3].insert(2, self.repeated)
        with self.assertRaisesRegex(ValueError, "immediate"):
            self.report()

    def test_no_unrelated_station_or_process(self):
        for e, field, value in ((self.rows[OLD][0], "scope", tag("other scope")),
                                (self.rows[2][0], "committee", tag("other committee")),
                                (self.retry, "pid", 999), (self.rows[1][1], "height", 1),
                                (self.beat, "id", 1), (self.rows[2][-1], "via", "relay")):
            old = e[field]
            e[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()
            e[field] = old
        for row in self.rows[OLD]:
            row["pid"] = self.retry["pid"]
        with self.assertRaisesRegex(ValueError, "same process"):
            self.report()

    def test_missing_directed_send_before_or_after_restart(self):
        for event in [self.send_offer, self.send_retry]:
            old = event["peer"]
            event["peer"] = 0
            with self.subTest(link=old), self.assertRaisesRegex(ValueError, "matching directed send"):
                self.report()
            event["peer"] = old

    def test_retry_cannot_have_triggered_the_original_proposal_delivery(self):
        rows = self.rows[1]
        rows.remove(self.send_offer)
        rows.insert(rows.index(self.heard_retry) + 1, self.send_offer)
        with self.assertRaisesRegex(ValueError, "impossible send"):
            self.report()

    def test_missing_or_conflicting_decision_support(self):
        final = next(e for e in self.rows[2] if e["event"] == "accept" and "precommit" in e["phases"])
        self.rows[2].remove(final)
        with self.assertRaisesRegex(ValueError, "decision votes"):
            self.report()
        self.rows[2].insert(-1, final)
        final["valid_digest"] = tag("other certificate")
        with self.assertRaisesRegex(ValueError, "identity"):
            self.report()


if __name__ == "__main__":
    unittest.main()
