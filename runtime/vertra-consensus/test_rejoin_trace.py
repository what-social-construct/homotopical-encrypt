"""Synthetic local clocks and frame hashes for the station rejoin observer."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from rejoin_trace import ACTIVE, analyze


def tag(*parts):
    return sha256(repr(parts).encode()).hexdigest()


PIN, SCOPE = tag("pin"), tag("scope")


class RejoinTest(unittest.TestCase):
    def emit(self, i, kind, turn, **fields):
        event = dict(event=kind, id=i, height=2, round=turn, pid=90 + i, **fields)
        self.rows[i].append(event)
        return event

    def enter(self, i, turn):
        self.local[i] = turn
        self.emit(i, "enter", turn, leader=turn, fresh=True, locked_round=None, locked_slot=None,
                  valid_round=None, valid_slot=None, valid_digest=None)

    def deliver(self, src, dst, turn, *phases, ahead=False):
        label = tag(src, turn, phases)
        content = dict(frame=label, phases=list(phases), slots=[1] * len(phases))
        if "valid" in phases:
            content.update(valid_round=1, valid_digest=tag("qc"))
        self.emit(src, "send", turn, peer=dst, local_round=self.local[src], **content)
        if ahead:
            self.emit(dst, "ahead", 0, peer=src, reported_round=turn, frame=label)
        return self.emit(dst, "accept", turn, peer=src, local_round=self.local[dst], **content)

    def vote(self, i, name, turn=1):
        return self.emit(i, name, turn, slot=1, ballot_digest=tag(i, name, turn))

    def setUp(self):
        self.rows = [[], [], [], []]
        self.local = {}
        self.stale = dict(schema="vertra-stale-v1", source_scope=tag("old"), scope=SCOPE, committee=PIN,
                          source_height=1, height=2, ballot_digest=tag("old ballot"), voted_frame=tag("voted"),
                          reports=[dict(sender=i, round=5, frame=tag("stale", i)) for i in (2, 1)],
                          controls=[dict(sender=i, round=0, frame=tag(i, 0, ())) for i in (2, 1)])
        for i in range(4):
            self.emit(i, "context", 0, committee=PIN, scope=SCOPE, timeout_ns=100)
            self.enter(i, 0)
        self.deliver(2, 3, 0)
        self.emit(2, "timeout", 0, next_round=1)
        self.enter(2, 1)
        self.first = self.deliver(2, 3, 1, ahead=True)
        self.marker = self.deliver(1, 3, 0)
        self.deliver(2, 1, 1, ahead=True)
        self.emit(1, "timeout", 0, next_round=1)
        self.enter(1, 1)
        self.second = self.deliver(1, 3, 1, ahead=True)
        self.jump = self.emit(3, "catchup", 0, next_round=1,
                              reports=[[2, 1, self.first["frame"]], [1, 1, self.second["frame"]]])
        self.enter(3, 1)
        self.emit(1, "propose", 1, slot=1)
        self.vote(1, "prevote")
        for i in (2, 3):
            self.deliver(1, i, 1, "propose", "prevote")
            self.vote(i, "prevote")
        for i in (2, 3):
            for j in ACTIVE:
                if i != j:
                    self.deliver(i, j, 1, "prevote")
        for i in ACTIVE:
            self.vote(i, "precommit")
        for i in ACTIVE:
            for j in ACTIVE:
                if i != j:
                    prefix = ["propose"] if i == 1 else []
                    self.deliver(i, j, 1, *prefix, "valid", "prevote", "precommit")
        for i in ACTIVE:
            self.emit(i, "decide", 1, via="votes", slot=1)
        self.emit(0, "propose", 0, slot=1)
        self.vote(0, "prevote", 0)
        self.relay = self.deliver(1, 0, 1, "decide")
        self.emit(0, "decide", 1, via="relay", slot=1)

    def report(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for i, rows in enumerate(self.rows):
                home = root / f"v{i}"
                home.mkdir()
                for n, row in enumerate(rows):
                    # The actor clocks deliberately disagree on absolute order.
                    row.update(monotonic_ns=(4 - i) * 100000 + n * 100, elapsed_ns=n * 100,
                               wall_ns=(i + 1) * 10000000 + n * 100)
                (home / "events-2.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
            return analyze(root, PIN, self.stale)

    def test_new_pair_after_marker_and_one_late_relay(self):
        result = self.report()
        self.assertEqual(result["schema"], "vertra-rejoin-v1")
        self.assertEqual(result["advances"], {"1": "timeout", "2": "timeout", "3": "catchup"})
        self.assertEqual([e["sender"] for e in result["reports"]], [2, 1])
        self.assertEqual(result["marker"], self.stale["controls"][1])
        self.assertEqual(result["via"], ["relay", "votes", "votes", "votes"])
        self.assertEqual(result["ballot_events"], 6)
        self.assertTrue(result["late_prevote"])
        self.rows[0] = [e for e in self.rows[0] if e["event"] not in ("propose", "prevote")]
        self.assertFalse(self.report()["late_prevote"])

    def test_no_replayed_frame_at_any_progress_or_receipt(self):
        ahead = next(e for e in self.rows[3] if e["event"] == "ahead")
        for frame in [e["frame"] for e in self.stale["reports"]] + [self.stale["voted_frame"]]:
            for event in (ahead, self.first, self.marker, self.second, self.relay):
                original = event["frame"]
                event["frame"] = frame
                with self.subTest(kind=event["event"]), self.assertRaises(ValueError):
                    self.report()
                event["frame"] = original
            self.jump["reports"][1][2] = frame
            with self.assertRaisesRegex(ValueError, "jump witness"):
                self.report()
            self.jump["reports"][1][2] = self.second["frame"]

    def test_a_repeat_does_not_complete_the_jump(self):
        self.jump["reports"][1] = self.jump["reports"][0]
        with self.assertRaisesRegex(ValueError, "two current reports"):
            self.report()

    def test_rejections_and_retries_are_distinct_from_progress(self):
        baseline = self.report()
        rows = self.rows[3]
        index = rows.index(self.marker)
        rows[index:index] = [
            dict(self.first, event="discard", round=5, frame=self.stale["reports"][0]["frame"]),
            dict(self.first, event="discard", round=5, frame=self.stale["voted_frame"]),
            dict(self.first, event="repeat", round=0)]
        self.assertEqual(self.report(), baseline)
        self.rows[1].insert(2, dict(self.first, id=1, event="repeat"))
        with self.assertRaisesRegex(ValueError, "unexpected diagnostic source"):
            self.report()

    def test_marker_cannot_be_early_missing_or_another_frame(self):
        rows = self.rows[3]
        where = rows.index(self.marker)
        rows.remove(self.marker)
        with self.assertRaisesRegex(ValueError, "marker"):
            self.report()
        rows.insert(2, self.marker)
        with self.assertRaisesRegex(ValueError, "marker"):
            self.report()
        rows.remove(self.marker)
        rows.insert(where, self.marker)
        self.stale["controls"][1]["frame"] = tag("different marker")
        with self.assertRaisesRegex(ValueError, "heartbeat"):
            self.report()

    def test_requires_a_real_directed_send_for_each_heartbeat(self):
        for e in (self.first, self.marker, self.second):
            rows = self.rows[e["peer"]]
            sent = next(item for item in rows if item["event"] == "send" and item["peer"] == 3
                        and item["frame"] == e["frame"])
            sent["peer"] = 0
            with self.subTest(turn=e["round"]), self.assertRaisesRegex(ValueError, "directed send"):
                self.report()
            sent["peer"] = 3

    def test_wrong_process_scope_vote_or_decision(self):
        vote = next(e for e in self.rows[2] if e["event"] == "prevote")
        for row, field, value in ((self.rows[3][0], "scope", tag("prior")), (self.first, "pid", 4),
                                  (self.jump, "next_round", 5), (self.marker, "local_round", 1),
                                  (vote, "slot", 2), (vote, "ballot_digest", self.stale["ballot_digest"]),
                                  (self.rows[1][-2], "via", "relay"), (self.rows[0][-1], "via", "votes")):
            original = row[field]
            row[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report()
            row[field] = original

    def test_no_peer_restart_or_missing_vote(self):
        self.rows[3].insert(1, self.rows[3][0].copy())
        with self.assertRaisesRegex(ValueError, "one ordered peer process"):
            self.report()
        self.rows[3].pop(1)
        self.rows[2] = [row for row in self.rows[2] if row["event"] != "precommit"]
        with self.assertRaisesRegex(ValueError, "active peer path"):
            self.report()


if __name__ == "__main__":
    unittest.main()
