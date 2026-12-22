"""Deterministic timing and evidence checks with four different local clock origins."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import MS, analyze, preflights
from preflight import SCHEMA


PIN, CHECKPOINT = "ab" * 32, "cd" * 32
WALL = 1_800_000_000_000


class Measurements(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.reports, self.receipts, self.events = [], [], [[] for _ in range(4)]
        for i in range(4):
            (self.root / f"v{i}").mkdir()
            self.reports.append(dict(schema=SCHEMA, id=i, committee=PIN,
                signing_key_sha256=f"{i:064x}", tls_sha256=f"{i+4:064x}",
                configuration_sha256="13"*32, peer=f"127.0.0.1:{4000+i}",
                intake=f"127.0.0.1:{5000+i}", host="local", failure_domain="shared",
                guard_domain="shared", guard_distinct_device=False,
                checked_at_ms=WALL, clock_uncertainty_ms=1, signer_height=0))
            self.receipts.append(dict(id=i, committee=PIN, parent="genesis", scope="55"*32, intake_ns=0,
                admission_ns=7*MS, commit_ns=3*MS, result=dict(height="1", checkpoint=CHECKPOINT,
                state="77"*32, history="88"*32, live="2", spent="0", round="0")))
            self.event(i, "context", 0, committee=PIN, scope="55"*32, timeout_ns=100*MS)
            if i < 3:
                self.event(i, "enter", 10+i)
            self.event(i, "decide", 65+i*(i == 3), via="relay" if i == 3 else "votes",
                       slot=2, cost_ns=MS)
            if i < 3:
                self.events[i][-1]["round_elapsed_ns"] = (55-i)*MS
        for phase, t in (("propose", 20), ("prevote", 35), ("precommit", 50)):
            for a in range(1 if phase == "propose" else 3):
                self.event(a, phase, t, slot=2, cost_ns=MS)
                for b in range(3):
                    if a == b:
                        continue
                    frame = sha256(f"{a}-{phase}".encode()).hexdigest()
                    meta = dict(frame=frame, phases=[phase], slots=[2], local_round=0)
                    self.event(a, "send", t+1, peer=b, delay_ms=4, **meta)
                    self.event(b, "accept", t+6, peer=a, verify_ns=MS, **meta)
        for rows in self.events:
            rows.sort(key=lambda e: e["elapsed_ns"])

    def event(self, i, name, t, **data):
        self.events[i].append(dict(event=name, id=i, pid=i+42, height=1, round=0,
            wall_ns=(WALL+t)*MS, monotonic_ns=(100000*(i+1)+t)*MS, elapsed_ns=t*MS, **data))

    def run_check(self, **opts):
        for i, rows in enumerate(self.events):
            home = self.root / f"v{i}"
            for role, reports in (("preflight", self.reports), ("receipt", self.receipts)):
                (home / f"{role}-1.json").write_text(json.dumps(reports[i]))
            (home / "events-1.jsonl").write_text("".join(json.dumps(e)+"\n" for e in rows))
        return analyze(self.root, PIN, 1, "genesis", CHECKPOINT, **opts)

    def test_restarted_sender_reuses_one_frame_without_a_latency_claim(self):
        row = next(e for e in self.events[1] if e["event"] == "send" and e["peer"] == 2)
        path = self.root / "v1/interrupted-1.jsonl"
        path.write_text(json.dumps(dict(row, pid=57)) + "\n")
        # The original copy arrived before the replacement sent the same bytes.
        for field in ("monotonic_ns", "wall_ns", "elapsed_ns"):
            row[field] += 8*MS
        self.events[1].sort(key=lambda e: e["elapsed_ns"])
        summary = self.run_check()
        self.assertEqual(summary["links"]["ambiguous_frames"], 1)
        self.assertEqual(summary["links"]["unmatched_accepts"], 1)
        self.assertEqual(summary["links"]["deliveries"], 13)
        self.assertIsNone(summary["rounds"][0]["budget_ns"])
        path.write_text(json.dumps(dict(row, id=2)) + "\n")
        with self.assertRaisesRegex(ValueError, "interrupted event origin"):
            self.run_check()

    def test_separate_precommit_wait_is_explicit_only_when_configured(self):
        context = self.events[1][0]
        context["precommit_timeout_ns"] = 600_000 * MS
        peers = self.run_check()["peers"]
        self.assertEqual(peers[1]["timeout_ns"], 100 * MS)
        self.assertEqual(peers[1]["precommit_timeout_ns"], 600_000 * MS)
        self.assertNotIn("precommit_timeout_ns", peers[0])
        context["precommit_timeout_ns"] = 0
        with self.assertRaisesRegex(ValueError, "precommit timeout"):
            self.run_check()

    def test_one_complete_round_includes_both_endpoint_errors(self):
        summary = self.run_check()
        self.assertEqual(summary["links"]["deliveries"], 14)
        self.assertEqual(summary["links"]["max_attempt_to_accept_ns"], [3*MS, 7*MS])
        self.assertIsNone(summary["peers"][3]["round_ns"])
        group, = summary["rounds"]
        self.assertEqual(group["ids"], [0, 1, 2])
        self.assertEqual(group["entry_skew_ns"], [0, 4*MS])
        self.assertEqual(group["entered_ids"], [0, 1, 2])
        self.assertEqual(summary["links"]["by_phase"]["precommit"]["deliveries"], 6)
        self.assertEqual(group["max_stage_ns"], 15*MS)
        self.assertEqual(group["max_emission_to_accept_ns"], [4*MS, 8*MS])
        self.assertEqual(group["budget_ns"], 88*MS)
        self.assertEqual(summary["peers"][0]["action_cost_ns"]["decide"], MS)

    def test_local_entries_include_peers_that_then_learn_by_relay(self):
        for i in (1, 2):
            self.events[i][-1]["via"] = "relay"
        group, = self.run_check()["rounds"]
        self.assertEqual(group["ids"], [0])
        self.assertEqual(group["entry_skew_ns"], [0, 0])
        self.assertEqual(group["all_entry_skew_ns"], [0, 4*MS])
        self.assertIsNone(group["budget_ns"])

    def test_relay_only_round_has_no_direct_entry_skew(self):
        for rows in self.events:
            rows[-1]["via"] = "relay"
        group, = self.run_check()["rounds"]
        self.assertEqual(group["ids"], [])
        self.assertIsNone(group["entry_skew_ns"])
        self.assertEqual(group["entered_ids"], [0, 1, 2])
        self.assertEqual(group["all_entry_skew_ns"], [0, 4*MS])
        self.assertIsNone(group["budget_ns"])

    def test_preflight_can_run_before_any_voting(self):
        for i, report in enumerate(self.reports):
            (self.root / f"v{i}/preflight-1.json").write_text(json.dumps(report))
        _, placement = preflights(self.root, PIN, 1)
        self.assertEqual(placement["declared_hosts"], 1)
        self.assertFalse(placement["separate_devices"])
        with self.assertRaises(ValueError):
            preflights(self.root, CHECKPOINT, 1)
        self.reports[0]["checked_at_ms"] += 10
        with self.assertRaisesRegex(ValueError, "postdates"):
            self.run_check()

    def test_missing_or_late_link_does_not_create_a_deadline(self):
        rows = self.events[1]
        incoming = next(e for e in rows if e["event"] == "accept")
        rows.remove(incoming)
        summary = self.run_check()
        self.assertIsNone(summary["rounds"][0]["budget_ns"])
        self.assertEqual(summary["links"]["unmatched_attempts"], 1)
        for k in ("elapsed_ns", "wall_ns", "monotonic_ns"):
            incoming[k] += 12*MS
        rows.append(incoming)
        rows.sort(key=lambda e: e["elapsed_ns"])
        group, = self.run_check()["rounds"]
        self.assertEqual(group["early_transitions"], 1)
        self.assertIsNone(group["budget_ns"])

    def test_receipt_scope_and_enrollment_must_agree(self):
        for source, key, value in [
            (self.reports[1], "configuration_sha256", CHECKPOINT),
            (self.reports[1], "signing_key_sha256", self.reports[2]["signing_key_sha256"]),
            (self.reports[1], "id", 2), (self.reports[1], "clock_uncertainty_ms", -1),
            (self.receipts[1], "parent", CHECKPOINT),
            (self.receipts[1], "scope", PIN),
            (self.receipts[1]["result"], "checkpoint", PIN),
            (self.receipts[1]["result"], "live", "1"), (self.receipts[1]["result"], "spent", "1"),
            (self.events[0][0], "scope", PIN), (self.events[0][0], "committee", CHECKPOINT),
        ]:
            old = source[key]
            source[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.run_check()
            source[key] = old

    def test_impossible_clocks_and_inconsistent_frames_fail(self):
        first = next(e for e in self.events[1] if e["event"] == "accept")
        first["slots"] = [1]
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.run_check()
        first["slots"] = [2]
        self.reports[1]["checked_at_ms"] -= 10
        for event in self.events[1]:
            event["wall_ns"] -= 10*MS
        with self.assertRaisesRegex(ValueError, "clock"):
            self.run_check()

    def test_truncation_and_process_mixing_fail_closed(self):
        self.event(2, "truncated", 70)
        with self.assertRaisesRegex(ValueError, "limit"):
            self.run_check()
        self.events[2].pop()
        self.events[2][-1]["pid"] += 1
        with self.assertRaisesRegex(ValueError, "process"):
            self.run_check()

    def test_repeated_frame_after_restart_is_ambiguous(self):
        rows = self.events[0]
        send = next(e for e in rows if e["event"] == "send")
        rows[:0] = [dict(rows[0], pid=99), dict(send, pid=99)]
        summary = self.run_check()
        self.assertEqual(summary["links"]["ambiguous_frames"], 1)
        self.assertEqual(summary["links"]["deliveries"], 13)
        self.assertIsNone(summary["rounds"][0]["budget_ns"])

    def test_wall_jump_or_false_round_duration_is_rejected(self):
        self.events[0][-1]["wall_ns"] += 3*MS
        with self.assertRaisesRegex(ValueError, "wall clock"):
            self.run_check()
        self.events[0][-1]["wall_ns"] -= 3*MS
        self.events[0][-1]["round_elapsed_ns"] += 1
        with self.assertRaisesRegex(ValueError, "round time"):
            self.run_check()

    def test_separation_requires_devices_and_all_declared_domains(self):
        with self.assertRaisesRegex(ValueError, "separate"):
            self.run_check(require_separation=True)
        for i, r in enumerate(self.reports):
            r.update(host=f"h{i}", failure_domain=f"d{i}", guard_domain=f"g{i}", guard_distinct_device=True)
        with self.assertRaisesRegex(ValueError, "separate"):
            self.run_check(require_separation=True)
        for i, r in enumerate(self.reports):
            r.update(peer=f"192.0.2.{20+i}:4000", intake=f"192.0.2.{20+i}:5000")
        self.assertTrue(self.run_check(require_separation=True)["separate_devices"])
        self.reports[1]["guard_domain"] = "d2"
        with self.assertRaisesRegex(ValueError, "separate"):
            self.run_check(require_separation=True)


if __name__ == "__main__":
    unittest.main()
