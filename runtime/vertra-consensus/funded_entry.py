"""Run timed consensus and check the signers on one funded transfer."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from dispatch import check
from entry_journal import audit
from history import admit_candidates, provision, publish, replay
from test_cluster import KEYS, PeerHarness, PEERS
from validator import Validator


def funded_receipt(pin, timing, restored, reports=None):
    """Use the same first-height receipt when the original committee continues."""
    check(timing["committee"] == pin and timing["height"] == restored["height"]
          and timing["slot"] == restored["slot"], "receipt differs from the admitted transfer")
    result = dict(schema="vertra-funded-entry-v1", committee=pin, scope=timing["scope"],
                  round=timing["round"], validators=list(PEERS), rejoined=3, **restored)
    reports = reports or os.environ.get("VERTRA_ENTRY_REPORTS")
    if reports:
        with (Path(reports) / "funded.json").open("x") as output:
            json.dump(result, output, indent=2)
            output.write("\n")
    return result


def signer_snapshot(active, pin, final, *, stations=False):
    """Check the signed guard in place and retain only local comparison data."""
    from recovery import stamp
    snapshot = []
    for i in PEERS:
        node = active / (f"v{i}/node" if stations else f"{i}/node")
        guard = active / (f"guard-{i}" if stations else f"{i}/guard")
        files = [node / "roster", node / "candidate-1.target", node / "candidate-2.target"]
        row = json.loads(subprocess.check_output(
            [KEYS, "series-status", node, guard, pin, *files], timeout=10))
        check(row["id"] == i and row["height"] == 1, "different guarded signer")
        if i == 3:
            check(row["round"] == final - 1 and row["step"] == "closed"
                  and row["locked_round"] is None, "returning signer reserved another vote")
        else:
            check(row["round"] == row["locked_round"] == final and row["step"] == "precommit"
                  and row["candidate"] == row["locked_candidate"] == 2, "wrong final guarded lock")
        snapshot.append(tuple(stamp(p) for p in [*files, node / "series.state", guard / "series.guard"]))
    return snapshot


def shared_pair(reports, feasible, expired):
    """Keep each run's own commitment. Compare only the common payment outcome."""
    from shared import combine
    first, a = feasible
    second, b = expired
    report = combine(first, second)
    for timing, receipt in (feasible, expired):
        check(all(timing[k] == receipt[k] for k in ("committee", "scope", "height", "round", "slot")),
              "funded receipt differs from the timed run")
        check(timing["finish_status"] == timing["total_finish_status"] == "within_deadline",
              f"round {timing['round']} deadline checks: "
              f"{timing['finish_status']}, {timing['total_finish_status']}")
    check(second["expiry_forced"] and second["timeout_before_earliest_offer"],
          "missing round-five expiry")
    check(all(a[k] != b[k] for k in ("committee", "history", "checkpoint")),
          "expected independently enrolled histories")
    check(all(a[k] == b[k] for k in ("height", "slot", "live", "spent", "balances", "state")),
          "replayed payments disagree")
    with (reports / "shared.json").open("x") as output:
        json.dump(report, output, indent=2)
        output.write("\n")
    return report


class FundedEntry(PeerHarness):
    def decide(self, active, workers, pin, public, candidates, bundle, *, shared_reports=None, expired=False):
        """Stay in the original guard directories so this committee can continue."""
        self.bind_peers(active, pin)
        for home in self.home:
            shutil.copytree(active / "registry", home / "registry")
        final = 4 if self.scenario == "entry" else 5
        if self.scenario == "shared":
            from shared import observe_one
            final = 6 if expired else 5
            reports = self.shared_after_partition(shared_reports, expired=expired)
            timing = observe_one(reports, pin, expired)
        elif self.scenario == "stair":
            reports, timing = self.stair_after_partition()
        elif self.scenario == "heal":
            reports, timing = self.heal_after_partition()
        elif self.scenario == "catchup":
            reports, timing = self.catchup_after_misses()
        else:
            self.assertEqual(self.scenario, "entry")
            reports, timing = self.missed_proposer(rejoin=True)
        self.assertEqual(timing["round"], final)
        self.assertEqual(timing["committee"], pin)
        decisions = [self.decision(i) for i in PEERS]
        self.assertTrue(all((p / "slot").read_text() == str(timing["slot"]) for p in decisions))
        committed = publish(active, workers, pin, "genesis", 1, public, candidates,
                            decisions, bundle, expected_round=final)
        print(f"All four stores committed Carol's output 2 at round {final}.", flush=True)
        return reports, timing, committed

    def run_case(self, root, *, shared_reports=None, expired=False):
        active = root / "active"
        active.mkdir()
        with ExitStack() as stack:
            workers = [stack.enter_context(Validator()) for _ in PEERS]
            pin = provision(active, self.setup_dir, workers)
            public, candidates = admit_candidates(active, self.setup_dir, workers, pin, "genesis", 1)
            print("All four validators admitted both funded spends under", pin, flush=True)
            reports, timing, committed = self.decide(
                active, workers, pin, public, candidates, root / "bundle-1",
                shared_reports=shared_reports, expired=expired)
        return self.restore_case(root, pin, reports, timing, committed)

    def restore_case(self, root, pin, reports, timing, committed):
        active = root / "active"
        final = timing["round"]
        before = signer_snapshot(active, pin, final)
        audit(active, reports, timing)
        # The guard authenticates its canonical path. Keep stopped writers
        # in place and give the fresh reader only a public registry copy.
        shutil.copytree(active / "registry", root / "registry")
        with Validator() as reader:
            restored = replay(reader, root, pin, 1, committed, expected_round=final)
        check(signer_snapshot(active, pin, final) == before, "signer files changed during replay")
        result = funded_receipt(pin, timing, restored, reports)
        print(json.dumps(result, sort_keys=True), flush=True)
        return timing, result

    def runTest(self):
        work = TemporaryDirectory(prefix="vertra-funded-entry-")
        self.addCleanup(work.cleanup)
        root = Path(work.name)
        if self.scenario != "shared":
            self.run_case(root)
            return
        reports = Path(os.environ.get("VERTRA_ENTRY_REPORTS") or root / "observations")
        self.assertTrue(reports.is_absolute())
        reports.mkdir(mode=0o700, parents=True)
        cases = []
        for name in ("feasible", "expired"):
            # Never rewind a signer. Only the development setup is reused.
            home = root / name
            home.mkdir(mode=0o700)
            cases.append(self.run_case(home, shared_reports=reports / name, expired=name == "expired"))
        print(json.dumps(shared_pair(reports, *cases), sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("setup", type=Path)
    mode = parser.add_mutually_exclusive_group()
    for scenario in ("catchup", "heal", "stair", "shared"):
        mode.add_argument(f"--{scenario}", dest="scenario", action="store_const", const=scenario)
    parser.set_defaults(scenario="entry")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    if not all((args.setup / name).is_file() for name in ("params.bin", "vk.bin")):
        parser.error("expected a development setup with params.bin and vk.bin")
    case = FundedEntry()
    case.setup_dir = args.setup
    case.scenario = args.scenario
    sys.exit(not unittest.TextTestRunner().run(case).wasSuccessful())
