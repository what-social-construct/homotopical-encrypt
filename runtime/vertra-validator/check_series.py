"""Exercise local series admission and publication with no peers or listeners."""

from contextlib import ExitStack
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from time import time

from series import LocalValidator, Rejected, Validator, station_lock, summary

# Only this test driver needs the existing owner, source and certificate fixtures.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "vertra-consensus"))
from dispatch import Context, check
import history
from live import IDS, ZK, parallel, payment, run
import observation


def expect_rejection(reason, command, *args):
    try:
        command(*args)
    except Rejected as error:
        check(str(error) == reason, f"unexpected rejection: {error}")
        return
    raise AssertionError("accepted an inconsistent ledger context")


def exercise(root, setup):
    with ExitStack() as stack:
        workers = [stack.enter_context(Validator()) for _ in IDS]
        committee = history.provision(root, setup, workers)
        inputs = payment(root, setup, workers[0], committee, "genesis", 1)
        observation.sign(root / "source", Context(committee, 1, "genesis"), inputs)
        missing = root / "missing"
        missing.mkdir()
        validators = []
        for i in IDS:
            home = root / str(i)
            shutil.copytree(root / "registry", home / "registry")
            (root / f"store-{i}").rename(home / "store")
            local = LocalValidator(workers[i], home, home / "guard", committee, i, 1, "genesis")
            stack.enter_context(station_lock(local.home))
            validators.append(local)
        print("Four local registries and stores. Committee", committee)
        issued = int(time())

        def admit(i):
            local = validators[i]
            parent = local.status()
            hold = local.admit(missing, issued, issued + 1800)
            check(hold.text == "hold missing=cell " + parent and not hold.ready, "expected a hold")
            check(not (local.home / "node/series.state").exists()
                  and not (local.guard / "series.guard").exists(), "hold initialized a signer")
            ready = local.admit(inputs, issued, issued + 1800)
            check(ready.ready and local.resume() is None, "unexpected admission or decision")
            return ready

        admissions = parallel(admit)
        check(len(set(admissions)) == 1, "different candidate roots")
        print("Missing input held. Both signed candidates admitted at all four validators.")
        # Supply an ordinary detached pair from the fixed round-zero fixture.
        # Each validator still checks it independently before publication.
        decision = history.certify(root, committee, 1, 2)

        # A valid pair with a mistaken requested height cannot advance the tip.
        local = validators[0]
        pointer = local.home / "store/public-history"
        prior = pointer.read_bytes()
        expect_rejection("Decision does not follow the pinned checkpoint height.",
                         workers[0].command, "commit-at", local.home / "registry", committee,
                         local.home / "store", "genesis", 2, inputs, decision)
        check(pointer.read_bytes() == prior, "wrong-height decision published a successor")

        def commit(i):
            local = validators[i]
            local.decision.mkdir()
            for name in ("slot", "prevote.qc", "precommit.qc"):
                shutil.copyfile(decision / name, local.decision / name)
            check(local.resume() is None, "decision alone published the successor")
            result = local.commit(inputs)
            check(local.resume() == result, "published outcome did not reopen")
            return result

        results = parallel(commit)
        check(len(set(results)) == 1, "different committed results")
        row = summary(results[0], 1)
        history.validate(row, 1)
        check(row["state"] == admissions[0].candidates[1], "decision differs from admitted slot two")
        invalid = root / "wrong-export"
        for height, reason in [(2, "Active history does not match the requested height."),
                               (1, "Committed parent differs from the supplied pin.")]:
            expect_rejection(reason, workers[0].command, "export-at", local.home / "registry",
                             committee, local.home / "store", row["checkpoint"], height,
                             row["checkpoint"], invalid)
            check(not invalid.exists(), "mismatched export created a destination")
        print("Rejected wrong-height publication and mismatched exports before writing.")
        bundle = root / "bundle"
        check(validators[0].export(row["checkpoint"], bundle) == results[0], "wrong export")
        history.bundle_sizes(bundle, 1, row["checkpoint"])
        print("All four verified, committed and reopened the same slot-two payment.", results[0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-series-") as directory:
        folder = Path(directory)
        if len(sys.argv) == 1:
            params = folder / "setup"
            run(ZK, "setup", params)
        else:
            params = Path(sys.argv[1])
        exercise(folder, params)
