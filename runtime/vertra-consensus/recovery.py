"""Interrupt two strict joins on the same local reader, then recover unknown replies.

Run through the funded fixture from lean/ under lake env. The caller supplies the
public registry, an independently checked height-one store, three trusted ledger
summaries and the two downloaded suffixes. Only the test child can interrupt a
publication. This exercises process exit with cooperating writers, not power loss.
"""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Barrier
from time import monotonic_ns

from dispatch import check, digest
from validator import Rejected, Validator


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
EXITS = {"before": 81, "after": 82}


def prefix_token(committee, checkpoint, pairs):
    """Independent encoding check against the recipient's verified evidence."""
    check(bool(pairs) and all(pairs), "expected nonempty detached evidence")
    return sha256(b"VERTRA_CHECKED_PREFIX_V1" + digest(committee) + digest(checkpoint) +
                  b"".join(sha256(pair).digest() for pair in pairs)).hexdigest()


def interrupt(point, *args):
    """A checker exception, timeout or ordinary clean exit is a test failure."""
    check(point in EXITS, "unknown publication boundary")
    child = subprocess.run(["lean", "--run", HERE / "CrashSuffix.lean", point, *args],
                           cwd=LEAN, capture_output=True, text=True, timeout=600)
    marker = "activated\n" if args == ("probe",) and point == "after" else ""
    if child.returncode != EXITS[point] or child.stdout != marker:
        raise RuntimeError(f"unexpected {point} exit {child.returncode}: "
                           f"{child.stdout[-500:]} {child.stderr[-500:]}")
    return child.returncode


def stamp(path):
    """Also detect replacing an object with an identical copy."""
    info = path.stat()
    return info.st_dev, info.st_ino, info.st_mtime_ns, sha256(path.read_bytes()).digest()


def retained(store, rows):
    return tuple(stamp(path) for row in rows for path in (
        store / "objects" / row["checkpoint"], store / "objects" / row["history"],
        store / (row["history"] + ".rounds")))


def check_anchor(store, pin, rows, token):
    pairs = [(store / (row["history"] + ".rounds")).read_bytes() for row in rows]
    check(token == prefix_token(pin, rows[-1]["checkpoint"], pairs), "unexpected local prefix token")


def checked_reply(reply, target):
    """Keep the Lean recovery decision separate from the ordinary ledger fields."""
    fields = {}
    for field in reply.split():
        key, sep, value = field.partition("=")
        check(sep and key and key not in fields, "malformed recovery response")
        fields[key] = value
    action = fields.pop("recovery", None)
    check(action in ("published", "already-active"), "missing recovery decision")
    check(fields == target, "recovered state disagrees with the certified target")
    return action


def refuse(worker, reason, *args):
    try:
        worker.command("recover-suffix", *args)
    except Rejected as error:
        check(reason in str(error), f"unexpected recovery refusal: {error}")
    else:
        raise AssertionError(f"recovery accepted a request requiring refusal: {reason}")


def duplicate_retries(registry, pin, source, prior, token, bundle, target):
    """Release two independent checkers against the same copy of a checked reader."""
    with TemporaryDirectory(prefix="vertra-retries-") as directory:
        store = Path(directory) / "replica"
        shutil.copytree(source, store)
        pointer = store / "public-history"
        check(pointer.read_bytes() == digest(prior["history"]), "wrong concurrent retry predecessor")
        before = retained(store, [prior])
        args = (registry, pin, store, prior["checkpoint"], token, bundle, target["checkpoint"])
        start = Barrier(2)

        def attempt(worker):
            start.wait(timeout=30)
            return checked_reply(worker.command("recover-suffix", *args), target)

        with Validator() as first, Validator() as second:
            for worker in (first, second):
                check(worker.command("pin", registry) == pin, "unexpected concurrent retry committee")
            with ThreadPoolExecutor(max_workers=2) as pool:
                actions = sorted(pool.map(attempt, (first, second)))
        check(actions == ["already-active", "published"], "duplicate requests must publish only once")
        check(pointer.read_bytes() == digest(target["history"]), "wrong concurrent retry result")
        check(retained(store, [prior]) == before, "concurrent retry rewrote the predecessor")
        check((store / (target["history"] + ".rounds")).read_bytes() ==
              (bundle / (target["height"] + ".rounds")).read_bytes(), "wrong target quorum pair")
        return dict(height=int(target["height"]), checkpoint=target["checkpoint"], replies=actions)


def exercise(registry, pin, store, summaries, suffixes, token=None):
    """Check pre-activation interruption 1→2 and lost acknowledgement 2→3."""
    registry, store = Path(registry).resolve(), Path(store).resolve()
    check(len(summaries) == 3 and len(suffixes) == 2, "expected three heights and two suffixes")
    digest(pin)
    for height, row in enumerate(summaries, 1):
        check(row["height"] == str(height), "expected consecutive heights starting at one")
        for key in ("history", "checkpoint", "state"):
            digest(row[key])
    pointer = store / "public-history"
    check(pointer.read_bytes() == digest(summaries[0]["history"]), "expected an active first height")
    if token is None:
        with Validator() as worker:
            token = worker.command("anchor", registry, pin, store, summaries[0]["checkpoint"])
    check_anchor(store, pin, summaries[:1], token)
    duplicate = duplicate_retries(registry, pin, store, summaries[0], token, suffixes[0], summaries[1])
    print("Concurrent requests published once and confirmed once on a separate reader", flush=True)
    original = token
    steps, rejected = [], []
    with TemporaryDirectory(prefix="vertra-interrupt-") as directory:
        scratch = Path(directory)
        for i, point in enumerate(("before", "after"), 1):
            prior, target = summaries[i - 1], summaries[i]
            received = scratch / f"download-{i + 1}"
            shutil.copytree(suffixes[i - 1], received)
            args = (registry, pin, store, prior["checkpoint"], token, received, target["checkpoint"])
            # The reader sees precisely the caller's trusted checkpoint and
            # ordered index. Lean authenticates the contents and both quorums.
            new_pair = (received / f"{i + 1}.rounds").read_bytes()
            before = stamp(pointer)
            old = retained(store, summaries[:i])
            code = interrupt(point, *args)
            active = prior if point == "before" else target
            check(pointer.read_bytes() == digest(active["history"]), "unexpected interrupted tip")
            interrupted = stamp(pointer)
            check((interrupted == before) == (point == "before"), "wrong publication boundary")
            check(retained(store, summaries[:i]) == old, "interruption changed old evidence")
            # Both cuts are after staging every object, including target certificates.
            for name, field in (("checkpoint.bin", "checkpoint"), ("history.index", "history")):
                incoming = (received / name).read_bytes()
                check(sha256(incoming).hexdigest() == target[field] and
                      (store / "objects" / target[field]).read_bytes() == incoming,
                      "staged checkpoint or history index differs")
            pair = store / (target["history"] + ".rounds")
            check(pair.read_bytes() == new_pair, "staged target quorum pair differs")
            staged = retained(store, summaries[:i+1])
            if point == "after":
                received.rename(scratch / "offline")
                check(not os.path.lexists(received), "download still available")

            # Always start a different process to resolve the unknown outcome.
            with Validator() as worker:
                check(worker.command("pin", registry) == pin, "unexpected committee after restart")
                if point == "after":
                    refuse(worker, "prefix token", registry, pin, store, prior["checkpoint"],
                           original, received, target["checkpoint"])
                    rejected.append("stale anchor at target")
                start = monotonic_ns()
                reply = worker.command("recover-suffix", *args)
                elapsed = monotonic_ns() - start
                action = checked_reply(reply, target)
                check(action == ("published" if point == "before" else "already-active"),
                      "unexpected recovery branch")
                check(pointer.read_bytes() == digest(target["history"]), "wrong recovered tip")
                check(retained(store, summaries[:i]) == old and pair.read_bytes() == new_pair,
                      "recovery changed retained evidence")
                if point == "before":
                    check(stamp(pointer) != interrupted, "recovery did not publish")
                    # The new independently issued token is retained by this
                    # operator, never by either downloaded package.
                    token = worker.command("anchor", registry, pin, store, target["checkpoint"])
                    check_anchor(store, pin, summaries[:2], token)
                    check(token != original, "anchor did not rotate")
                    approved = stamp(pointer), retained(store, summaries[:2])
                    refuse(worker, "prefix token", registry, pin, store, target["checkpoint"],
                           original, Path(suffixes[1]).resolve(), summaries[2]["checkpoint"])
                    check(approved == (stamp(pointer), retained(store, summaries[:2])),
                          "stale anchor changed the active prefix")
                    rejected.append("stale anchor at predecessor")
                else:
                    # A delayed request for the first join under height three
                    # must not rewind the ledger or certify the wrong request.
                    refuse(worker, "Active history is neither", registry, pin, store,
                           summaries[0]["checkpoint"], original, scratch / "download-2",
                           summaries[1]["checkpoint"])
                    rejected.append("unrelated active tip")
                    check(stamp(pointer) == interrupted and retained(store, summaries) == staged,
                          "lost acknowledgement rewrote the pointer or retained evidence")
            steps.append(dict(interruption=point, exit_code=code, active_after_exit=int(active["height"]),
                              height=i+1, checkpoint=target["checkpoint"], recovery=action,
                              recovery_ns=elapsed, download_offline=point == "after"))
            print(f"Interrupted {point} activation at height {i+1}, recovered {action}", flush=True)
    return dict(epoch=1, committee=pin, steps=steps, duplicate=duplicate, anchor_rotated=True, rejected=rejected,
                lost_ack_evidence_unchanged=True)
