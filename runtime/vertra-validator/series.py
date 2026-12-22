"""Check one Vertra height against local files. No network or peer is started."""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
import os

from pathlib import Path
import re
from select import select
import subprocess


class Rejected(Exception):
    """A complete command reached Lean and failed its checks."""


class Validator:
    """One local checker. Every command opens its own pinned inputs afresh."""

    def __init__(self):
        self.process = subprocess.Popen(
            ["lean", "--run", str(Path(__file__).resolve().with_name("Series.lean")), "worker"],
            text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=1,
        )

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.process.stdin.close()
        try:
            self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()

    def command(self, *args):
        fields = list(map(str, args))
        if any(c in field for field in fields for c in "\n\t\r"):
            raise ValueError("A local command argument contains a line or column break")
        self.process.stdin.write("\t".join(fields) + "\n")
        self.process.stdin.flush()
        source = self.process.stdout
        if not select([source], [], [], 600)[0]:
            self.process.kill()
            raise TimeoutError(f"Vertra checker stalled while processing {fields[0]}")
        line = source.readline()
        status, sep, body = line.rstrip("\n").partition("\t")
        if sep and status == "ok":
            return body
        if sep and status == "error":
            raise Rejected(body)
        raise RuntimeError(f"Vertra checker stopped or returned an unexpected response {line!r}")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def pin(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value), "invalid SHA-256 pin")
    return value


def summary(text, height):
    """Accept exactly one canonical reply for the requested ledger height."""
    keys = ["history", "checkpoint", "height", "live"]
    if height:
        keys += ["spent", "state", "round"]
    pairs = [s.partition("=") for s in text.split(" ")]
    require([k for k, _, _ in pairs] == keys and all(sep and v for _, sep, v in pairs),
            "unexpected ledger summary")
    row = {k: v for k, _, v in pairs}
    pin(row["history"])
    require(row["height"] == str(height), "wrong ledger height")
    if height:
        pin(row["checkpoint"])
        pin(row["state"])
        require(re.fullmatch(r"0|[1-9][0-9]*", row["round"]), "invalid decision round")
        require(row["live"] in (str(2 * height - 1), str(2 * height)), "wrong live output")
        spent = row["spent"].split(",")
        require(len(spent) == height and spent[0] == "0" and
                all(s in (str(2*i-1), str(2*i)) for i, s in enumerate(spent[1:], 1)),
                "wrong spent outputs")
    else:
        require(row["checkpoint"] == "genesis" and row["live"] == "0", "wrong genesis summary")
    return row


@dataclass(frozen=True)
class Admission:
    text: str
    candidates: tuple = ()

    @property
    def ready(self):
        return bool(self.candidates)


class WindowExpired(Rejected):
    """The original interval elapsed before Lean could publish the two targets."""


@contextmanager
def station_lock(home):
    """The standalone command and the routed station share one owner."""
    with (home / "station.lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


@dataclass(frozen=True)
class LocalValidator:
    """A local station's pinned ledger and signer. Only Lean can admit or commit."""

    worker: Validator
    home: Path
    guard: Path
    committee: str
    id: int
    height: int
    parent: str

    def __post_init__(self):
        pin(self.committee)
        require(type(self.id) is int and 0 <= self.id < 4, "invalid validator ID")
        require(type(self.height) is int and 0 < self.height < 2**64, "invalid height")
        if self.height == 1:
            require(self.parent == "genesis", "expected genesis at height one")
        else:
            pin(self.parent)

    @property
    def decision(self):
        return self.home / "node" / f"decision-{self.height}"

    def _run(self, command, parent, *args):
        return self.worker.command(command, self.home / "registry", self.committee,
                                   self.home / "store", parent, *args)

    def status(self):
        text = self._run("status", self.parent)
        require(summary(text, self.height - 1)["checkpoint"] == self.parent, "wrong parent")
        return text

    def admit(self, inputs, issued, expires):
        require(type(issued) is int and type(expires) is int and 0 <= issued < expires < 2**64,
                "invalid submission interval")
        try:
            text = self._run("admit-at", self.parent, inputs, self.home / "node", self.guard,
                             self.id, self.height, issued, expires)
        except Rejected as error:
            if str(error) == "Outside the submission admission window.":
                raise WindowExpired(str(error)) from error
            raise
        matched = re.fullmatch(r"ready height=([0-9]+) first=([0-9a-f]{64}) second=([0-9a-f]{64})", text)
        if matched:
            h, first, second = matched.groups()
            require(h == str(self.height) and first != second, "wrong or repeated successors")
            return Admission(text, (first, second))
        stopped = re.fullmatch(r"(?:hold (?:missing=(?:cell|ticks|[12]\.proof)|observation=Undetermined)"
                               r"|reject observation=Invalid) (.+)", text)
        require(stopped and summary(stopped[1], self.height - 1)["checkpoint"] == self.parent,
                "unexpected admission result")
        return Admission(text)

    def resume(self):
        if not os.path.lexists(self.decision):
            return None
        text = self._run("resume", self.parent, self.height, self.decision)
        if text == "pending":
            return None
        summary(text, self.height)
        return text

    def commit(self, inputs):
        text = self._run("commit-at", self.parent, self.height, inputs, self.decision)
        summary(text, self.height)
        return text

    def export(self, checkpoint, dest):
        text = self._run("export-at", pin(checkpoint), self.height, self.parent, dest)
        require(summary(text, self.height)["checkpoint"] == checkpoint, "wrong exported checkpoint")
        return text


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("home", type=Path)
    parser.add_argument("committee")
    parser.add_argument("height", type=int)
    parser.add_argument("parent")
    parser.add_argument("id", type=int)
    parser.add_argument("guard", type=Path)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("status", help="verify the pinned parent")
    admit = actions.add_parser("admit", help="check both local proposals in their supplied interval")
    admit.add_argument("inputs", type=Path)
    admit.add_argument("issued", type=int)
    admit.add_argument("expires", type=int)
    actions.add_parser("resume", help="verify an existing decision against the committed ledger")
    commit = actions.add_parser("commit", help="check both decision certificates and publish the successor")
    commit.add_argument("inputs", type=Path)
    export = actions.add_parser("export", help="export a checked checkpoint to a new directory")
    export.add_argument("checkpoint")
    export.add_argument("dest", type=Path)
    args = parser.parse_args(argv)
    try:
        with Validator() as worker:
            local = LocalValidator(worker, args.home, args.guard, args.committee, args.id, args.height, args.parent)
            with station_lock(local.home):
                if args.action == "admit":
                    return local.admit(args.inputs, args.issued, args.expires).text
                if args.action == "resume":
                    return local.resume() or "pending"
                if args.action == "commit":
                    return local.commit(args.inputs)
                if args.action == "export":
                    return local.export(args.checkpoint, args.dest)
                return local.status()
    except (Rejected, OSError, RuntimeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    print(main())
