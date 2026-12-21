"""Process boundary for Vertra's local Lean checker. No network input here."""

from pathlib import Path
from select import select
import subprocess


class Rejected(Exception):
    """A complete command reached Lean and failed its checks."""


class Validator:
    """One local checker. Every command opens its own pinned inputs afresh."""

    def __init__(self):
        self.process = subprocess.Popen(
            ["lean", "--run", str(Path(__file__).with_name("Vertra.lean")), "worker"],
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
