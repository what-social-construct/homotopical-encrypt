"""Check the public capture of a staggered precommit over loopback TCP."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from precommit import capture
from staggered import StaggeredPrecommit


class StaggeredTransport(unittest.TestCase):
    def test_retry_between_deadlines_then_fresh_agreement(self):
        with TemporaryDirectory() as temp:
            root = Path(temp) / "public"
            pin = capture(root, StaggeredPrecommit)
            self.assertEqual(sha256((root / "roster").read_bytes()).hexdigest(), pin)
            self.assertEqual(len(list((root / "frames").iterdir())), 12)
            self.assertEqual(len(list(root.glob("*.jsonl"))), 5)


if __name__ == "__main__":
    unittest.main()
