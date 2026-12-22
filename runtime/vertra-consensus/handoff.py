"""Change the backup TLS pin, then interrupt a funded vote after one receipt."""

from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from dispatch import check
import follow
from resend import Resend, first_frame
import routed


class Handoff(Resend):
    after_one = True
    restart_schema = "vertra-station-handoff-v1"

    def station(self, stack, i, height, args, sockets):
        staged, inherited = super().station(stack, i, height, args, sockets)
        if i == 1:
            staged.append("--trace-retries")
        return staged, inherited

    def connect_first(self):
        # Peer 2 stays entirely isolated. The proposer has its own vote
        # and can receive one more without forming a quorum.
        self.block(3, [0, 2])
        self.block(1, [0, 2])

    def witness(self, recipient, event):
        def matching():
            return [e for e in routed.events(self.home[recipient], 2)
                    if e["event"] == event and e.get("peer") == 3 and e["frame"] == self.frame]
        routed.wait_for(self.children, lambda: bool(matching()), 15)
        row, = matching()
        return row

    def before_stop(self, rows):
        self.frame = first_frame(self.local, self.pin, self.share)
        sends = [e for e in rows if e["event"] == "send"]
        check(len(sends) == 1 and sends[0]["peer"] == 1 and sends[0]["frame"] == self.frame
              and sends[0]["phases"] == ["prevote"], "expected one bare prevote to voter 1")
        self.witness(1, "accept")
        self.block(1, [0, 2, 3])
        check(not any(e["event"] in ("accept", "prevote", "precommit", "decide")
                      for e in routed.events(self.home[2], 2)), "voter 2 was not isolated")
        print("Voter 1 accepted the prevote before interruption. Voter 2 is still isolated.")

    def reconnect(self):
        self.connect_first()
        self.release(3)
        repeat = self.witness(1, "duplicate_prevote")
        check(repeat["voters"] == [1, 3] and repeat["unchanged"] is True and
              repeat["ballot_digest"] == sha256(self.share).hexdigest(), "retry changed vote support")
        # Separate the duplicate from voter 2's first delivery. Do not let
        # the proposer exchange any frame with 2 until both are observed.
        self.block(2, [0, 1])
        self.block(3, [0])
        self.witness(2, "accept")
        self.block(2, [0])
        self.block(1, [0])
        print("Voter 1 retained two distinct prevotes. Voter 2 accepted the recovered vote.")

    def report(self, output, second, change):
        from handoff_report import analyze
        report = analyze(output, self.pin, self.first["checkpoint"], second["checkpoint"],
                         change.before_backup, change.after_backup, change.before_configuration)
        follow.write(output / "handoff.json", report)
        print("Checked both backup pins, the one-recipient interruption and both offline reads.")


def exercise(root, *args):
    from functools import partial
    from preflight import configuration_digest
    from rotation import rotate

    original = configuration_digest(root / "v0")
    print("Original validator configuration:", original, flush=True)

    follow.exercise(root, *args, successor=Handoff, rotate=partial(rotate, before_configuration=original))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-handoff-") as folder:
        routed.check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None,
                     exercise=exercise)
