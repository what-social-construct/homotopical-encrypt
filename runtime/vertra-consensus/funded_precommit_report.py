"""Reconcile two funded decisions, a stopped relay update and a locked signer retry.

The independently retained configuration pins the public registry. Signatures
and certificate pairs can be checked offline. Process exits, local file identity,
the admission checks and the wallet reads remain observations of the live run.
"""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from dispatch import check, digest
import follow_report
from follow_report import record
from measure import number
import peer
from precommit_report import ACTIVE, certificates, fields, sha, shares, signed_frames, trace
from provision import regular
import rejoin_report
import rotation_report


def proposal(raw, committee, height):
    """Decode just the two-height fixture's canonical TransferCodec vote target."""
    domain = b"HODGE_VOTE_TARGET_V1"
    check(raw.startswith(domain), "wrong target domain")
    pos, parts = len(domain), []
    for size in (32, 1, 1, 0, 0, *([32] * 8), 1):
        end = pos + 2 * size
        check(raw[pos:end:2] == b"\x01" * size and raw[end:end+1] == b"\x00",
              "wrong vote target encoding")
        parts.append(raw[pos+1:end:2])
        pos = end + 1
    check(pos == len(raw) and parts[:3] == [digest(committee), b"\x01", bytes([height])]
          and parts[-1] == b"\x02", "wrong committee, height or judgment")
    return tuple(x.hex() for x in parts[5:9])


def bindings(folder, chain, roster, admissions):
    targets, chosen = {}, {}
    for h, name, scope in ((1, "first", "source_scope"), (2, "second", "scope")):
        row = chain[name]
        targets[h] = {k: regular(folder / f"{h}-candidate-{k}.target") for k in (1, 2)}
        tag = peer.proposal_scope(chain["committee"], h, roster, targets[h])
        check(sha(tag) == chain[scope], "target set differs from the measured admission")
        views = [proposal(raw, chain["committee"], h) for raw in targets[h].values()]
        first, second = views
        check(first[0] != second[0] and first[1:3] == second[1:3] and first[3] != second[3]
              and admissions[h] == f"ready height={h} first={first[3]} second={second[3]}",
              "inconsistent alternatives or admission")
        chosen[h] = views[row["slot"]-1]
        check(chosen[h][3] == row["state"], "admitted state differs from the published state")
    check(chosen[2][1:3] == (chosen[1][0], chosen[1][3]), "different parent block or predecessor state")
    return targets, tag


def pair_digest(pv, pc):
    """Hash precisely the detached archive representation consumed by both readers."""
    return sha(b"".join(bytes([1, b]) for b in pv) + b"\x00" + pc)


def verify_locked(root, chain):
    folder = rotation_report.directory(root / "locked")
    registry = root / "rotation/after/registry"
    roster = b"".join(regular(registry / f"{i}.pub", 32) for i in peer.PEERS)
    admissions = {h: record(root / f"v3/receipt-{h}.json")["admission"] for h in (1, 2)}
    targets, scope = bindings(folder, chain, roster, admissions)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        pair = certificates(folder, work, roster, chain["committee"], targets[1][2], targets[2][1])
        pv, pc = pair[2, "prevote"], pair[2, "precommit"]
        frames = signed_frames(folder, work, roster, scope, pv, pc, targets[2][1])
    check([pair_digest(pair[h, "prevote"], pair[h, "precommit"]) for h in (1, 2)]
          == chain["certificate_pair_sha256"], "readers reported different certificates")
    evidence = trace(root, scope, frames, pv, pc, station_committee=chain["committee"])
    restart = evidence["restart"]
    rejoin_report.verify_readmission(restart, chain, record(root / "v3/receipt-2.json"),
                                     record(root / "delivery-2.json"))
    check(len({number(restart[k]) for k in ("interrupted_pid", "resumed_pid", "first_pid", "restart_pid")})
          == 4, "reused peer or station identity")
    votes = {i: [dict(event=phase, round=1, slot=1, ballot_digest=sha(shares(qc)[i]))
                 for phase, qc in (("prevote", pv), ("precommit", pc))] for i in ACTIVE}
    rejoin_report.verify_reservations(record(root / "reservations.json"), chain, votes)
    fields(record(root / "summary-2.json")["links"], deliveries=9, unmatched_accepts=3, ambiguous_frames=0)
    return dict(**evidence, lock_sha256=sha(pv), precommit_sha256=sha(shares(pc)[3]),
                original_frame=frames["precommit-3"][1], recovered_frame=frames["retry"][1])


def analyze(root, committee, first_checkpoint, second_checkpoint, before_backup, after_backup,
            before_configuration, approval_sha256):
    digest(approval_sha256)
    change = rotation_report.analyze(root, committee, first_checkpoint, second_checkpoint,
                                     before_backup, after_backup, before_configuration, approval_sha256)
    chain = follow_report.analyze(root, committee, first_checkpoint, second_checkpoint,
                                  retry_station=3, rotation=change)
    return dict(schema="vertra-funded-precommit-v1", chain=chain, rotation=change,
                locked=verify_locked(root, chain))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for name in ("committee", "first_checkpoint", "second_checkpoint", "before_backup", "after_backup",
                 "before_configuration", "approval_sha256"):
        parser.add_argument(name)
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (KeyError, ValueError, IndexError, TypeError, OSError, StopIteration, subprocess.TimeoutExpired) as error:
        parser.error(str(error) or "incomplete funded precommit evidence")
