"""Bind four signer journals to the funded or preapproved peer exercise."""

import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from dispatch import check
from peer import CERT, PEERS, PHASES, QC_SIZE, digest, proposal_scope, u64


def capture(active, root, timing, *, funded=True, stations=False):
    """Copy only the registry, targets, certificates and observed ballots.

    The two preparatory rounds leave individual signed shares on disk.
    For the network round the original shares are in the two decision
    certificates. Their signer IDs must match the actual local vote events.
    """
    homes = [active / (f"v{i}" if stations else str(i)) for i in PEERS]
    source = homes[0] if stations else active
    last = timing["round"]
    schema = timing["schema"]
    expected_round = {"vertra-entry-v1": 4, "vertra-catchup-v1": 5, "vertra-heal-v1": 5,
                      "vertra-stair-v1": 5}
    shared = schema == "vertra-shared-v1"
    check(timing["height"] == 1 and timing["slot"] == 2 and
          (last in (5, 6) if shared else last == expected_round.get(schema)), "unexpected entry schedule")
    check(type(funded) is bool, "expected explicit funding mode")
    check(not stations or (funded and shared), "expected funded station schedule")
    if not funded:
        check(shared and timing["committee"] == "11" * 32, "unexpected synthetic committee")
        registry = root
        for i in PEERS:
            shutil.copyfile(active / f"{i}/registry/{i}.pub", registry / f"{i}.pub")
    else:
        registry = root / "registry"
        registry.mkdir()
        for name in ["vk.bin", "observation.pub", *(f"{i}.{ext}" for i in PEERS for ext in ("pub", "pop"))]:
            shutil.copyfile(source / "registry" / name, registry / name)
    roster = b"".join((registry / f"{i}.pub").read_bytes() for i in PEERS)
    targets = {slot: (homes[0] / f"node/candidate-{slot}.target").read_bytes() for slot in (1, 2)}
    scope = proposal_scope(timing["committee"], 1, roster, targets)
    check(digest(scope).hex() == timing["scope"], "timing scope differs from the roster or targets")
    width = max(6, last + 1)
    slots = bytearray(len(PEERS) * width * 2)
    observed = []
    locks = []
    emitted = {}

    def record(i, r, phase, slot, share):
        offset = (i * width + r) * 2 + phase
        check(len(share) == 65 and share[0] == i and slots[offset] == 0, "wrong or repeated share")
        slots[offset] = slot
        observed.append(bytes([r, phase, slot]) + share)

    decision = homes[0] / "node/decision-1"
    for i in PEERS:
        home = homes[i]
        node = home / "node"
        check((node / "roster").read_bytes() == roster, "signer roster differs from the registry")
        dest = root / f"node{i}"
        dest.mkdir()
        for pattern in ("candidate-*.target", "lock-1-*.qc", "switch-1-*.qc"):
            for src in node.glob(pattern):
                shutil.copyfile(src, dest / src.name)
        for slot in (1, 2):
            name = f"candidate-{slot}.target"
            check((dest / name).read_bytes() == targets[slot],
                  "candidate differs across signers")
        for r, slot in ((0, 1), (2, 2)):
            for phase, name in enumerate(PHASES):
                path = home / f"{r}.{name}"
                if path.exists():
                    record(i, r, phase, slot, path.read_bytes())

        trace = home / ("events-1.jsonl" if stations else "events.jsonl")
        rows = [json.loads(line) for line in trace.read_bytes().splitlines()]
        check(rows and rows[0]["event"] == "context" and
              all(e["id"] == i and e["height"] == 1 for e in rows) and
              all(e["scope"] == timing["scope"] and e["committee"] == timing["committee"]
                  for e in rows if e["event"] == "context"),
              "journal context differs from timing report")
        for e in rows:
            if e["event"] == "enter" and 3 <= e["round"] <= last:
                k = e["locked_round"]
                if (shared or schema == "vertra-stair-v1") and i == 0 and e["round"] >= 5:
                    # At the second jump a newer certificate is known, but
                    # only the eventual prevote can use it to switch slots.
                    newer = (homes[1] / "node/lock-1-2-2.qc").read_bytes()
                    check((k, e["locked_slot"], e["valid_round"], e["valid_slot"]) == (0, 1, 2, 2)
                          and digest(newer).hex() == e["valid_digest"]
                          and newer == (dest / f"switch-1-{last}-2.qc").read_bytes(),
                          "second jump changed the lock or lost its separate justification")
                elif shared and i == 2:
                    newer = (homes[1] / "node/lock-1-2-2.qc").read_bytes()
                    check((k, e["locked_slot"], e["valid_round"], e["valid_slot"]) == (None, None, 2, 2)
                          and digest(newer).hex() == e["valid_digest"], "unlocked peer lost its cached quorum")
                elif k is not None:
                    retained = dest / f"lock-1-{k}-{e['locked_slot']}.qc"
                    check(e["valid_round"] == k and digest(retained.read_bytes()).hex() == e["valid_digest"],
                          "reported lock differs from the retained certificate")
                # A restart in a precommitted round has already taken
                # that round's lock. A fresh entry sees only prior rows.
                cutoff = e["round"] + int(k == e["round"])
                locks.append(bytes([i, cutoff, 0 if k is None else k + 1, e["locked_slot"] or 0]))
            if e["event"] in PHASES:
                key = (i, e["round"], e["event"])
                check(emitted.setdefault(key, e["ballot_digest"]) == e["ballot_digest"],
                      "restart changed a signed ballot")
        votes = [(e["round"], e["event"], e["slot"]) for e in rows if e["event"] in PHASES]
        expected = [(last, name, 2) for name in PHASES] if i < 3 else []
        if schema == "vertra-catchup-v1" and i == 0:
            expected.append((5, "precommit", 2))
        if shared and last == 6 and i == 1:
            expected.insert(0, (5, "prevote", 2))
            share = (home / "5.prevote").read_bytes()
            check(digest(share).hex() == emitted.get((1, 5, "prevote")),
                  "uncommitted prevote differs from the original emission")
            record(i, 5, 0, 2, share)
        check(votes == expected, "local votes differ from final signing set")
        if i < 3:
            # This final checkpoint is the lock implied by each observed
            # precommit. Earlier lock readings come from observed entries.
            locks.append(bytes([i, last + 1, last + 1, 2]))
        for name in ("slot", "prevote.qc", "precommit.qc"):
            check((node / "decision-1" / name).read_bytes() == (decision / name).read_bytes(),
                  "inconsistent decision files")

    final = root / "node0/decision-1"
    final.mkdir()
    shutil.copyfile(decision / "slot", final / "slot")
    for phase, name in enumerate(PHASES):
        qc = decision / f"{name}.qc"
        shutil.copyfile(qc, final / qc.name)
        data = qc.read_bytes()
        header = CERT + u64(last) + bytes([phase])
        check(len(data) == QC_SIZE and data.startswith(header), "unexpected final certificate")
        for i in range(3):
            start = len(header) + 65 * i
            share = data[start:start + 65]
            check(digest(share).hex() == emitted[i, last, name], "certificate differs from local ballot")
            record(i, last, phase, 2, share)
    check(len(observed) == 14 + int(last == 6), "incomplete entry journal")
    (root / "rows.bin").write_bytes(slots)
    (root / "observed.bin").write_bytes(b"".join(observed))
    (root / "locks.bin").write_bytes(b"".join(locks))
    for fault in ("missing", "replaced"):
        broken = root / fault
        broken.mkdir()
        for proof in (root / "node0").glob("lock-1-*.qc"):
            shutil.copyfile(proof, broken / proof.name)
    shutil.copyfile(final / "prevote.qc", root / f"replaced/switch-1-{last}-2.qc")


def audit(active, reports, timing, *, funded=True, stations=False):
    """Run with peers stopped and writers idle, before admitting the next height."""
    shared = timing["schema"] == "vertra-shared-v1"
    with TemporaryDirectory(prefix="vertra-entry-journal-") as tmp:
        capture(active, Path(tmp), timing, funded=funded, stations=stations)
        mode = "--catchup" if timing["round"] == 5 else "--entry"
        if timing["schema"] == "vertra-stair-v1":
            mode = "--stair"
        if shared:
            mode = "--expired" if timing["round"] == 6 else "--shared"
        args = [mode, tmp]
        if funded:
            args.append(timing["committee"])
        result = subprocess.run(["lean", "--run", Path(__file__).with_name("Journal.lean"), *args],
                                stdout=subprocess.PIPE, text=True, timeout=600, check=True)
    print(result.stdout.strip(), flush=True)
    report = dict(schema="vertra-entry-journal-v1", committee=timing["committee"],
                  height=1, scope=timing["scope"], round=timing["round"], slot=2,
                  funded=funded, journals=4, ballots=14 + int(timing["round"] == 6), rejected=["missing_switch", "replaced_switch"])
    with (reports / "journal.json").open("x") as output:
        json.dump(report, output, indent=2)
        output.write("\n")
