"""Fixed two-height target encoding and guarded signers for local peer exercises.

These targets are admitted directly for testing. They carry no ledger funding.
"""

import os
import subprocess
from types import SimpleNamespace

import peer


def target(pin, slot):
    fields = [pin, b"\1", b"\1", b"", b"", bytes([slot]) * 32, *([bytes(32)] * 7), b"\2"]
    return b"HODGE_VOTE_TARGET_V1" + b"".join(
        b"".join(bytes([1, b]) for b in field) + b"\0" for field in fields)


PIN = bytes.fromhex("73" * 32)


def successor(slot):
    # The first payment chose slot two, with a zero successor-state digest
    # in target. Bind its block and this height in both new slots.
    fields = [PIN, b"\1", b"\2", b"", b"", bytes([slot + 2]) * 32, b"\2" * 32,
              *([bytes(32)] * 6), b"\2"]
    return b"HODGE_VOTE_TARGET_V1" + b"".join(
        b"".join(bytes([1, b]) for b in field) + b"\0" for field in fields)


def keys(*args):
    subprocess.run([os.environ["VERTRA_KEYS"], *map(str, args)], check=True, timeout=10)


def first_height(root):
    homes = [root / f"v{i}" for i in peer.PEERS]
    for i, home in enumerate(homes):
        (home / "node").mkdir(parents=True)
        (home / "registry").mkdir()
        (home / "trust").mkdir()
        (root / f"guard-{i}").mkdir()
        (home / "trust/peers.json").write_text("[5000,5001,5002,5003]")
        keys("keygen", home / "node/seed", home / f"registry/{i}.pub")
    public = [(home / f"registry/{i}.pub").read_bytes() for i, home in enumerate(homes)]
    peers = []
    for i, home in enumerate(homes):
        for j, key in enumerate(public):
            if j != i:
                (home / f"registry/{j}.pub").write_bytes(key)
        node, guard = home / "node", root / f"guard-{i}"
        (node / "roster").write_bytes(b"".join(public))
        for slot in (1, 2):
            (node / f"candidate-{slot}.target").write_bytes(target(PIN, slot))
        keys("series-init", node, i, PIN.hex(), node / "roster", guard)
        args = SimpleNamespace(id=i, node=node, guard=guard, registry=home / "registry",
                               pin=PIN.hex(), height=1, slot=1, timeout=60, gather_ms=0,
                               endpoints=home / "trust/peers.json", measure=True, events=home / "events-1.jsonl")
        (home / "work").mkdir()
        peers.append(peer.Peer(args, home / "work"))

    def quorum(owner, voters, phase, slot, proof=b""):
        for p in voters:
            p.cast(phase, slot, proof)
            owner.votes[phase][p.id] = p.votes[phase][p.id]
        return owner.quorum(phase, slot)

    def send(sender, receiver):
        frame = sender.snapshot()
        sender.observe("send", receiver.id, frame)
        receiver.receive(frame, set())

    a, b, c, late = peers
    old = quorum(a, peers[:3], 0, 1)
    a.cast(1, 1, old)
    a.advance(3)
    for p in peers[1:]:
        p.advance(2)
    recent = quorum(b, peers[1:], 0, 2)
    b.cast(1, 2, recent)
    c.remember(2, recent)
    c.advance(5)
    send(c, a)
    b.advance(4)
    send(b, a)
    b.advance(5)
    send(b, a)
    b.step()
    (root / "v1/5.prevote").write_bytes(b.votes[0][1][1])
    send(b, c)

    for p in peers[:3]:
        p.advance(6)
    prevote = quorum(a, peers[:3], 0, 2, recent)
    precommit = quorum(a, peers[:3], 1, 2, prevote)
    for p in peers[:3]:
        p.finish(6, 2, prevote, precommit)
    send(a, late)


def admit_second_height(root):
    parent = root / "chosen.target"
    parent.write_bytes(target(PIN, 2))
    for i in peer.PEERS:
        node = root / f"v{i}/node"
        for slot in (1, 2):
            (node / f"candidate-{slot}.target").write_bytes(successor(slot))
        keys("series-advance", node, root / f"guard-{i}", node / "decision-1/prevote.qc",
             node / "decision-1/precommit.qc", parent)
