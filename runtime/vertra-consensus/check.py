"""Run from lean/ under lake env. Every signer operation starts a new process."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

KEYS = os.environ["VERTRA_KEYS"]
ZK = os.environ["VERTRA_ZK"]
NODE = ("lean", "--run", "../runtime/vertra-consensus/Node.lean")
CHAIN = ("lean", "--run", "../runtime/vertra-consensus/Chain.lean")


def run(*args):
    reply = subprocess.run(list(map(str, args)), capture_output=True, text=True)
    if reply.returncode:
        raise RuntimeError(f"{args}: {reply.stdout} {reply.stderr}")
    return reply.stdout.strip()


def reject(expected, *args):
    reply = subprocess.run(list(map(str, args)), capture_output=True, text=True)
    if reply.returncode <= 0 or expected not in reply.stderr:
        raise AssertionError(f"expected {expected!r} from {args}: {reply}")


def provision(root, setup=None):
    if setup is None:
        setup = root / "setup"
        print(run(ZK, "setup", setup))
    registry = root / "registry"
    registry.mkdir()
    shutil.copyfile(setup / "vk.bin", registry / "vk.bin")
    for i in range(4):
        node = root / f"node-{i}"
        node.mkdir()
        run(KEYS, "keygen", node / "seed", registry / f"{i}.pub")
    (root / "roster").write_bytes(b"".join((registry / f"{i}.pub").read_bytes() for i in range(4)))
    pin = run("lean", "--run", "../runtime/vertra-consensus/Fixture.lean", root)
    assert len(bytes.fromhex(pin)) == 32
    print("Enrolled four unit-weight validators under", pin)
    # The same public wallet cell and two different signed owner intents.
    proposals = root / "proposals"
    proposals.mkdir()
    for output in (1, 2):
        owner = root / f"owner-{output}"
        proof = proposals / f"{output}.proof"
        print(run(ZK, "prove", setup / "params.bin", owner / "witness.bin", owner / "public.bin", proof))
    left, right = (root / f"owner-{i}" for i in (1, 2))
    for name in ("instance.bin", "witness.bin", "ciphertext.bin"):
        assert (left / name).read_bytes() == (right / name).read_bytes()
    assert (left / "public.bin").read_bytes() != (right / "public.bin").read_bytes()
    shutil.copyfile(left / "ciphertext.bin", proposals / "cell")
    for i, owner in enumerate((left, right), 1):
        other = proposals / f"{3 - i}.proof"
        reject("proof verification failed", ZK, "verify", registry / "vk.bin", owner / "public.bin", other)
        owner.rename(root / f"offline-{i}")
    print("Both proof substitutions rejected. Owner offline.")
    return pin


def admit(root, pin):
    registry, proposals = root / "registry", root / "proposals"
    for i in range(4):
        node = root / f"node-{i}"
        outcome = run(*NODE, "init", registry, pin, node, i, proposals, 100)
        targets = [(node / f"candidate-{output}.target").read_bytes() for output in (1, 2)]
        states = dict(row.split() for row in outcome.splitlines())
        assert set(states) == {"1", "2"} and states["1"] != states["2"]
        assert targets[0] != targets[1] and (node / "round.state").is_file()
        if i == 0:
            reference = (states, targets)
        else:
            assert reference == (states, targets)
        print(f"Validator {i} independently admitted both candidates.")
    check_frozen(root, pin, proposals)
    return states


def check_frozen(root, pin, proposals):
    node = root / "node-0"
    protected = [node / name for name in ("candidate-1.target", "candidate-2.target", "round.state")]
    before = [path.read_bytes() for path in protected]
    cmd = (*NODE, "init", root / "registry")
    wrong = damaged(bytes.fromhex(pin)).hex()
    reject("differs from the independent pin", *cmd, wrong, node, 0, proposals, 100)
    reject("Cannot replace an initialized round signer", *cmd, pin, node, 0, proposals, 101)
    assert [path.read_bytes() for path in protected] == before
    print("Rejected a changed committee pin and a second initialization.")


PHASE = ("prevote", "precommit")
LOCKED = "locked: intervening prevote QC required"
NEED_QC = "same-round prevote QC required"
BAD_ORDER = "unknown, repeated or unordered QC signer"
SHORT_QC = "expected three or four complete QC shares"


def damaged(data):
    return data[:-1] + bytes([data[-1] ^ 1])


def simulate(root, pin):
    """Drive a deterministic message schedule. Each signer owns its lock on disk."""
    audit = root / "audit"
    votes = audit / "votes"
    votes.mkdir(parents=True)
    registry, roster = root / "registry", root / "roster"

    def node(i):
        return root / f"node-{i}"

    def target(i, output):
        return node(i) / f"candidate-{output}.target"

    def close(r):
        for i in range(4):
            run(KEYS, "round-timeout", node(i), r)

    def share(i, r, p, output):
        return votes / f"{r}-{p}-{output}-{i}.share"

    def vote(i, r, p, output, qc=None, *, error=None, dest=None):
        out = dest or share(i, r, p, output)
        args = (KEYS, "round-vote", node(i), r, PHASE[p], target(i, output), qc or "-", out)
        if error:
            reject(error, *args)
            if dest is None:
                assert not out.exists()
        else:
            run(*args)
            assert len(out.read_bytes()) == 65 and out.read_bytes()[0] == i

    def propose(r, output, recipients, qc=None):
        # Authenticate the round-robin leader, exact locally admitted target
        # and any attached justification before asking the signer for a vote.
        leader = r % 4
        msg, sig = root / "proposal.msg", root / f"{r}-{output}.proposal"
        prefix = b"VERTRA_PROPOSAL_V1" + r.to_bytes(8, "big") + bytes([leader])

        def envelope(i, candidate):
            body = sha256(target(i, candidate).read_bytes()).digest()
            return prefix + body + sha256(qc.read_bytes() if qc else b"").digest()

        msg.write_bytes(envelope(leader, output))
        run(KEYS, "sign", node(leader) / "seed", msg, sig)
        msg.write_bytes(envelope(leader, 3 - output))
        reject("Ed25519 verification failed", KEYS, "verify", registry / f"{leader}.pub", msg, sig)
        for i in recipients:
            msg.write_bytes(envelope(i, output))
            run(KEYS, "verify", registry / f"{leader}.pub", msg, sig)
            vote(i, r, 0, output, qc)

    def check(path, r, p, output, error=None, keys=roster):
        args = (KEYS, "round-check", keys, pin, r, PHASE[p], target(0, output), path)
        if error:
            reject(error, *args)
        else:
            run(*args)

    def assemble(r, p, output, ids):
        header = b"VERTRA_QC_V1" + r.to_bytes(8, "big") + bytes([p])
        raw = header + b"".join(share(i, r, p, output).read_bytes() for i in ids)
        path = audit / ("commit.qc" if p else f"{r}.qc")
        if len(ids) < 3:
            path = root / f"minority-{r}-{output}.qc"
        path.write_bytes(raw)
        check(path, r, p, output, SHORT_QC if len(ids) < 3 else None)
        return path

    close(0)  # Proposer 0 never sends.
    vote(1, 0, 0, 1, error="round closed by timeout")
    # Proposer 1 signs both proposals. Neither half can form a quorum.
    for output, ids in [(1, (0, 1)), (2, (2, 3))]:
        propose(1, output, ids)
        assemble(1, 0, output, ids)
    vote(0, 1, 0, 2, error="conflicting vote")
    close(1)
    print("Missed proposer and equivocation across a 2–2 partition produced no quorum.")

    propose(2, 1, (0, 1, 2))
    bob = assemble(2, 0, 1, (0, 1, 2))
    vote(0, 2, 1, 1, error=NEED_QC)
    # Fail publication after the lock has reached disk. Retry in a fresh
    # process and withhold this share from the network, keeping it for audit.
    blocked, journal = root / "occupied", node(0) / "round.state"
    blocked.write_bytes(b"occupied")
    before = journal.read_bytes()
    vote(0, 2, 1, 1, bob, error="File exists", dest=blocked)
    assert blocked.read_bytes() == b"occupied" and journal.read_bytes() != before
    vote(0, 2, 1, 2, bob, error="conflicting vote")
    vote(0, 2, 1, 1, bob)
    close(2)
    vote(0, 3, 0, 2, error=LOCKED)
    vote(0, 3, 0, 2, bob, error=LOCKED)
    propose(3, 2, (1, 2, 3))
    carol = assemble(3, 0, 2, (1, 2, 3))
    close(3)
    print("The interrupted validator retained its Bob lock through restart and timeout.")

    vote(0, 2, 0, 2, error="backwards vote")
    vote(0, 4, 0, 2, error=LOCKED)
    bad = root / "bad.qc"
    bad.write_bytes(damaged(carol.read_bytes()))
    vote(0, 4, 0, 2, bad, error="invalid QC signature")
    # Connectivity recovers. Leader 0 now has QC3. Validator 1 is silent.
    final = (0, 2, 3)
    propose(4, 2, final, carol)
    prevote = assemble(4, 0, 2, final)
    vote(0, 4, 1, 2, carol, error=NEED_QC)
    for i in final:
        vote(i, 4, 1, 2, prevote)
    commit = assemble(4, 1, 2, final)
    vote(0, 5, 0, 1, error=LOCKED)
    check(commit, 4, 1, 1, "invalid QC signature")
    check(commit, 4, 0, 2, "QC round or phase mismatch")
    check(commit, 5, 1, 2, "QC round or phase mismatch")
    raw = commit.read_bytes()
    header, first, second, last = raw[:-195], raw[-195:-130], raw[-130:-65], raw[-65:]
    for malformed, reason in [
        (header + first + first + last, BAD_ORDER),
        (header + second + first + last, BAD_ORDER),
        (raw[:-1], SHORT_QC),
        (damaged(raw), "invalid QC signature"),
    ]:
        bad.write_bytes(malformed)
        check(bad, 4, 1, 2, reason)
    swapped = root / "swapped"
    keys = roster.read_bytes()
    swapped.write_bytes(keys[32:64] + keys[:32] + keys[64:])
    check(commit, 4, 1, 2, "invalid QC signature", swapped)
    certs = root / "certs"
    certs.mkdir()
    shutil.copyfile(prevote, certs / "prevote.qc")
    shutil.copyfile(commit, certs / "precommit.qc")
    assert len(list(votes.iterdir())) == 17
    print("Round 4 finalized Carol with validators 0, 2 and 3 after an intervening prevote quorum.")


def check_audit(root, pin):
    cmd = ("lean", "--run", "../runtime/vertra-consensus/Audit.lean",
           root / "registry", pin, root / "node-0")
    audit = root / "audit"
    result = run(*cmd, audit)
    assert result == "Reconstructed 4 vote histories and verified 17 shares"
    print(result)
    copy = root / "incomplete"
    shutil.copytree(audit, copy)
    shutil.copyfile(audit / "2.qc", copy / "3.qc")
    reject("Certificate differs from observed votes: 3.qc", *cmd, copy)
    shutil.copyfile(audit / "3.qc", copy / "3.qc")
    (copy / "votes" / "2-1-1-0.share").unlink()
    reject("Unexpected vote file set", *cmd, copy)
    print("Rejected a substituted unlock quorum and a missing private precommit.")


def check_chain(root, pin, states, wallet):
    registry, proposals = root / "registry", root / "proposals"
    store, certs = root / "store", root / "certs"
    pointer = store / "public-history"
    parent = run(*CHAIN, "init", store)
    assert pointer.read_bytes().hex() == parent
    cmd = (*CHAIN, "commit", registry, pin, store)
    failed = root / "mixed"
    shutil.copytree(certs, failed)
    shutil.copyfile(certs / "prevote.qc", failed / "precommit.qc")
    reject("requested phase", *cmd, parent, proposals, 2, 100, failed)
    shutil.copyfile(certs / "precommit.qc", failed / "precommit.qc")
    shutil.copyfile(root / "audit" / "3.qc", failed / "prevote.qc")
    reject("Prevote and precommit rounds differ", *cmd, parent, proposals, 2, 100, failed)
    reject("Ed25519 verification failed", *cmd, parent, proposals, 1, 100, certs)
    assert pointer.read_bytes().hex() == parent
    print("Rejected phase reuse, mixed rounds and the other independently valid spend.")
    result = run(*cmd, parent, proposals, 2, 100, certs)
    history = pointer.read_bytes().hex()
    checkpoint = result.splitlines()[1].split()[1]
    assert parent != history and len(bytes.fromhex(checkpoint)) == 32
    assert result.splitlines() == [
        f"history {history}", f"checkpoint {checkpoint}", "round 4", f"state {states['2']}",
        "height 1", "live resource IDs [2]", "spent resource IDs [0]",
    ]
    print(result)
    reject("Input 0 has already been spent", *cmd, history, proposals, 1, 100, certs)
    bundle = root / "bundle"
    assert run(*CHAIN, "export", registry, pin, store, checkpoint, bundle) == result
    data = (bundle / "checkpoint.bin").read_bytes()
    assert sha256(data).hexdigest() == checkpoint
    cell = (proposals / "cell").read_bytes()
    store.rename(root / "offline-store")
    proposals.rename(root / "offline-proposals")

    check_rejections(root, pin, bundle, parent, history, checkpoint, data)
    check_recovery(root, pin, bundle, parent, history, checkpoint, result, cell, wallet)


def check_rejections(root, pin, bundle, parent, history, checkpoint, data):
    registry = root / "registry"
    # A rejected restore can cache verified objects. Keep that store
    # separate so the successful recovery starts with only the empty index.
    rejected = root / "rejected"
    assert run(*CHAIN, "init", rejected) == parent
    active = rejected / "public-history"
    original = active.stat()
    restore = (*CHAIN, "restore", registry, pin, rejected)
    reject("Checkpoint encoding or pin mismatch", *restore, parent, bundle, history)
    forged = root / "forged"
    shutil.copytree(bundle, forged)
    # The final evidence-root byte precedes the inner and outer frame ends.
    # Rehash a canonical but incorrect state, even giving it its own pin.
    assert data[-3:] == b"\x01\x00\x00" and data[-5] == 1
    changed = damaged(data[:-3]) + data[-3:]
    (forged / "checkpoint.bin").write_bytes(changed)
    reject("Checkpoint differs from the computed successor", *restore, parent, forged,
           sha256(changed).hexdigest())
    (forged / "checkpoint.bin").write_bytes(data)
    proof = forged / "precommit.qc"
    proof.write_bytes(damaged(proof.read_bytes()))
    reject("Ed25519 verification failed", *restore, parent, forged, checkpoint)
    assert active.read_bytes().hex() == parent and os.path.samestat(original, active.stat())
    print("Rejected the wrong pin, a rehashed false state and a corrupt quorum before activation.")


def check_recovery(root, pin, bundle, parent, history, checkpoint, result, cell, wallet):
    registry = root / "registry"
    replica = root / "replica"
    assert run(*CHAIN, "init", replica) == parent
    assert {f.name for f in (replica / "objects").iterdir()} == {parent}
    active = replica / "public-history"
    restore = (*CHAIN, "restore", registry, pin, replica)
    assert run(*restore, parent, bundle, checkpoint) == result
    installed = active.stat()
    assert active.read_bytes().hex() == history
    assert run(*restore, history, bundle, checkpoint) == result
    assert os.path.samestat(installed, active.stat())
    bundle.rename(root / "offline-bundle")
    read = (*CHAIN, "read", registry, pin, replica, checkpoint)
    recovered = root / "recovered"
    assert run(*read, recovered) == result and recovered.read_bytes() == cell
    key = root / "teaching-key"
    key.write_text("1\n")
    assert run(wallet, "open", key, recovered) == "1"
    sidecar = replica / f"{history}.rounds"
    sidecar.write_bytes(damaged(sidecar.read_bytes()))
    reject("Ed25519 verification failed", *read, root / "bad-cell")
    assert not (root / "bad-cell").exists()
    print("Restored one spend, retried without republishing, reopened bit 1 and refused damaged evidence.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The consensus checks require Python assertions. Disable optimized mode.")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        pin = provision(root, Path(sys.argv[2]) if len(sys.argv) > 2 else None)
        states = admit(root, pin)
        simulate(root, pin)
        check_audit(root, pin)
        check_chain(root, pin, states, sys.argv[1])
