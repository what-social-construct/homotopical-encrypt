"""Run from lean/ under lake env. Every CLI invocation starts a fresh process."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory

KEYS = os.environ["VERTRA_KEYS"]
ZK = os.environ["VERTRA_ZK"]
RUN = ("lean", "--run", "../runtime/vertra-validator/Run.lean")
CHAIN = ("lean", "--run", "Protocol/Storage/PublicStack/LocalChain.lean")


def check_loopback():
    """Check the transport prerequisite before creating keys and proving."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
            listener.bind(("127.0.0.1", 0))
            listener.listen(1)
    except OSError as error:
        raise SystemExit(f"Certified delivery requires an IPv4 loopback listener: {error}") from error


def run(*args):
    result = subprocess.run(list(map(str, args)), stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    return result.stdout.strip()


def reject(*args):
    result = subprocess.run(list(map(str, args)), capture_output=True, text=True)
    if result.returncode <= 0 or "uncaught exception" not in result.stderr:
        raise AssertionError(f"expected a checked rejection for {args}: {result}")


def check_signed_fields(root, pin):
    """Independently check the exact journal bytes and every vote coordinate."""
    domain = b"HODGE_VOTE_TARGET_V1"
    filename = f"{pin}-1-1-2-0.vote"
    journal = root / "node-0" / filename
    target = journal.read_bytes()
    assert all((root / f"node-{i}" / filename).read_bytes() == target for i in (1, 2))
    assert target.startswith(domain)
    offsets = []
    cursor = len(domain)
    # Framed committee, epoch, height, round, phase, eight digests and judgment.
    for size in (32, 1, 1, 1, 0, *([32] * 8), 1):
        offsets.append(cursor)
        for _ in range(size):
            assert target[cursor] == 1
            cursor += 2
        assert target[cursor] == 0
        cursor += 1
    assert cursor == len(target)
    assert target[offsets[0]+1:offsets[1]-1:2].hex() == pin
    assert [target[offsets[i]+1] for i in (1, 2, 3, 13)] == [1, 1, 2, 2]
    public = root / "registry" / "0.pub"
    signature = root / "vote-signature"
    signature.write_bytes((root / "2-0.share").read_bytes()[1:])
    run(KEYS, "verify", public, journal, signature)
    changed = root / "changed-target"
    for offset in offsets:
        candidate = bytearray(target)
        if candidate[offset] == 0:  # Phase zero has an empty digit list.
            candidate[offset:offset+1] = bytes([1, 1, 0])
        else:
            candidate[offset+1] ^= 3
        changed.write_bytes(candidate)
        result = subprocess.run([KEYS, "verify", public, changed, signature], capture_output=True)
        assert result.returncode == 1 and b"Ed25519 verification failed" in result.stderr


def check(root, wallet, setup=None):
    if setup is None:
        setup = root / "setup"
        print(run(ZK, "setup", setup))
    reg = root / "registry"
    reg.mkdir()
    shutil.copyfile(setup / "vk.bin", reg / "vk.bin")
    nodes = [root / f"node-{i}" for i in range(4)]
    for i, node in enumerate(nodes):
        node.mkdir()
        run(KEYS, "keygen", node / "seed", reg / f"{i}.pub")
    for i, node in enumerate(nodes):
        run(*RUN, "enroll", reg, i, node / "seed")
    pin = run(*RUN, "pin", reg)
    print("Pinned development committee", pin)
    for name, replacement in (("3.pub", "2.pub"), ("3.pop", "2.pop")):
        altered = root / f"bad-{name}"
        shutil.copytree(reg, altered)
        shutil.copyfile(altered / replacement, altered / name)
        reject(*RUN, "pin", altered)

    def command(action, *args):
        return (*RUN, action, reg, pin, *args)

    owner, proof = root / "owner", root / "owner.proof"
    run(*command("prepare", owner))
    assert b"VERTRA_OWNER_VALUE_V2" in (owner / "public.bin").read_bytes()
    print(run(ZK, "prove", setup / "params.bin", owner / "witness.bin", owner / "public.bin", proof))
    cell = root / "cell"
    shutil.copyfile(owner / "ciphertext.bin", cell)
    owner.rename(root / "offline-owner")
    run(wallet, "check", 1, cell)
    store, replica = root / "store", root / "replica"
    parent = run(*RUN, "init", store)
    assert run(*RUN, "init", replica) == parent
    pointer = store / "public-history"
    assert pointer.read_bytes().hex() == parent

    def vote(i, number, ticks, output, *, ciphertext=cell, evidence=proof):
        return command("vote", nodes[i], i, evidence, ciphertext, number, ticks, output)

    def submit(number, ticks, cert, *, tip=parent):
        return command("submit", store, tip, proof, cell, number, ticks, cert)

    def gather(number, ticks):
        roots, shares = [], []
        for i in range(3):
            path = root / f"{number}-{i}.share"
            roots.append(run(*vote(i, number, ticks, path)))
            shares.append(path.read_bytes())
        assert len(set(roots)) == 1 and len(roots[0]) == 64
        cert = root / f"{number}.cert"
        cert.write_bytes(b"".join(shares))
        print(f"Round {number}, reading {ticks}, weight 5/6, proposed state {roots[0]}")
        return cert, roots[0]

    unused = root / "unused"
    assert run(*vote(0, 0, 99, unused, ciphertext=root / "missing")) == "hold missing ciphertext"
    assert not unused.exists()
    changed = root / "altered"
    changed.write_bytes(cell.read_bytes() + b"\0")
    reject(*vote(0, 0, 99, unused, ciphertext=changed))
    changed.write_bytes(bytes(264))
    reject(*vote(0, 0, 99, unused, evidence=changed))
    reject(*command("vote", nodes[0], 1, proof, cell, 0, 99, unused))
    assert not unused.exists()

    held, _ = gather(0, 99)
    assert run(*submit(0, 99, held)) == f"hold {parent}"
    assert pointer.read_bytes().hex() == parent
    # After restart the same slot permits an exact retry, but no conflicting vote.
    run(*vote(0, 0, 99, unused))
    assert unused.read_bytes() == held.read_bytes()[:65]
    reject(*vote(0, 0, 100, root / "conflict"))
    invalid, _ = gather(1, 98)
    reject(*submit(1, 98, invalid))
    assert pointer.read_bytes().hex() == parent

    cert, state = gather(2, 100)
    check_signed_fields(root, pin)
    reject(*submit(2, 100, held))
    reject(*submit(3, 100, cert))
    reject(*submit(2, 101, cert))  # Different evidence, same Valid judgment.
    reject(*submit(2, 100, cert, tip="0" * 64))
    data = cert.read_bytes()
    for bad in (data[:130], data + data[-65:], data[:-1], data[:130] + b"\x04" + data[131:],
                data[:130] + b"\x03" + data[131:]):
        changed.write_bytes(bad)
        reject(*submit(2, 100, changed))
    assert pointer.read_bytes().hex() == parent
    target = run(*submit(2, 100, cert))
    assert target == pointer.read_bytes().hex() and target != parent
    reject(*submit(2, 100, cert, tip=target))
    print("Verified hold, rejection, slot recovery, distinct weight and one spend at", target)

    check_delivery(root, wallet, pin, parent, target, state)


def recover(root, pin, source, target, state, output):
    status = run(*RUN, "replay", root / "registry", pin, source, target, output)
    assert status.splitlines() == [f"state {state}", "height 1", "live resource IDs [1]",
                                   "spent resource IDs [0]"]
    assert output.read_bytes() == (root / "cell").read_bytes()


def check_delivery(root, wallet, pin, parent, target, state):
    """Replay the archived payment and deliver it to an empty replica."""
    reg, store, replica = root / "registry", root / "store", root / "replica"
    cert, held = root / "2.cert", root / "0.cert"
    recover(root, pin, store, target, state, root / "checked")
    bucket = root / "history.bucket"
    run(*CHAIN, "read-bucket", store, target, bucket)
    # Unpacking can cache inactive objects before certificate rejection.
    # Keep the actual recipient at its freshly initialized genesis.
    rejected = root / "rejected-replica"
    shutil.copytree(replica, rejected)
    reject(*RUN, "sync", reg, pin, rejected, parent, bucket, target, held)
    assert (rejected / "public-history").read_bytes().hex() == parent
    assert {f.name for f in (replica / "objects").iterdir()} == {parent}
    store.rename(root / "offline-store")
    subprocess.run([sys.executable, "../runtime/vertra-network/check.py", "certified", reg,
                    pin, replica, parent, bucket, target, cert], check=True)
    check_recovery(root, wallet, pin, replica, target, state)


def check_recovery(root, wallet, pin, replica, target, state):
    """Read the delivered cell offline and fail closed on damaged evidence."""
    retrieved = root / "retrieved"
    recover(root, pin, replica, target, state, retrieved)
    key = root / "teaching-key"
    key.write_text("1\n")
    assert run(wallet, "open", key, retrieved) == "1"

    # Neither a valid signature set for another judgment nor a damaged local
    # object may be used after restart, even under the right history pin.
    sidecar = replica / f"{target}.cert"
    data = (root / "2.cert").read_bytes()
    assert sidecar.read_bytes() == data
    replay = (*RUN, "replay", root / "registry", pin, replica, target, root / "bad-recovery")
    sidecar.write_bytes((root / "0.cert").read_bytes())
    reject(*replay)
    sidecar.write_bytes(data)
    (replica / "objects" / sha256(retrieved.read_bytes()).hexdigest()).write_bytes(b"")
    reject(*replay)
    assert not (root / "bad-recovery").exists()
    print("Verified certified replica replay, one-bit recovery and rejection of damaged evidence.")


if __name__ == "__main__":
    check_loopback()
    with TemporaryDirectory() as scratch:
        check(Path(scratch), sys.argv[1], Path(sys.argv[2]) if len(sys.argv) == 3 else None)
