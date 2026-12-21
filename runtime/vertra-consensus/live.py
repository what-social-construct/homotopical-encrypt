"""Two Vertra payments through independent signers, network peers and storage."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep

from validator import Validator, Rejected

HERE = Path(__file__).resolve().parent
NETWORK = HERE.parent / "vertra-network"
sys.path.insert(0, str(NETWORK))
import objects
from network import HOST, listen

KEYS = os.environ["VERTRA_KEYS"]
ZK = os.environ["VERTRA_ZK"]
IDS = range(4)


def run(*args):
    return subprocess.run(list(map(str, args)), check=True, text=True,
                          stdout=subprocess.PIPE).stdout.strip()


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()


def identity(folder):
    folder.mkdir(mode=0o700)
    subprocess.run(["openssl", "req", "-new", "-x509", "-nodes", "-newkey", "rsa:2048",
                    "-days", "1", "-sha256", "-subj", f"/CN=vertra-{folder.name}",
                    "-keyout", folder / "tls.key", "-out", folder / "tls.pem"],
                   check=True, stderr=subprocess.PIPE)


class Providers:
    """Explicit publication, two authorized mirrors and five independent clients."""

    def __init__(self, root, stack):
        self.clients = [root / f"reader-{i}" for i in range(5)]
        self.paths, self.sources, self.processes = [], [], []
        for reader in self.clients:
            identity(reader)
        for i in (0, 1):
            keys = root / f"provider-{i}"
            identity(keys)
            directory = keys / "public"
            directory.mkdir()
            self.paths.append(directory)
            with listen() as server:
                server.listen(16)
                port = server.getsockname()[1]
                fd = server.fileno()
                process = subprocess.Popen([sys.executable, "-B", NETWORK / "objects.py", str(fd),
                    keys, directory, *(r / "tls.pem" for r in self.clients)], pass_fds=(fd,))
                stack.callback(stop, process)
                self.processes.append(process)
                self.sources.append(objects.Source(port, (keys / "tls.pem").read_text()))

    def publish(self, folder):
        # These are application-supplied references to public inputs only.
        # The expected committee and checkpoint pins never come from storage.
        refs = {}
        for path in folder.iterdir():
            data = path.read_bytes()
            address = sha256(data).digest()
            refs[path.name] = address
            for directory in self.paths:
                objects.put(directory, data, address)
        return refs

    def download(self, i, refs, dest, *, scope):
        # A failed fetch must never inherit a named file from a prior request.
        dest.mkdir()
        cache = self.clients[i] / scope / "objects"
        for name, address in refs.items():
            try:
                data = objects.obtain(self.sources, i, self.clients[i], address, cache)
            except FileNotFoundError:
                continue
            (dest / name).write_bytes(data)

    def repair(self, address):
        good = objects.fetch(self.sources, 4, self.clients[4], address)
        objects.put(self.paths[0], good, address)
        assert self.sources[0].get(4, self.clients[4], address) == good


class Peers:
    """Control reachability only. Each process chooses its round, votes and decision."""

    def __init__(self, root, pin, height, slot, stack):
        self.root, self.pin, self.height, self.slot = root, pin, height, slot
        self.stack = stack
        self.sockets = []
        self.procs = {}
        for _ in IDS:
            server = stack.enter_context(socket.socket())
            server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            server.bind((HOST, 0))
            self.sockets.append(server)
        self.endpoints = root / f"ports-{height}.json"
        self.endpoints.write_text(json.dumps([s.getsockname()[1] for s in self.sockets]))

    def node(self, i):
        return self.root / f"node-{i}"

    def decision(self, i):
        return self.node(i) / f"decision-{self.height}"

    def log(self, i):
        return self.root / f"peer-{i}-{self.height}.log"

    def split(self, partitioned):
        for i in IDS:
            blocked = [j for j in IDS if (i // 2) != (j // 2)] if partitioned else []
            tmp = self.node(i) / "links.tmp"
            tmp.write_text(json.dumps(blocked))
            tmp.replace(self.node(i) / "blocked.json")

    def start(self, i):
        assert i not in self.procs or self.procs[i].poll() is not None
        sock = self.sockets[i]
        fds = () if sock.fileno() == -1 else (sock.fileno(),)
        args = [sys.executable, "-B", HERE / "peer.py", self.node(i), self.root / f"guard-{i}",
                self.root / "registry", self.pin, str(i), str(self.height), self.endpoints,
                "--slot", str(self.slot), "--timeout", "2"]
        if fds:
            args += ["--fd", str(fds[0])]
        with self.log(i).open("ab") as out:
            process = subprocess.Popen(args, pass_fds=fds, stdout=out, stderr=subprocess.STDOUT)
        self.stack.callback(stop, process)
        self.procs[i] = process
        sock.close()

    def wait(self, condition):
        deadline = monotonic() + 60
        while True:
            for i, proc in self.procs.items():
                if proc.poll() is not None:
                    raise RuntimeError(self.log(i).read_text()[-2500:])
            if condition():
                return
            if monotonic() > deadline:
                raise TimeoutError([self.log(i).read_text()[-700:] for i in self.procs])
            sleep(0.08)

    def agreed(self, ids):
        self.wait(lambda: all(self.decision(i).exists() for i in ids))
        for i in ids:
            assert (self.decision(i) / "slot").read_text() == str(self.slot)
        # Signing subsets and even outer rounds can differ. Each validator's
        # own certificates are independently checked by Lean at publication.


def parse(report):
    return dict(item.split("=", 1) for item in report.split())


def parallel(action, ids=IDS):
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(action, ids))


def provision(root, setup, workers):
    registry = root / "registry"
    registry.mkdir()
    shutil.copyfile(setup / "vk.bin", registry / "vk.bin")
    for i in IDS:
        node = root / f"node-{i}"
        node.mkdir(mode=0o700)
        (root / f"guard-{i}").mkdir(mode=0o700)
        run(KEYS, "keygen", node / "seed", registry / f"{i}.pub")

    def enroll(i):
        workers[i].command("enroll", registry, i, root / f"node-{i}" / "seed")
        return workers[i].command("init", root / f"store-{i}")

    assert len(set(parallel(enroll))) == 1
    pin = workers[0].command("pin", registry)
    assert len(bytes.fromhex(pin)) == 32
    print("Four validators enrolled under", pin)
    return pin


def payment(root, setup, worker, pin, parent, height):
    owner = root / f"owner-{height}"
    public = root / f"public-{height}"
    worker.command("prepare", root / "registry", pin, root / "store-0", parent, owner)
    public.mkdir()
    for slot in (1, 2):
        src = owner / str(slot)
        print(run(ZK, "prove", setup / "params.bin", src / "witness.bin", src / "public.bin",
                  public / f"{slot}.proof"))
    assert (owner / "1" / "ciphertext.bin").read_bytes() == (owner / "2" / "ciphertext.bin").read_bytes()
    assert (owner / "1" / "public.bin").read_bytes() != (owner / "2" / "public.bin").read_bytes()
    shutil.copyfile(owner / "1" / "ciphertext.bin", public / "cell")
    (public / "ticks").write_bytes(b"100")
    return public


def rejected(reason, worker, *args):
    try:
        worker.command(*args)
    except Rejected as e:
        assert reason in str(e), e
    else:
        raise AssertionError(f"accepted invalid {args[0]}: {reason}")


def settle(root, pin, parent, height, slot, workers, providers, public):
    refs = providers.publish(public)
    (root / f"owner-{height}").rename(root / f"offline-owner-{height}")
    public.rename(root / f"offline-public-{height}")
    inbox = [root / f"inputs-{height}-{i}" for i in IDS]
    registry = root / "registry"

    def args(i):
        return registry, pin, root / f"store-{i}", parent

    def admit(i):
        return workers[i].command("admit", *args(i), inbox[i], root / f"node-{i}",
                                  root / f"guard-{i}", i)

    def download(i):
        providers.download(i, refs, inbox[i], scope=f"payment-{height}")

    if height == 2:
        # Simulate unavailable replicas for the first fetch. No peer is
        # allowed to change its signing height or consume the previous output.
        address = refs["cell"]
        paths = [directory / address.hex() for directory in providers.paths]
        saved = paths[1].read_bytes()
        paths[0].write_bytes(saved + b"changed")
        paths[1].unlink()
        protected = [root / "node-0" / "series.state", root / "guard-0" / "series.guard",
                     root / "store-0" / "public-history"]
        prior = [p.read_bytes() for p in protected]
        download(0)
        assert admit(0).startswith("hold missing=cell ")
        assert [p.read_bytes() for p in protected] == prior
        inbox[0] = root / f"retry-{height}-0"
        objects.put(providers.paths[1], saved, address)
        print("Missing cell held validator 0 at height 1. The second provider is back online.")

    active = list(IDS) if height == 1 else [1, 2, 3]
    parallel(download, active)
    if height == 2:
        providers.repair(refs["cell"])
        print("The other validators fetched from the surviving copy and verified the repair.")
    ready = parallel(admit, active)
    assert len(set(ready)) == 1 and ready[0].startswith(f"ready height={height} "), ready
    states = parse(ready[0].split(" ", 1)[1])
    assert states["first"] != states["second"]
    print(f"Height {height} admitted two independently authorized spends at {parent}.")

    with ExitStack() as stack:
        peers = Peers(root, pin, height, slot, stack)
        peers.split(height == 1)
        for i in active:
            peers.start(i)
        if height == 1:
            peers.wait(lambda: all("round=1 entered" in peers.log(i).read_text() for i in IDS))
            assert not any(peers.decision(i).exists() for i in IDS)
            stop(peers.procs[3])
            peers.start(3)
            peers.split(False)
            print("2–2 partition stalled. Restarted validator 3 and restored connectivity.")
        else:
            peers.agreed(active)
            assert not peers.decision(0).exists()
            download(0)
            assert admit(0) == ready[0]
            peers.start(0)
            print("Three validators decided without proposer 0. Reconnecting it to collect the decision.")
        peers.agreed(IDS)

    def commit(i):
        return parse(workers[i].command("commit", *args(i), inbox[i], peers.decision(i)))

    if height == 2:
        before = (root / "store-0" / "public-history").read_bytes()
        rejected("Ed25519 verification failed", workers[0], "commit", *args(0), inbox[0],
                 root / "node-0" / "decision-1")
        assert (root / "store-0" / "public-history").read_bytes() == before
    reports = parallel(commit)
    result = reports[0]
    for report in reports:
        assert report["height"] == str(height)
        # The split and missing leader both preclude a round-zero decision.
        # A lagging process may skip round one on two signed future reports.
        assert int(report["round"]) > 0
        assert report["live"] == str((height - 1) * 2 + slot)
        assert report["state"] == states["first" if slot == 1 else "second"]
        assert report["spent"] == ("0" if height == 1 else "0,2")
        assert all(report[k] == result[k] for k in ("history", "checkpoint", "state"))
    print(f"All four stores agree at height {height}: {result}")
    return result


def recover(root, pin, first, second, workers, providers, wallet):
    """Start with the recipient's pins, public registry and remote copies."""
    registry = root / "registry"
    bundles = []
    for height, expected in [(1, first), (2, second)]:
        folder = root / f"bundle-{height}"
        refs = providers.publish(folder)
        assert refs["checkpoint.bin"].hex() == expected["checkpoint"]
        folder.rename(root / f"offline-bundle-{height}")
        bundles.append(refs)
    for i in IDS:
        (root / f"store-{i}").rename(root / f"offline-store-{i}")

    # Lose one complete provider. Fetch the entire bucket before selecting a cell.
    stop(providers.processes[0])
    one, two = root / "short", root / "full"
    for refs, dest in zip(bundles, (one, two)):
        providers.download(4, refs, dest, scope="recovery")
        assert {p.name for p in dest.iterdir()} == set(refs)
    stop(providers.processes[1])
    print("Validator stores offline. Retrieved both checkpoints from the remaining mirror.")

    def restore(i):
        worker = workers[i]
        store = root / f"replica-{i}"
        parent = worker.command("init", store)
        active = store / "public-history"
        args = ("restore", registry, pin, store)
        if i == 0:
            assert {p.name for p in (store / "objects").iterdir()} == {parent}
            result = parse(worker.command(*args, "genesis", two, second["checkpoint"]))
            published = active.stat()
            assert parse(worker.command(*args, second["checkpoint"], two, second["checkpoint"])) == result
            assert os.path.samestat(published, active.stat())
        elif i == 1:
            assert parse(worker.command(*args, "genesis", one, first["checkpoint"])) == first
            result = parse(worker.command(*args, first["checkpoint"], two, second["checkpoint"]))
            rejected("does not extend", worker, *args, second["checkpoint"], one, first["checkpoint"])
        else:
            copy = root / f"altered-{i}"
            shutil.copytree(two, copy)
            saved = active.stat()
            if i == 2:
                # A genuine height-two pair cannot replace the height-one pair.
                shutil.copyfile(copy / "2.rounds", copy / "1.rounds")
                rejected("Ed25519 verification failed", worker, *args, "genesis", copy, second["checkpoint"])
            else:
                rejected("Checkpoint encoding or pin mismatch", worker, *args, "genesis", copy,
                         first["checkpoint"])
                file = copy / "checkpoint.bin"
                data = bytearray(file.read_bytes())
                assert data[-3:] == b"\x01\x00\x00"
                data[-4] ^= 1
                file.write_bytes(data)
                rejected("Checkpoint differs from the computed successor", worker,
                         *args, "genesis", copy, sha256(data).hexdigest())
            assert os.path.samestat(saved, active.stat()) and active.read_bytes().hex() == parent
            return
        assert result == second and active.read_bytes().hex() == second["history"]

    parallel(restore)
    print("Verified cold recovery, prefix extension and retry. Rejected rollback, false state and wrong-height votes.")
    with Validator() as reader:
        cell = root / "restored.cell"
        command = ("read", registry, pin, root / "replica-0", second["checkpoint"])
        assert parse(reader.command(*command, cell)) == second
        assert cell.read_bytes() == (root / "offline-public-2" / "cell").read_bytes()
        key = root / "teaching-key"
        key.write_text("1\n")
        assert run(wallet, "open", key, cell) == "1"
        previous = root / "replica-0" / (first["history"] + ".rounds")
        data = previous.read_bytes()
        previous.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        rejected("Ed25519 verification failed", reader, *command, root / "bad.cell")
        assert not (root / "bad.cell").exists()
    print("Wallet opened bit 1. Damaged earlier evidence prevented a fresh read.")


def check(root, wallet, setup=None):
    if setup is None:
        setup = root / "setup"
        print(run(ZK, "setup", setup))
    with ExitStack() as stack:
        workers = [stack.enter_context(Validator()) for _ in IDS]
        providers = Providers(root, stack)
        pin = provision(root, setup, workers)
        parent = "genesis"
        reports = []
        for height, slot in [(1, 2), (2, 1)]:
            public = payment(root, setup, workers[0], pin, parent, height)
            result = settle(root, pin, parent, height, slot, workers, providers, public)
            parent = result["checkpoint"]
            assert parse(workers[0].command("export", root / "registry", pin, root / "store-0",
                                            parent, root / f"bundle-{height}")) == result
            reports.append(result)
        recover(root, pin, *reports, workers, providers, wallet)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-live-") as folder:
        check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
