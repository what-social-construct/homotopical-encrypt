"""Exercise separately provisioned hosts with Vertra's real owner, ledger and signer."""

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
from time import monotonic, monotonic_ns, sleep

from live import IDS, NETWORK, ZK, Validator, parallel, parse, payment, rejected, run, stop
from provision import CLIENTS, MIRRORS, DUAL_ROLES, VOTERS, init, install
import observation
import objects
from network import HOST, listen

HERE = Path(__file__).resolve().parent
RELAYS = ("relay", "backup")


def provision(root, setup, workers, exchange):
    """Use the host tools for both public exchanges. No private file is copied."""
    observation.init(root / "source", exchange)
    for role in DUAL_ROLES:
        init(root / role, role, exchange, 1)
    shutil.copyfile(setup / "vk.bin", exchange / "vk.bin")
    for role in DUAL_ROLES:
        install(root / role, role, exchange)

    def enroll(i):
        home = root / f"v{i}"
        (root / f"guard-{i}").mkdir(mode=0o700)
        workers[i].command("enroll", home / "registry", i, home / "node" / "seed")
        name = f"{i}.pop"
        shutil.copyfile(home / "registry" / name, exchange / name)
        return workers[i].command("init", home / "store")

    assert len(set(parallel(enroll))) == 1
    for role in CLIENTS:
        install(root / role, role, exchange)
    pins = parallel(lambda i: workers[i].command("pin", root / f"v{i}" / "registry"))
    assert len(set(pins)) == 1 and len(bytes.fromhex(pins[0])) == 32
    workers[0].command("init", root / "issuer" / "store-0")
    print("Four independently enrolled registries agree on committee", pins[0])
    return pins[0]


def check_judgments(home, guard, pin, public, source, worker):
    """Reuse both genuine owner proofs. Only the independently signed reading changes."""
    from dispatch import Context
    node = home / "node"
    history = home / "store/public-history"
    before = history.read_bytes()
    with TemporaryDirectory(dir=home) as stage:
        directory = Path(stage)
        for name in ("1.proof", "2.proof", "cell"):
            shutil.copyfile(public / name, directory / name)
        for reading, expected in [(99, "hold observation=Undetermined"), (98, "reject observation=Invalid")]:
            (directory / "ticks").write_bytes(str(reading).encode())
            observation.sign(source, Context(pin, 1, "genesis"), directory)
            result = worker.command("admit", home / "registry", pin, home / "store", "genesis",
                                    directory, node, guard, 1)
            assert result.startswith(expected + " ") and result.endswith("height=0 live=0"), result
            assert history.read_bytes() == before
            assert not (node / "series.state").exists() and not (guard / "series.guard").exists()
    print("Signed 99 held, 98 rejected. Both owner proofs and the live input are reusable at 100.")


def check_window(root, pin, public, worker):
    home = root / "v1"
    node, guard = home / "node", root / "guard-1"
    history = home / "store" / "public-history"
    prior = history.read_bytes()
    check_judgments(home, guard, pin, public, root / "source", worker)
    args = ("admit-at", home / "registry", pin, home / "store", "genesis", public, node, guard, 1)
    # Even the direct Lean entry point checks the authority and the original
    # signed reading. A transport check alone would not cover cold replay.
    ticks = public / "ticks"
    saved = ticks.read_bytes()
    assert len(saved) == observation.SIZE
    try:
        for changed, reason in [(b"100", "Invalid observation key, packet or candidate size"),
                                (bytes([saved[0] ^ 1]) + saved[1:], "Observation context"),
                                (saved[:-1] + bytes([saved[-1] ^ 1]), "verification failed")]:
            ticks.write_bytes(changed)
            rejected(reason, worker, *args, 1, 0, 1)
    finally:
        ticks.write_bytes(saved)
    source = home / "registry/observation.pub"
    original = source.read_bytes()
    try:
        source.write_bytes((home / "trust/issuer.pub").read_bytes())
        rejected("independent pin", worker, *args, 1, 0, 1)
    finally:
        source.write_bytes(original)
    rejected("Submission does not follow the pinned checkpoint height", worker, *args, 2, 0, 1)
    rejected("Outside the submission admission window", worker, *args, 1, 0, 1)
    assert history.read_bytes() == prior
    assert not (node / "series.state").exists() and not (guard / "series.guard").exists()
    print("Rejected unsigned and altered observations, wrong source pin, height and expiry before signing.")


def inspect_validators(root, pin, height, worker):
    import preflight
    from dispatch import store
    from measure import preflights

    for i in IDS:
        home = root / f"v{i}"
        info = preflight.inspect(home, pin, i, root / f"guard-{i}", worker=worker,
            host="loopback", failure_domain="local", guard_domain="local",
            clock_uncertainty_ms=1)
        assert info["signer_height"] == height - 1 and not info["guard_distinct_device"]
        store(home / f"preflight-{height}.json", json.dumps(info).encode(), immutable=True)
        # Asymmetric test delays. A distant peer must not stall the other links.
        delays = [0 if i == j else 10 * (1 + (i + 2 * j) % 4) for j in IDS]
        store(home / "delays.json", json.dumps(delays).encode())
    _, placement = preflights(root, pin, height)
    assert placement["declared_hosts"] == 1 and not placement["separate_devices"]
    print(f"Height {height}: all four validators checked. Signers and guards share one test device.")


def delivery_report(root, output, pin, height, parent, result, *, retry_station=None):
    """Cross-check the local queues after shutdown, independently of peer timing."""
    from dispatch import Context, Route, MAX_ATTEMPTS, FIELDS, store

    context = Context(pin, height, parent)
    issuer = root / "offline-issuer"
    refs = observation.submission_refs(issuer / "registry/observation.pub", context,
                                       issuer / f"public-{height}")
    routes = {role: Route(root / f"offline-{role}", context)
              for role in ("issuer", *RELAYS, *VOTERS)}
    summary = dict(committee=pin, height=height, parent=parent, checkpoint=result["checkpoint"],
                   observation_sha256=refs["ticks"].hex(), attempt_limit=MAX_ATTEMPTS, recipients=[])
    for i in IDS:
        data = routes["issuer"].queued(i).read_bytes()
        for role in ("issuer", *RELAYS, f"v{i}"):
            route = routes[role]
            assert route.queued(i).read_bytes() == data
            # Historical inspection at issuance cannot authorize a live retry.
            assert route.recorded(i).refs == refs
        digest = sha256(data).digest()
        attempts = {}
        for role in RELAYS:
            route = routes[role]
            path = route.queued(i).with_suffix(".attempts")
            count = 0
            if os.path.lexists(path):
                log = path.read_bytes()
                count = len(log) // 32 - 1
                assert 0 < count <= MAX_ATTEMPTS
                scope = sha256(b"VERTRA_FORWARD_V2" + route.prefix(i, 0, 0) + route.ids[role]
                               + b"".join(refs[k] for k in FIELDS)).digest()
                assert log == scope + digest * count
            attempts[role] = count
        # This fixture sends a single window and deliberately retries v1.
        assert attempts["relay"] == int(i == 1 or (i == 0 and height == 1))
        assert attempts["backup"] == 1 + int(i == 1) + int(i == retry_station)
        summary["recipients"].append(dict(id=i, submission_sha256=digest.hex(), attempts=attempts))
    store(output / f"delivery-{height}.json", json.dumps(summary, indent=2).encode(), immutable=True)


def report(root, output, pin, height, parent, result):
    from measure import analyze
    from dispatch import store

    for i in IDS:
        dest = output / f"v{i}"
        dest.mkdir(mode=0o700, exist_ok=True)
        for name in (f"preflight-{height}.json", f"receipt-{height}.json", f"events-{height}.jsonl"):
            shutil.copyfile(root / f"v{i}" / name, dest / name)
    stats = analyze(output, pin, height, parent, result["checkpoint"])
    assert not stats["separate_devices"] and stats["links"]["deliveries"] > 0
    assert max(stats["links"]["injected_ms"]) > 0
    store(output / f"summary-{height}.json", json.dumps(stats, indent=2).encode(), immutable=True)
    print(f"Height {height} measured links:", stats["links"])
    print(f"Height {height} round coverage:", stats["rounds"])


def address(sock):
    host, port = sock.getsockname()
    return f"{host}:{port}"


def process(stack, log, args, sockets=()):
    with log.open("ab") as output:
        child = subprocess.Popen([sys.executable, "-Bu", *args], stdout=output,
            stderr=subprocess.STDOUT, pass_fds=tuple(s.fileno() for s in sockets))
    stack.callback(stop, child)
    for sock in sockets:
        sock.close()
    return child


def mirror_services(root, stack, sockets):
    servers = []
    for role, server in zip(MIRRORS, sockets):
        folder = root / role
        (folder / "public").mkdir(exist_ok=True)
        server.listen(16)
        args = [NETWORK / "objects.py", str(server.fileno()), folder / "tls", folder / "public",
                *(folder / "trust" / f"{client}.pem" for client in CLIENTS)]
        servers.append(process(stack, folder / "provider.log", args, [server]))
    return servers


def publish(root, folder):
    # Operator import at each mirror. No provider ever gets a signing key.
    refs = {}
    for file in folder.iterdir():
        data = file.read_bytes()
        refs[file.name] = sha256(data).digest()
        for i in (0, 1):
            objects.put(root / f"mirror-{i}" / "public", data, refs[file.name])
    return refs


def reserve_endpoints(exchange, stack):
    """Reserve one stable set of loopback addresses for all heights and restarts."""
    exchange.mkdir()
    mirrors = [stack.enter_context(listen()) for _ in MIRRORS]
    receivers = {key: stack.enter_context(listen()) for key in (*RELAYS, *VOTERS)}
    peers = [stack.enter_context(socket.socket()) for _ in IDS]
    for peer in peers:
        peer.bind((HOST, 0))
    routes = {k: address(s) for k, s in receivers.items()}
    endpoints = [dict(host=HOST, port=s.getsockname()[1]) for s in peers]
    (exchange / "route.json").write_text(json.dumps(routes))
    (exchange / "peers.json").write_text(json.dumps(endpoints))
    (exchange / "mirrors.json").write_text(json.dumps([address(s) for s in mirrors]))
    return mirrors, receivers, peers


def wait_for(children, condition, seconds=600):
    deadline = monotonic() + seconds
    while True:
        for log, child in children.items():
            if child.poll() is not None:
                raise RuntimeError(f"{log.name} exited: {log.read_text()[-2000:]}")
        if condition():
            return
        if monotonic() >= deadline:
            raise TimeoutError([log.read_text()[-800:] for log in children])
        sleep(0.05)


def events(home, height):
    path = home / f"events-{height}.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines(keepends=True)
            if line.endswith("\n")]


def partition(root, split):
    from dispatch import store
    for i in IDS:
        blocked = [j for j in IDS if i // 2 != j // 2] if split else []
        store(root / f"v{i}" / "node" / "blocked.json", json.dumps(blocked).encode())


def settle(root, pin, parent, height, slot, public, receivers, peers, *, schedule=None):
    """Only public input import, configured connectivity and observed receipts are shared."""
    from dispatch import Context, Route
    context = Context(pin, height, parent)
    homes = [root / f"v{i}" for i in IDS]
    scope = [pin, str(height), parent]
    issuer, relay, backup = root / "issuer", root / "relay", root / "backup"
    assert observation.verify(issuer / "registry/observation.pub", context, public) == b"100"
    refs = publish(root, public)
    with ExitStack() as stack:
        queues = {}
        for role in RELAYS:
            server = stack.enter_context(receivers[role].dup())
            log = root / role / f"queue-{height}.log"
            queues[log] = process(stack, log, [HERE / "dispatch.py", "queue", root / role, *scope,
                                             "--fd", str(server.fileno())], [server])
        wait_for(queues, lambda: all("Relay accepting" in log.read_text() for log in queues), 30)
        run(sys.executable, "-B", HERE / "dispatch.py", "publish", issuer, *scope, public)
        for queue in queues.values():
            stop(queue)
        routes = [Route(path, context) for path in (issuer, relay, backup)]
        for i in IDS:
            assert len({route.queued(i).read_bytes() for route in routes}) == 1
        # Only public trust material and queued, signed references remain at the relay.
        offline = root / "issuer-offline"
        issuer.rename(offline)
        print(f"Height {height}: both queues match. Issuer offline.")
        try:
            children = {}
            partition(root, height == 1)
            def launch(i, *, retry=False):
                sock = stack.enter_context(receivers[f"v{i}"].dup())
                peer = stack.enter_context(peers[i].dup())
                log = homes[i] / (f"retry-{height}.log" if retry else f"station-{height}.log")
                args = [HERE / "station.py", homes[i], *scope, str(i), root / f"guard-{i}",
                        "--slot", str(slot), "--timeout", "3", "--fd", str(sock.fileno()),
                        "--peer-fd", str(peer.fileno()), "--measure", "--delay-ms", homes[i] / "delays.json"]
                if i == 0:
                    args.append("--export")
                sockets = [sock, peer]
                if schedule is not None:
                    args, sockets = schedule.station(stack, i, height, args, sockets)
                children[log] = process(stack, log, args, sockets)
                return log

            for i in IDS:
                launch(i)
            wait_for(children, lambda: all("Accepting payment" in log.read_text() for log in children), 90)

            def forward(i, via=backup):
                run(sys.executable, "-B", HERE / "dispatch.py", "forward", via, *scope, str(i))

            def decided(i):
                return any(e["event"] == "decide" for e in events(homes[i], height))

            active = list(IDS) if height == 1 else [1, 2, 3]
            if height == 1:
                # No copy is available at first. Receipt of a signed reference
                # alone must not start signing or consume the payment.
                paths = [root / f"mirror-{i}" / "public" / refs["cell"].hex() for i in (0, 1)]
                saved = paths[1].read_bytes()
                paths[0].write_bytes(b"corrupt")
                paths[1].unlink()
                forward(0, relay)
                wait_for(children, lambda: "hold missing=cell" in (homes[0] / "station-1.log").read_text(), 40)
                assert not (homes[0] / "node" / "series.state").exists()
                assert not (root / "guard-0" / "series.guard").exists()
                objects.put(paths[1].parent, saved, refs["cell"])
                print("No vote on missing data. Restored one verified copy.")
            # Change route after an acknowledged delivery. An exact retry
            # from the other authorized leaf must preserve the station inbox.
            forward(1, relay)
            queued = Route(homes[1], context).queued(1)
            inode = queued.stat()
            down = root / "relay-offline"
            relay.rename(down)
            parallel(forward, active)
            delivered = monotonic_ns()
            forward(1)
            assert os.path.samestat(inode, queued.stat())
            print(f"Height {height}: backup delivered without the primary. Cross-route retry kept one inbox.")
            if schedule is not None:
                if height == 2:
                    # All four must have the new targets for the stale-frame
                    # check. Hold the initial proposer until its peers decide.
                    forward(0)
                assert not issuer.exists() and not relay.exists()
                start, label = schedule.begin(height, children, launch=launch, forward=forward)
            elif height == 1:
                wait_for(children, lambda: all(any(e["event"] == "enter" and e["round"] >= 1
                         for e in events(home, height)) for home in homes))
                assert not any(decided(i) for i in IDS)
                start = monotonic_ns()
                partition(root, False)
                label = "healed partition"
            else:
                assert not Route(homes[0], context).queued(0).exists()
                start = delivered
                label = "after active deliveries"
            wait_for(children, lambda: all(decided(i) for i in active))
            observed = (monotonic_ns() - start) // 1_000_000
            if height == 2:
                assert not decided(0)
                if schedule is None:
                    forward(0)
                    print("Three validators decided before the initial proposer received its submission.")
                else:
                    schedule.release(0)
                    print("Three validators decided before the initial proposer started its peer.")
            wait_for(children, lambda: all(decided(i) for i in IDS))
            records = [next(e for e in events(home, height) if e["event"] == "decide") for home in homes]
            assert all(e["slot"] == slot and e["round"] > 0 for e in records)
            if height == 2:
                assert records[0]["via"] == "relay"
            timings = [dict(id=e["id"], round=e["round"], via=e["via"],
                            process_ms=e["elapsed_ns"] // 1_000_000,
                            round_ms=e["round_elapsed_ns"] // 1_000_000
                            if "round_elapsed_ns" in e else None) for e in records]
            if schedule is None or height == 2:
                label += " to active decisions"
            print(f"Height {height} {label}: {observed} ms (observer). Local durations: {timings}")
            receipts = [home / f"receipt-{height}.json" for home in homes]
            wait_for(children, lambda: all(p.exists() for p in receipts))
            reports = [json.loads(p.read_text()) for p in receipts]
            assert len({r["admission"] for r in reports}) == 1
            result = reports[0]["result"]
            for receipt in reports:
                record = receipt["result"]
                assert all(record[k] == result[k] for k in ("history", "checkpoint", "state", "spent", "live"))
                assert record["height"] == str(height) and record["live"] == str(2 * (height - 1) + slot)
                assert record["spent"] == ("0" if height == 1 else "0,2")
            for i, home in enumerate(homes):
                route = Route(home, context)
                assert len(list((home / "queue").glob("*.payment"))) == height
                assert route.queued(i).read_bytes() == routes[2].queued(i).read_bytes()
            print("Independent validators committed", result)
            wait_for(children, lambda: (homes[0] / f"exported-{height}").exists())
            return result
        finally:
            if (root / "relay-offline").exists():
                (root / "relay-offline").rename(relay)
            offline.rename(issuer)


def restart(home, guard, pin, parent, result, receiver, peer):
    """Model a stop after publication but before the receipt was written."""
    receipt = home / "receipt-2.json"
    receipt.rename(home / "original-receipt-2.json")
    files = [home / "store" / "public-history", home / "node" / "series.state",
             guard / "series.guard"]
    before = [(path.stat(), path.read_bytes()) for path in files]
    with ExitStack() as stack:
        sock, listener = stack.enter_context(receiver.dup()), stack.enter_context(peer.dup())
        log = home / "recovery-2.log"
        args = [HERE / "station.py", home, pin, "2", parent, "0", guard,
                "--fd", str(sock.fileno()), "--peer-fd", str(listener.fileno())]
        child = process(stack, log, args, [sock, listener])
        wait_for({log: child}, lambda: receipt.exists() and "reopened decision" in log.read_text())
        record = json.loads(receipt.read_text())
        assert record["result"] == result and record["admission"] == "recovered"
        for path, (info, data) in zip(files, before):
            assert os.path.samestat(info, path.stat()) and path.read_bytes() == data
    print("Restored a missing receipt and reopened the decision without another vote.")


def collect(root, result, client, role):
    import bundle
    home, height = root / role, int(result["height"])
    folder = root / "v0" / f"bundle-{height}"
    refs = bundle.index(folder, height)
    publish(root, folder)
    dest = home / f"received-{height}"
    bundle.fetch(home, client, refs, height, result["checkpoint"], dest)
    return dest


def prepare_second(root, setup, pin, first, worker):
    home = root / "issuer"
    bundle = collect(root, first, 5, "issuer")
    parent = first["checkpoint"]
    restored = parse(worker.command("restore", home / "registry", pin,
                                    home / "store-0", "genesis", bundle, parent))
    assert restored == first
    print("Carol verified the first checkpoint from mirror objects and can now spend ID 2.")
    return payment(home, setup, worker, pin, parent, 2)


def check(root, wallet, setup=None, *, exercise=None):
    """Provision the same services and first signed payment for either local schedule."""
    from dispatch import Context
    output = Path(os.environ.get("VERTRA_OBSERVATIONS") or root / "observations")
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    if setup is None:
        setup = root / "setup"
        print(run(ZK, "setup", setup))
    with ExitStack() as services:
        exchange = root / "exchange"
        mirrors, receivers, peers = reserve_endpoints(exchange, services)
        with ExitStack() as enroll:
            workers = [enroll.enter_context(Validator()) for _ in IDS]
            pin = provision(root, setup, workers, exchange)
        with Validator() as issuer:
            public = payment(root / "issuer", setup, issuer, pin, "genesis", 1)
            observation.sign(root / "source", Context(pin, 1, "genesis"), public)
            if exercise is None:
                check_window(root, pin, public, issuer)
            inspect_validators(root, pin, 1, issuer)
        servers = mirror_services(root, services, mirrors)
        if exercise is not None:
            return exercise(root, wallet, setup, output, pin, public, servers, receivers, peers)
        first = settle(root, pin, "genesis", 1, 2, public, receivers, peers)
        with Validator() as issuer:
            public = prepare_second(root, setup, pin, first, issuer)
            observation.sign(root / "source", Context(pin, 2, first["checkpoint"]), public)
            inspect_validators(root, pin, 2, issuer)
        second = settle(root, pin, first["checkpoint"], 2, 1, public, receivers, peers)
        report(root, output, pin, 1, "genesis", first)
        report(root, output, pin, 2, first["checkpoint"], second)
        restart(root / "v0", root / "guard-0", pin, first["checkpoint"], second,
                receivers["v0"], peers[0])
        from routed_recovery import recover
        recover(root, output, pin, first, second, servers, wallet)
        delivery_report(root, output, pin, 1, "genesis", first)
        delivery_report(root, output, pin, 2, first["checkpoint"], second)
        print("Checked both relay logs against all eight signed submissions and station inboxes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Vertra integration tests require Python assertions.")
    with TemporaryDirectory(prefix="vertra-routed-") as folder:
        check(Path(folder), Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
