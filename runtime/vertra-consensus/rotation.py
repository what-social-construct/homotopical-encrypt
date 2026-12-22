"""Local fixture for replacing only the backup relay between two payments.

All queue and station processes are stopped at this boundary. The controller
acts as the operator approving the new leaf. This is not a distributed update
protocol. The two challenges never enter the payment queues.
"""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import ssl
import stat
import subprocess
import sys
from time import time
from typing import Optional

from dispatch import Context, DOMAIN_V2, FIELDS, QUEUE_TIMEOUT, Route, SIZE, check, store
from network import fingerprint
import observation
import preflight
from provision import ROUTED, VOTERS, init, install, regular
import submission


ROLES = (*ROUTED, "backup")
RECIPIENT = 3
LEAF = "trust/backup.pem"
EXIT_INSTALL = 73


def directory(path):
    check(path.is_dir() and not path.is_symlink(), "expected a real evidence directory")
    return path


def configuration(home):
    for folder in (home, home / "trust", home / "registry"):
        directory(folder)
    files = preflight._shared(home)  # The same bounded public allow-list the stations pin.
    check(LEAF in files, "rotation requires a dual route")
    return files


def pending_backup(root, before, approved):
    """Inspect every stopped role before continuing an approved public-pin change."""
    backup = directory(root / "backup")
    check(approved != before[LEAF] and
          regular(directory(backup / "retired-tls") / "tls.pem") == before[LEAF] and
          regular(directory(backup / "tls") / "tls.pem") == approved and
          regular(directory(root / "next-exchange") / "backup.pem") == approved,
          "backup keys or approval changed")
    common = ("trust/route.json", "trust/issuer.pub", *(f"trust/{role}.pem" for role in ROUTED))
    remaining = []
    for role in ROLES:
        home = directory(root / role)
        directory(home / "trust")
        check(regular(home / "role") == role.encode(), "wrong role during backup change")
        leaf = regular(home / LEAF)
        check(leaf in (before[LEAF], approved), "unexpected backup pin")
        if role in VOTERS:
            check(configuration(home) == {**before, LEAF: leaf}, "unrelated validator change")
        else:
            check(all(regular(home / key) == before[key] for key in common), "unrelated route change")
            if role == "issuer":
                directory(home / "registry")
                check(all(regular(home / k) == v for k, v in before.items()
                          if k.startswith(("registry/", "trust/mirror"))), "unrelated issuer change")
        if leaf != approved:
            remaining.append(role)
        else:
            check(not remaining, "backup installation is not an ordered prefix")
    return tuple(remaining)


@contextmanager
def stopped(root):
    """Serialize cooperating controllers, public installs, stations and queues."""
    with ExitStack() as locks:
        directory(root)
        for role in ROLES:
            home = directory(root / role)
            names = ("role", "queue.lock", "station.lock") if role in VOTERS else ("role", "queue.lock")
            for name in names:
                fd = os.open(home / name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
                locks.callback(os.close, fd)
                info = os.fstat(fd)
                check(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, "invalid role or queue lock")
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def install_backup(root, before, approved, *, verify):
    """Resume at the first remaining role. Never replace an already installed leaf."""
    with stopped(root):
        pending = pending_backup(root, before, approved)
        verify()
        for role in pending:
            store(root / role / LEAF, approved)
        check(not pending_backup(root, before, approved), "incomplete backup change")
        verify()
    return pending


def _mark(path):
    info = path.stat()
    return info.st_dev, info.st_ino, sha256(regular(path)).digest()


def _fixed(root):
    """Evidence which cannot change at the stopped height-one boundary."""
    result = {}
    for i in range(4):
        home = root / f"v{i}"
        for path in (home / "store/public-history", home / "node/series.state",
                     root / f"guard-{i}/series.guard", home / "node/decision-1/prevote.qc",
                     home / "node/decision-1/precommit.qc", home / "node/decision-1/slot"):
            result[path] = _mark(path)
    return result


def _queues(root, context, *, staged=False):
    result = {}
    submissions = {}
    for role in ROLES:
        home = directory(root / role)
        route = Route(home, context)
        if not staged or role != "backup":
            route.require_role(role)
        folder = directory(home / "queue")
        names = {}
        for i in (range(4) if role not in VOTERS else [int(role[1])]):
            path = route.queued(i)
            route.recorded(i)
            names[path.name] = _mark(path)
            check(submissions.setdefault(i, names[path.name][2]) == names[path.name][2],
                  "inconsistent prior submission")
            log = path.with_suffix(".attempts")
            if role in route.relays and os.path.lexists(log):
                names[log.name] = _mark(log)
        check({p.name for p in folder.iterdir()} == names.keys(), "unexpected prior queue content")
        result[role] = names
    return result


def _exchange(receiver, listener, keys, packet, failure=None):
    """Exercise both pins on the actual station socket without starting its payment window."""
    name = f"v{RECIPIENT}"
    receiver.require_role(name)
    endpoint = receiver.endpoints[name]
    check(listener.getsockname() == endpoint[:2], "wrong test listener")
    seen = []

    def verify(data):
        seen.append(data)
        receiver.verify(data, RECIPIENT)

    with listener.dup() as server, ThreadPoolExecutor(1) as pool:
        server.settimeout(QUEUE_TIMEOUT)
        task = pool.submit(submission.receive, server, receiver.keys, receiver.pems["relay"],
                           verify, max_bytes=SIZE, alternate_sender=receiver.pems["backup"])
        try:
            submission.send(endpoint, keys, packet, timeout=QUEUE_TIMEOUT)
        except (OSError, EOFError):
            if failure is None:
                raise
        else:
            check(failure is None, "unexpected acknowledgement of a retired authorization")
        try:
            # The socket already bounds accept, handshake and frame reads.
            task.result()
        except ssl.SSLError as error:
            # Apple's LibreSSL can label "no certificate returned" with
            # UNEXPECTED_END_OF_EARLY_DATA. A socket timeout alone never counts.
            check(failure == "leaf" and not seen and (error.reason in
                  ("CERTIFICATE_VERIFY_FAILED", "PEER_DID_NOT_RETURN_A_CERTIFICATE")
                  or "no certificate returned" in str(error)),
                  "unexpected TLS failure")
        except ValueError as error:
            check((failure == "path" and seen == [packet] and
                   str(error) == "wrong operation, path or checkpoint context") or
                  (failure == "leaf" and not seen and str(error) == "wrong peer certificate"),
                  "unexpected application or TLS rejection")
        else:
            check(failure is None and seen == [packet], "missing challenge or expected refusal")


@dataclass
class Handoff:
    committee: str
    parent: str
    before: dict
    after: dict
    queues: dict
    old: bytes
    new: bytes
    approval_sha256: Optional[str] = None
    installation: Optional[dict] = None

    @property
    def before_configuration(self):
        return preflight._configuration_digest(self.before)

    @property
    def before_backup(self):
        return fingerprint(self.before[LEAF].decode("ascii"))

    @property
    def after_backup(self):
        return fingerprint(self.after[LEAF].decode("ascii"))

    def previous(self, root):
        """Give the ordinary H1 delivery check its original trust and unchanged records."""
        history = root / "prior-routes"
        for role, names in self.queues.items():
            source = directory(root / f"offline-{role}")
            queue = directory(source / "queue")
            dest = history / f"offline-{role}"
            for name, data in self.before.items():
                if name.startswith("trust/") or (role == "issuer" and name == "registry/observation.pub"):
                    store(dest / name, data, immutable=True)
            for name, mark in names.items():
                record = queue / name
                check(_mark(record) == mark, "original queue or attempt log changed")
                store(dest / "queue" / name, regular(record), immutable=True)
            if role == "issuer":
                public = directory(source / "public-1")
                for name in FIELDS:
                    store(dest / "public-1" / name, regular(public / name), immutable=True)
        return history

    def report(self, root, output, second):
        from rotation_report import save
        return save(self, root, output, second["checkpoint"])


def _interrupted_install(root, approval, before, approved):
    """Exercise fresh processes. The fault injector exists only in the local test driver."""
    import backup_install
    grant = backup_install.read_approval(root, approval)
    harness = Path(__file__).with_name("test_rotation.py")
    steps = []

    def marks():
        return {role: _mark(root / role / LEAF) for role in ROLES}

    previous = marks()
    for start, end, code in ((0, 4, EXIT_INSTALL), (4, 5, EXIT_INSTALL), (5, 7, 0), (7, 7, 0)):
        args = ([harness, "--interrupt", root, approval, end - start] if code else
                [backup_install.__file__, "resume", root, approval])
        with subprocess.Popen([sys.executable, "-B", *map(str, args)], stdout=subprocess.PIPE) as child:
            try:
                output, _ = child.communicate(timeout=30)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise
            check(child.returncode == code, "unexpected backup controller exit")
            pid = child.pid
        with stopped(root):
            check(backup_install.read_approval(root, approval) == grant, "changed installation approval")
            remaining = pending_backup(root, before, approved)
            boundary = backup_install._boundary(root, grant["committee"], grant["checkpoint"])
            current = marks()
            configs = [preflight.configuration_digest(root / v) for v in VOTERS]
        changed = [role for role in ROLES if current[role] != previous[role]]
        check(changed == list(ROLES[start:end]) and remaining == ROLES[end:]
              and boundary == grant["boundary_sha256"], "unexpected state after installer exit")
        check(not output if code else json.loads(output) == {"installed": changed},
              "installer reply differs from observed updates")
        check(len(set(configs)) == (2 if code else 1), "unexpected station configuration split")
        steps.append(dict(pid=pid, exit_code=code, installed=changed, configurations=configs,
                          boundary_sha256=boundary))
        previous = current
    check(len({step["pid"] for step in steps}) == 4, "expected four different controllers")
    print("Two stopped installer exits. Reopened v3 and backup, then repeated without writes.", flush=True)
    return dict(schema="vertra-installation-v1", approval_sha256=approval, controllers=steps)


def rotate_interrupted(root, pin, first, public, receivers, *, before_configuration):
    """Funded precommit exercise only. Keep ordinary handoff uninterrupted."""
    return rotate(root, pin, first, public, receivers, before_configuration=before_configuration,
                  interrupt=True)


def rotate(root, pin, first, public, receivers, *, before_configuration, interrupt=False):
    """Rotate while stopped, after signing the H2 reading and before H2 preflight."""
    parent = first["checkpoint"]
    context = Context(pin, 2, parent)
    before = configuration(root / "v0")
    check(preflight._configuration_digest(before) == before_configuration,
          "different original validator configuration")
    check(all(configuration(root / role) == before for role in VOTERS), "different initial trust")
    check(regular(root / "exchange/backup.pem") == before[LEAF], "wrong approved old backup")
    old = Route(root / "issuer", context)
    check(old.domain == DOMAIN_V2, "expected two approved relays")
    for role in ROLES:
        route = Route(root / role, context)
        check(route.ids == old.ids and route.endpoints == old.endpoints and
              regular(route.public, 32) == before["trust/issuer.pub"], "inconsistent original route")
    queues = _queues(root, Context(pin, 1, "genesis"))
    fixed = _fixed(root)
    refs = observation.submission_refs(root / "issuer/registry/observation.pub", context, public)

    # Generate the replacement in a fresh private home. The exchange is public
    # only. Reuse provisioning's key-pair, address and conflict checks.
    next_home, exchange = root / "next-backup", root / "next-exchange"
    init(next_home, "backup", exchange, 1)
    for name in ("route.json", "issuer.pub", *(f"{role}.pem" for role in ROUTED)):
        store(exchange / name, before[f"trust/{name}"], immutable=True)
    install(next_home, "backup", exchange)
    approved = regular(exchange / "backup.pem")
    check(fingerprint(approved.decode()) != old.ids["backup"].hex(), "backup leaf did not change")
    print("Backup leaf pins at provisioning:", old.ids["backup"].hex(), "->",
          fingerprint(approved.decode()), flush=True)
    # Exercise the original credentials before removing them. Both challenge
    # envelopes have their own short window, separate from normal publication.
    now = int(time())
    previous = old.issue(RECIPIENT, refs, 120, now=now)
    listener = receivers[f"v{RECIPIENT}"]
    keys = root / "backup/tls"
    _exchange(Route(root / f"v{RECIPIENT}", context), listener, keys, previous)
    retired = root / "backup/retired-tls"
    check(not os.path.lexists(retired), "prior rotation already present")
    (root / "backup/tls").rename(retired)
    (next_home / "tls").rename(root / "backup/tls")
    # A restarted controller must be able to reconstruct this check from its
    # own files and a digest retained separately by the operator.
    import backup_install
    approval = backup_install.approve(root, pin, parent, before_configuration,
                                      old.ids["backup"].hex(), fingerprint(approved.decode()))
    print("Stopped backup installation approval:", approval, flush=True)
    installation = None
    if interrupt:
        installation = _interrupted_install(root, approval, before, approved)
    else:
        backup_install.resume(root, approval)
    after = dict(before, **{LEAF: approved})
    check(all(configuration(root / role) == after for role in VOTERS), "unexpected configuration change")
    issuer = Route(root / "issuer", context)
    for role in ROLES:
        route = Route(root / role, context)
        route.require_role(role)
        check(route.ids == issuer.ids and route.endpoints == issuer.endpoints, "incomplete route update")

    # Same signer, height, parent, recipient, objects and time. Only the V2
    # route digest and resulting signature may differ between these probes.
    current = issuer.issue(RECIPIENT, refs, 120, now=now)
    receiver = Route(root / f"v{RECIPIENT}", context)
    _exchange(receiver, listener, keys, previous, "path")
    _exchange(receiver, listener, retired, current, "leaf")
    _exchange(receiver, listener, keys, current)
    check(_fixed(root) == fixed, "rotation changed the ledger or signer")
    for role, names in queues.items():
        folder = root / role / "queue"
        check({p.name: _mark(p) for p in folder.iterdir()} == names, "probe changed a payment queue")
    print("Replaced the backup leaf. Refused the prior H2 path and client, accepted the new pair.",
          flush=True)
    return Handoff(pin, parent, before, after, queues, previous, current,
                   approval if interrupt else None, installation)
