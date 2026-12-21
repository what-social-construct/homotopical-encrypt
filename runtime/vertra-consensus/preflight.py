"""Offline checks for one stopped Vertra validator. Run from lean/ under lake env.

Host names, failure domains and clock uncertainty are operator declarations.
Different filesystem device IDs alone cannot establish independent hardware.
No network probes, votes, key generation or ledger operations are performed.
"""

import argparse
from contextlib import contextmanager
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import ssl
import stat
import subprocess
import sys
import time

from dispatch import check, crypt, digest, unique_fields
from network import parse_endpoint, validate_endpoint
from provision import MIRRORS, ROUTED, VOTERS, dual_route, regular

SCHEMA = "vertra-preflight-v1"
MAX_REPORT = 2048
LABELS = ("host", "failure_domain", "guard_domain")
DIGESTS = ("committee", "signing_key_sha256", "tls_sha256", "configuration_sha256")
FIELDS = {"schema", "id", *LABELS, *DIGESTS, "clock_uncertainty_ms", "checked_at_ms",
          "guard_distinct_device", "signer_height", "peer", "intake"}


def validate_report(report):
    """Validate the complete public wire shape. This does not authenticate the reporter."""
    check(type(report) is dict and report.keys() == FIELDS, "wrong preflight fields")
    check(report["schema"] == SCHEMA, "wrong preflight schema")
    for field in LABELS:
        label = report[field]
        check(type(label) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}", label),
              "expected a short public operator label")
    for field in DIGESTS:
        digest(report[field])
    for field, minimum, maximum in [("id", 0, 3), ("clock_uncertainty_ms", 0, 86_400_000),
                                    ("checked_at_ms", 1, 2**63 - 1), ("signer_height", 0, 2**64 - 1)]:
        value = report[field]
        check(type(value) is int and minimum <= value <= maximum, f"invalid {field}")
    check(type(report["guard_distinct_device"]) is bool, "invalid guard device flag")
    for field in ("intake", "peer"):
        parse_endpoint(report[field], allow_remote=True)
    check(report["intake"] != report["peer"], "duplicate validator endpoint")
    check(len(json.dumps(report)) <= MAX_REPORT, "oversized preflight report")
    return report


def _shared(home):
    """Only frozen, public configuration shared by all four validators."""
    names = ["registry/vk.bin", "trust/issuer.pub", "trust/route.json", "trust/peers.json",
             "trust/mirrors.json", *(f"trust/{r}.pem" for r in ROUTED)]
    for i in range(4):
        names.extend([f"registry/{i}.pub", f"registry/{i}.pop"])
    files = {name: regular(home / name) for name in names}
    dual = dual_route(json.loads(files["trust/route.json"], object_pairs_hook=unique_fields))
    if dual:
        files["trust/backup.pem"] = regular(home / "trust/backup.pem")
    if dual or os.path.lexists(home / "registry/observation.pub"):
        files["registry/observation.pub"] = regular(home / "registry/observation.pub", 32)
    mirrors = json.loads(files["trust/mirrors.json"], object_pairs_hook=unique_fields)
    check(type(mirrors) is list and 1 <= len(mirrors) <= len(MIRRORS), "invalid mirrors")
    for role in MIRRORS[:len(mirrors)]:
        name = f"trust/{role}.pem"
        files[name] = regular(home / name)
    return files


def _configuration_digest(files):
    result = sha256(b"VERTRA_PREFLIGHT_CONFIGURATION_V1")
    for name, data in sorted(files.items()):
        result.update(len(name).to_bytes(2, "big") + name.encode("ascii"))
        result.update(len(data).to_bytes(4, "big") + data)
    return result.hexdigest()


def configuration_digest(home):
    return _configuration_digest(_shared(Path(home)))


def _endpoints(files, role, i, remote):
    def config(name):
        return json.loads(files[f"trust/{name}.json"], object_pairs_hook=unique_fields)

    routes, rows = config("route"), config("peers")
    dual_route(routes)
    check(len(files["trust/peers.json"]) <= 1024 and type(rows) is list and len(rows) == 4
          and all(type(p) is dict and set(p) == {"host", "port"} for p in rows), "invalid peers")
    peers = [validate_endpoint(p["host"], p["port"], allow_remote=remote) for p in rows]
    endpoints = peers + [parse_endpoint(x, allow_remote=remote)
                         for x in [*routes.values(), *config("mirrors")]]
    check(len(set(endpoints)) == len(endpoints), "duplicate service endpoint")
    return routes[role], f"{peers[i][0]}:{peers[i][1]}"


def _identity(home, role, files):
    tls = home / "tls"
    check(regular(home / "role") == role.encode(), "wrong validator role")
    own = regular(tls / "tls.pem")
    check(own == files[f"trust/{role}.pem"], "wrong local certificate")
    regular(tls / "tls.key")
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.load_cert_chain(tls / "tls.pem", tls / "tls.key", password=b"")
    identities = set()
    for name, data in files.items():
        if not name.endswith(".pem"):
            continue
        pem = data.decode("ascii")
        der = ssl.PEM_cert_to_DER_cert(pem)
        check(ssl.DER_cert_to_PEM_cert(der).strip() == pem.strip(), "invalid certificate")
        ctx.load_verify_locations(cadata=pem)
        check(der not in identities, "duplicate certificate")
        identities.add(der)
        dates = subprocess.run(["openssl", "x509", "-noout", "-dates"], input=data,
                               capture_output=True, check=True, timeout=5).stdout
        bounds = dict(row.split("=", 1) for row in dates.decode("ascii").splitlines())
        check(ssl.cert_time_to_seconds(bounds["notBefore"]) <= time.time()
              < ssl.cert_time_to_seconds(bounds["notAfter"]), "certificate outside validity period")
    return sha256(ssl.PEM_cert_to_DER_cert(own.decode("ascii"))).hexdigest()


def _committee(home, files, committee, i, worker):
    registry = home / "registry"
    keys = [files[f"registry/{n}.pub"] for n in range(4)]
    check(len(set(keys + [files["trust/issuer.pub"]])) == 5
          and all(len(k) == 32 for k in [*keys, files["trust/issuer.pub"]]), "invalid roster")
    if "registry/observation.pub" in files:
        check(files["registry/observation.pub"] not in [*keys, files["trust/issuer.pub"]],
              "observation source must use a separate signing key")
    check(all(len(files[f"registry/{n}.pop"]) == 64 for n in range(4)), "invalid enrollment proof")
    if worker is None:
        command = ["lean", "--run", Path(__file__).with_name("Vertra.lean"), "pin", registry]
        pin = subprocess.run(command, capture_output=True, check=True, timeout=180).stdout.decode().strip()
    else:
        pin = worker.command("pin", registry)
    check(pin == committee, "committee pin mismatch")
    seed = home / "node" / "seed"
    regular(seed, 32)
    challenge = b"VERTRA_PREFLIGHT_SIGNER_V1" + digest(committee) + bytes([i])
    crypt("verify", registry / f"{i}.pub", challenge, crypt("sign", seed, challenge))
    return keys


def _signer_height(node, guard, committee, i, keys):
    image, token = node / "series.state", guard / "series.guard"
    check(not os.path.lexists(node / "round.state"), "incompatible single-height signer")
    if not os.path.lexists(image):
        markers = ("round.lock", "roster", "candidate-1.target", "candidate-2.target")
        check(not os.path.lexists(token) and not os.path.lexists(guard / "series.lock")
              and not any(os.path.lexists(node / p) for p in markers)
              and not any(p.name.startswith(("decision-", "valid-", "lock-", "switch-"))
                          for p in node.iterdir()),
              "missing active signer state")
        return 0
    # series-status can finish a prepared update or create absent lock files.
    # Only invoke it on a stopped signer with both locks and a committed token.
    regular(token, 64)
    for path in (image, token, node / "round.lock", guard / "series.lock"):
        info = path.lstat()
        check(stat.S_ISREG(info.st_mode) and info.st_nlink == 1
              and info.st_dev == path.parent.stat().st_dev, "invalid persistent signer file")
    roster = node / "roster"
    check(regular(roster, 128) == b"".join(keys), "wrong signer roster")
    targets = [node / f"candidate-{n}.target" for n in (1, 2)]
    for target in targets:
        check(len(regular(target)) <= 4096, "oversized admitted target")
    args = [os.environ.get("VERTRA_KEYS", "hcp-relay-keys"), "series-status", node, guard,
            committee, roster, *targets]
    result = subprocess.run(args, capture_output=True, check=True, timeout=15)
    status = json.loads(result.stdout, object_pairs_hook=unique_fields)
    check(type(status["id"]) is int and status["id"] == i and type(status["height"]) is int
          and status["height"] >= 1, "wrong series signer")
    return status["height"]


@contextmanager
def _offline(home):
    path = home / "station.lock"
    if not os.path.lexists(path):
        yield
        return
    check(stat.S_ISREG(path.lstat().st_mode), "invalid station lock")
    with path.open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def inspect(home, committee, validator_id, guard, *, host, failure_domain, guard_domain,
            clock_uncertainty_ms, allow_remote=False, require_distinct_device=False, worker=None):
    """Read trusted local inputs. Pass an existing Validator worker to reuse its Lean process."""
    stage = "validator configuration"
    try:
        home, guard = Path(home), Path(guard)
        node = home / "node"
        digest(committee)
        check(type(validator_id) is int and validator_id in range(4), "invalid validator ID")
        role = VOTERS[validator_id]
        for directory in (home, home / "trust", home / "registry", home / "tls", node, guard):
            check(stat.S_ISDIR(directory.lstat().st_mode), "expected a real directory")
        with _offline(home):
            stage = "guard placement"
            a, b = node.resolve(strict=True), guard.resolve(strict=True)
            check(not a.samefile(b) and a not in b.parents and b not in a.parents, "overlapping stores")
            distinct = a.stat().st_dev != b.stat().st_dev
            if require_distinct_device:
                check(distinct and failure_domain != guard_domain, "distinct guard required")
            if allow_remote and not distinct:
                check(failure_domain == guard_domain, "same device with different declared domains")
            stage = "approved service endpoints"
            files = _shared(home)
            intake, peer = _endpoints(files, role, validator_id, allow_remote)
            stage = "TLS identity"
            tls = _identity(home, role, files)
            stage = "committee and validator key"
            keys = _committee(home, files, committee, validator_id, worker)
            stage = "signer state and rollback guard"
            height = _signer_height(node, guard, committee, validator_id, keys)
            stage = "public report"
            return validate_report(dict(schema=SCHEMA, id=validator_id, committee=committee, host=host,
                failure_domain=failure_domain, guard_domain=guard_domain, guard_distinct_device=distinct,
                clock_uncertainty_ms=clock_uncertainty_ms, checked_at_ms=time.time_ns() // 1_000_000,
                signer_height=height, signing_key_sha256=sha256(keys[validator_id]).hexdigest(),
                tls_sha256=tls, configuration_sha256=_configuration_digest(files), intake=intake, peer=peer))
    except Exception:
        # Helper errors can include local file names and command arguments.
        raise ValueError(f"preflight failed during {stage}") from None


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("home", type=Path)
    parser.add_argument("committee")
    parser.add_argument("validator_id", type=int, choices=range(4))
    parser.add_argument("guard", type=Path)
    for field in LABELS:
        parser.add_argument("--" + field.replace("_", "-"), required=True)
    parser.add_argument("--clock-uncertainty-ms", required=True, type=int)
    parser.add_argument("--allow-remote", action="store_true")
    parser.add_argument("--require-distinct-device", action="store_true",
                        help="require different filesystem device IDs and different declared domains")
    try:
        report = inspect(**vars(parser.parse_args()))
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
