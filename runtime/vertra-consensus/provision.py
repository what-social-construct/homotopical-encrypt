"""Create private Vertra role keys or install an independently approved public exchange.

The operator authenticates PUBLIC_DIR out of band. No command contacts another
host. Lean enrollment and committee pin verification are separate steps.
"""

import argparse
import fcntl
import json
import os
from pathlib import Path
import ssl
import stat
import subprocess

from dispatch import check, crypt, store, unique_fields
from network import parse_endpoint, validate_endpoint

VOTERS = tuple(f"v{i}" for i in range(4))
ROUTED = ("issuer", "relay", *VOTERS)
CLIENTS = (*VOTERS, "reader", "issuer")  # mirror client IDs, in order
MIRRORS = ("mirror-0", "mirror-1")
ROLES = (*ROUTED, "reader", *MIRRORS)
DUAL_ROLES = (*ROLES, "backup")


def dual_route(routes):
    """The approved endpoint set selects the profile, never the incoming packet."""
    check(type(routes) is dict and set(routes) in ({"relay", *VOTERS}, {"relay", "backup", *VOTERS}),
          "wrong route roles")
    return "backup" in routes


def regular(path, size=None):
    """Public exchange entries must be bounded regular files, never links or pipes."""
    def opener(name, flags):
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK)

    with open(path, "rb", opener=opener) as source:
        info = os.fstat(source.fileno())
        check(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, f"invalid file: {path}")
        data = source.read(8193)
    check(0 < len(data) <= 8192 and (size is None or len(data) == size), f"wrong size: {path}")
    return data


def signing_paths(home, role):
    if role in VOTERS:
        return home / "node" / "seed", home / "registry" / f"{role[1]}.pub"
    if role == "issuer":
        return home / "issuer.seed", home / "issuer.pub"
    return None


def init(home, role, public, days):
    check(days > 0, "expected a positive certificate lifetime in days")
    check(not os.path.lexists(home), "expected a new private home")
    pair = signing_paths(home, role)
    cert = public / f"{role}.pem"
    check(not os.path.lexists(cert) and not (pair and os.path.lexists(public / pair[1].name)),
          "public identity already exists")
    public.mkdir(parents=True, exist_ok=True, mode=0o700)
    home.mkdir(parents=True, mode=0o700)
    for name in ("tls", "trust"):
        (home / name).mkdir(mode=0o700)
    if role in CLIENTS:
        (home / "registry").mkdir(mode=0o700)
    if role in VOTERS:
        (home / "node").mkdir(mode=0o700)
    tls = home / "tls"
    subprocess.run(["openssl", "req", "-new", "-x509", "-nodes", "-newkey", "rsa:2048",
                    "-days", str(days), "-sha256", "-subj", f"/CN=vertra-{role}",
                    "-keyout", tls / "tls.key", "-out", tls / "tls.pem"],
                   check=True, stderr=subprocess.PIPE)
    (tls / "tls.key").chmod(0o600)
    if pair:
        subprocess.run([os.environ.get("VERTRA_KEYS", "hcp-relay-keys"), "keygen", *pair], check=True)
    store(home / "role", role.encode(), immutable=True)
    # Copy public bytes into new files. No exchange entry shares an inode with HOME.
    store(cert, regular(tls / "tls.pem"), immutable=True)
    if pair:
        store(public / pair[1].name, regular(pair[1], 32), immutable=True)


def install(home, role, public):
    check(regular(home / "role") == role.encode(), "wrong role for this home")
    trust, registry = home / "trust", home / "registry"
    folders = [home / "tls", trust]
    if role in CLIENTS:
        folders.append(registry)
    if role in VOTERS:
        folders.append(home / "node")
    for folder in folders:
        check(folder.is_dir() and not folder.is_symlink(), f"invalid local directory: {folder}")
    files = {}
    certs = set(CLIENTS if role in MIRRORS else ())
    addresses = set()

    def reserve(endpoints):
        for endpoint in endpoints:
            check(endpoint not in addresses, "duplicate service endpoint")
            addresses.add(endpoint)

    def config(name):
        data = regular(public / name)
        files[trust / name] = data
        return json.loads(data, object_pairs_hook=unique_fields)

    dual = False
    if role in ROUTED or role == "backup":
        certs.update(ROUTED)
        files[trust / "issuer.pub"] = regular(public / "issuer.pub", 32)
        routes = config("route.json")
        dual = dual_route(routes)
        check(dual or role != "backup", "backup relay is not approved")
        if dual:
            certs.add("backup")
        reserve(parse_endpoint(a, allow_remote=True) for a in routes.values())
    if role in VOTERS:
        rows = config("peers.json")
        check(isinstance(rows, list) and len(rows) == 4 and len(files[trust / "peers.json"]) <= 1024
              and all(isinstance(p, dict) and set(p) == {"host", "port"} for p in rows),
              "expected four validator endpoints")
        reserve(validate_endpoint(p["host"], p["port"]) for p in rows)
    if role in CLIENTS:
        mirrors = config("mirrors.json")
        check(isinstance(mirrors, list) and 1 <= len(mirrors) <= len(MIRRORS),
              "expected one or two distinct mirrors")
        reserve(parse_endpoint(a, allow_remote=True) for a in mirrors)
        certs.update(MIRRORS[:len(mirrors)])
        files[registry / "vk.bin"] = regular(public / "vk.bin")
        for i in range(4):
            files[registry / f"{i}.pub"] = regular(public / f"{i}.pub", 32)
            pop = f"{i}.pop"
            if os.path.lexists(public / pop):
                files[registry / pop] = regular(public / pop, 64)
        signers = {files[registry / f"{i}.pub"] for i in range(4)}
        check(len(signers) == 4, "duplicate validator signing key")
        if role in ROUTED:
            check(files[trust / "issuer.pub"] not in signers, "issuer must use a separate signing key")
        if dual or os.path.lexists(public / "observation.pub"):
            source = regular(public / "observation.pub", 32)
            check(source not in signers and source != files.get(trust / "issuer.pub"),
                  "observation source must use a separate signing key")
            files[registry / "observation.pub"] = source

    # The approved copy must agree with this role's locally generated keys.
    tls = home / "tls"
    own = regular(tls / "tls.pem")
    regular(tls / "tls.key")
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.load_cert_chain(tls / "tls.pem", tls / "tls.key", password=b"")
    identities = set()
    for peer in sorted(certs | {role}):
        data = regular(public / f"{peer}.pem")
        if peer == role:
            check(data == own, "wrong local TLS identity")
        pem = data.decode("ascii")
        der = ssl.PEM_cert_to_DER_cert(pem)
        check(ssl.DER_cert_to_PEM_cert(der).strip() == pem.strip(), "expected one public certificate")
        ctx.load_verify_locations(cadata=pem)
        check(der not in identities, "duplicate TLS identity")
        identities.add(der)
        if peer in certs:
            files[trust / f"{peer}.pem"] = data
    pair = signing_paths(home, role)
    if pair:
        seed, key = pair
        regular(seed, 32)
        approved = trust / "issuer.pub" if role == "issuer" else key
        check(regular(key, 32) == files[approved], "wrong local signing identity")
        challenge = b"VERTRA_PROVISION_V1" + role.encode()
        crypt("verify", key, challenge, crypt("sign", seed, challenge))

    # Check the entire allowlist before adding anything. Concurrent installs
    # serialize on the immutable local role file. Exact repeats keep their inodes.
    with (home / "role").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        missing = []
        for path, data in files.items():
            if os.path.lexists(path):
                check(regular(path) == data, f"conflicting installed file: {path}")
            else:
                missing.append((path, data))
        for path, data in missing:
            store(path, data, immutable=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="command", required=True)
    for cmd in ("init", "install"):
        action = actions.add_parser(cmd, allow_abbrev=False)
        action.add_argument("home", type=Path)
        action.add_argument("role", choices=DUAL_ROLES)
        action.add_argument("public", type=Path)
        if cmd == "init":
            action.add_argument("--days", type=int, default=1)
    args = parser.parse_args()
    try:
        home, public = args.home.resolve(), args.public.resolve()
        check(not args.home.is_symlink() and not args.public.is_symlink() and
              home != public and home not in public.parents and public not in home.parents,
              "expected separate private and public directories")
        if args.command == "init":
            init(home, args.role, public, args.days)
        else:
            install(home, args.role, public)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
