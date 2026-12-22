"""Check the public evidence for a local backup-leaf change, without a listener.

Provide both approved DER fingerprints in order and the independently
retained original validator configuration digest. The signatures,
route bindings and attempt records are checked again. The live TLS outcomes are
local operator observations, not independently authenticated network transcripts.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path

from dispatch import (Context, DOMAIN_V2, EPOCH, FIELDS, HEADER, MAX_ATTEMPTS, Route, SIZE,
                      check, crypt, digest, store)
from measure import decode, number
import observation
import preflight
from provision import VOTERS, regular
from rotation import EXIT_INSTALL, LEAF, RECIPIENT, ROLES, configuration
import backup_install


def directory(path):
    check(path.is_dir() and not path.is_symlink(), "expected a real evidence directory")
    return path


def _layout(path, allowed):
    """No extra snapshots, links or files outside the public allow-list."""
    expected = {name.split("/", 1)[0] for name in allowed}
    for entry in directory(path).iterdir():
        check(entry.name in expected and not entry.is_symlink(), "unexpected rotation evidence")
        expected.remove(entry.name)
        if entry.name not in allowed:
            _layout(entry, {s.split("/", 1)[1] for s in allowed if s.startswith(entry.name + "/")})
    check(not expected, "missing rotation evidence")


def _at_issue(route, data, i):
    check(len(data) == SIZE and route.domain == DOMAIN_V2, "expected a signed V2 submission")
    issued = HEADER.unpack_from(data, len(DOMAIN_V2))[3]
    return route.verify(data, i, now=issued)


def _reading(folder, context, refs):
    # Only the public signed reading is needed. It already binds all three
    # object digests, so no ciphertext, owner input or proof file is exported.
    raw = regular(folder / "reading", observation.SIZE)
    parent = digest(context.parent) if context.height == 2 else bytes(32)
    header = observation.HEADER.pack(EPOCH, context.height, digest(context.committee), parent)
    objects = b"".join(refs[key] for key, _ in observation.OBJECTS)
    expected = observation.DOMAIN + observation.PROFILE + header + objects + observation.TICKS.pack(100)
    check(raw[:-64] == expected and sha256(raw).digest() == refs["ticks"], "wrong signed reading")
    crypt("verify", folder / "registry/observation.pub", expected, raw[-64:])


def _payment(root, folder, context, checkpoint):
    height = context.height
    public = configuration(folder)
    config = preflight._configuration_digest(public)
    route = Route(folder, context)
    report = decode(regular(root / f"delivery-{height}.json"))
    check(number(report["height"]) == height and report["committee"] == context.committee and
          report["parent"] == context.parent and report["checkpoint"] == checkpoint and
          number(report["attempt_limit"]) == MAX_ATTEMPTS and len(report["recipients"]) == 4,
          "wrong rotation delivery")
    names = set(public) | {"reading"}
    refs = None
    for i, role in enumerate(VOTERS):
        station = directory(root / role)
        row = preflight.validate_report(decode(regular(station / f"preflight-{height}.json")))
        intake, peer = preflight._endpoints(public, role, i, False)
        check(row["id"] == i and row["committee"] == context.committee and
              row["configuration_sha256"] == config and row["signer_height"] == height - 1 and
              row["intake"] == intake and row["peer"] == peer and row["tls_sha256"] == route.ids[role].hex()
              and row["signing_key_sha256"] == sha256(public[f"registry/{i}.pub"]).hexdigest(),
              "rotation disagrees with validator preflight")
        name = f"{i}.payment"
        names.add(name)
        data = regular(folder / name, SIZE)
        payment = _at_issue(route, data, i)
        if refs is None:
            refs = payment.refs
        item = report["recipients"][i]
        check(payment.refs == refs and number(item["id"]) == i and
              item["submission_sha256"] == sha256(data).hexdigest() and
              set(item["attempts"]) == set(route.relays), "wrong signed submission or recipient")
        for relay in route.relays:
            count = number(item["attempts"][relay])
            expected = (int(i == 1 or (i == 0 and height == 1)) if relay == "relay" else
                        1 + int(i == 1) + int(i == RECIPIENT and height == 2))
            check(count == expected and count <= MAX_ATTEMPTS, "wrong relay attempt count")
            if count:
                name = f"{relay}-{i}.attempts"
                names.add(name)
                scope = sha256(b"VERTRA_FORWARD_V2" + route.prefix(i, 0, 0) + route.ids[relay]
                               + b"".join(refs[k] for k in FIELDS)).digest()
                check(regular(folder / name) == scope + sha256(data).digest() * count,
                      "attempt log differs from signed submission")
    _layout(folder, names)
    _reading(folder, context, refs)
    check(report["observation_sha256"] == refs["ticks"].hex(), "wrong delivered reading")
    return public, config, refs


def _verify(root, committee, first_checkpoint, second_checkpoint, before_backup, after_backup,
            before_configuration):
    check(digest(first_checkpoint) != digest(second_checkpoint), "expected two different checkpoints")
    check(digest(before_backup) != digest(after_backup), "expected a new backup leaf")
    folder = directory(directory(root) / "rotation")
    check({p.name for p in folder.iterdir()} == {"before", "after", "old.payment", "new.payment"},
          "wrong rotation evidence set")
    first, second = Context(committee, 1, "genesis"), Context(committee, 2, first_checkpoint)
    old, a, _ = _payment(root, folder / "before", first, first_checkpoint)
    new, b, refs = _payment(root, folder / "after", second, second_checkpoint)
    check(digest(a) == digest(before_configuration), "original configuration approval mismatch")
    check(a != b and old.keys() == new.keys() and {k for k in old if old[k] != new[k]} == {LEAF},
          "only the backup leaf may change")
    previous, current = (Route(folder / name, second) for name in ("before", "after"))
    check(previous.ids["backup"].hex() == before_backup and current.ids["backup"].hex() == after_backup,
          "backup approval mismatch")
    prior, fresh = (regular(folder / name, SIZE) for name in ("old.payment", "new.payment"))
    legacy = _at_issue(previous, prior, RECIPIENT)
    approved = _at_issue(current, fresh, RECIPIENT)
    check(legacy == approved and approved.refs == refs and approved.expires - approved.issued == 120,
          "handoff probes differ in payment, recipient or validity window")
    check(previous.path(RECIPIENT) != current.path(RECIPIENT), "unchanged signed route")
    try:
        current.verify(prior, RECIPIENT, now=legacy.issued)
    except ValueError as error:
        check(str(error) == "wrong operation, path or checkpoint context", "unexpected refusal")
    else:
        raise ValueError("old route was still authorized")
    return dict(schema="vertra-rotation-v1", committee=committee, first_checkpoint=first_checkpoint,
                second_checkpoint=second_checkpoint, before_configuration=a, after_configuration=b,
                before_backup=before_backup, after_backup=after_backup, recipient=RECIPIENT,
                before_probe=sha256(prior).hexdigest(), after_probe=sha256(fresh).hexdigest(),
                old_route_rejected=True, retired_client_rejected=True, prior_client_accepted=True,
                new_client_accepted=True, prior_records_unchanged=True)


def _installation(root, result, approval_sha256):
    """Reconcile four observed exits with the pinned grant and the two real configurations."""
    path = root / "installation.json"
    if approval_sha256 is None:
        check(not os.path.lexists(path) and not os.path.lexists(root / backup_install.FILE),
              "interrupted installation requires an independent approval pin")
        return result
    grant = backup_install.read_approval(root, approval_sha256)
    check(grant["checkpoint"] == result["first_checkpoint"] and
          all(grant[name] == result[name] for name in
              ("committee", "before_configuration", "after_configuration", "before_backup", "after_backup")),
          "installation approval differs from the checked rotation")
    raw = regular(path)
    rows = decode(raw)["controllers"]
    check(type(rows) is list and len(rows) == 4, "expected four installer observations")
    pids = [number(row["pid"]) for row in rows]
    check(len(set(pids)) == 4 and all(0 < pid < 2**32 for pid in pids), "wrong controller identities")
    expected = []
    for pid, (start, end, code) in zip(pids, ((0, 4, EXIT_INSTALL), (4, 5, EXIT_INSTALL),
                                              (5, 7, 0), (7, 7, 0))):
        configs = [grant["after_configuration" if voter in ROLES[:end] else "before_configuration"]
                   for voter in VOTERS]
        expected.append(dict(pid=pid, exit_code=code, installed=list(ROLES[start:end]),
                             configurations=configs, boundary_sha256=grant["boundary_sha256"]))
    evidence = dict(schema="vertra-installation-v1", approval_sha256=approval_sha256, controllers=expected)
    check(raw == backup_install._encode(evidence), "incorrect installer order, exit or stopped state")
    return dict(result, approval_sha256=approval_sha256, installation=evidence)


def analyze(root, committee, first_checkpoint, second_checkpoint, before_backup, after_backup,
            before_configuration, approval_sha256=None):
    result = _verify(root, committee, first_checkpoint, second_checkpoint, before_backup, after_backup,
                     before_configuration)
    result = _installation(root, result, approval_sha256)
    stored = decode(regular(root / "rotation.json"))
    check(json.dumps(stored, sort_keys=True) == json.dumps(result, sort_keys=True), "wrong rotation report")
    return result


def save(change, root, output, checkpoint):
    """Copy only bounded public configuration, envelopes, readings and attempt logs."""
    folder = directory(output) / "rotation"
    folder.mkdir(mode=0o700)
    issuer = directory(root / "offline-issuer")
    for name, files, context in (
            ("before", change.before, Context(change.committee, 1, "genesis")),
            ("after", change.after, Context(change.committee, 2, change.parent))):
        dest = folder / name
        for key, value in files.items():
            store(dest / key, value, immutable=True)
        inputs = directory(issuer / f"public-{context.height}")
        store(dest / "reading", regular(inputs / "ticks", observation.SIZE), immutable=True)
        route = Route(dest, context)
        for i in range(4):
            path = route.queued(i).name
            data = regular(directory(issuer / "queue") / path, SIZE)
            store(dest / f"{i}.payment", data, immutable=True)
            for role in (*route.relays, f"v{i}"):
                source = directory(directory(root / f"offline-{role}") / "queue") / path
                check(regular(source, SIZE) == data, "inconsistent original envelopes")
                attempts = source.with_suffix(".attempts")
                if role in route.relays and os.path.lexists(attempts):
                    store(dest / f"{role}-{i}.attempts", regular(attempts), immutable=True)
    for name, data in (("old", change.old), ("new", change.new)):
        store(folder / f"{name}.payment", data, immutable=True)
    row = _verify(output, change.committee, change.parent, checkpoint, change.before_backup,
                  change.after_backup, change.before_configuration)
    if change.installation is not None:
        grant = backup_install.read_approval(root, change.approval_sha256)
        store(output / backup_install.FILE, backup_install._encode(grant), immutable=True)
        store(output / "installation.json", backup_install._encode(change.installation), immutable=True)
    row = _installation(output, row, change.approval_sha256)
    store(output / "rotation.json", (json.dumps(row, indent=2) + "\n").encode(), immutable=True)
    return row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("root", type=Path)
    for name in ("committee", "first_checkpoint", "second_checkpoint", "before_backup", "after_backup",
                 "before_configuration"):
        parser.add_argument(name)
    parser.add_argument("approval_sha256", nargs="?", help="required for the interrupted installation")
    try:
        print(json.dumps(analyze(**vars(parser.parse_args())), indent=2))
    except (OSError, KeyError, IndexError, ValueError, TypeError) as error:
        parser.error(str(error) or "incomplete rotation evidence")
