"""Approve or resume the stopped, local V2 backup installation after key staging.

Keep the printed digest outside ROOT. No mutable progress file is used. The
ordered prefix of updated leaves is the only supported intermediate state.
The earlier ledger, signer and queue records must already have been checked.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import ssl

from dispatch import Context, check, digest, store, unique_fields
from network import fingerprint
import preflight
from provision import VOTERS, regular
import rotation
from rotation import LEAF, ROLES, directory


FILE = "backup-install.json"
SCHEMA = "vertra-backup-install-v1"
PINS = ("committee", "checkpoint", "before_configuration", "before_backup", "after_backup")


def _encode(row):
    return (json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def _credentials(folder, pem):
    """Require both the expected public certificate and its local private key."""
    check(regular(directory(folder) / "tls.pem") == pem, "wrong staged certificate")
    regular(folder / "tls.key")
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    context.load_cert_chain(folder / "tls.pem", folder / "tls.key", password=b"")


def _configuration(root, pins):
    for name in PINS:
        digest(pins[name])
    old = regular(directory(root / "exchange") / "backup.pem")
    new = regular(directory(root / "next-exchange") / "backup.pem")
    # v0 itself may already have switched. Its mutable leaf never supplies
    # either trust anchor, including when all seven replacements have landed.
    before = rotation.configuration(root / "v0")
    before[LEAF] = old
    check(preflight._configuration_digest(before) == pins["before_configuration"],
          "original configuration approval mismatch")
    check(fingerprint(old.decode("ascii")) == pins["before_backup"] and
          fingerprint(new.decode("ascii")) == pins["after_backup"] and
          all(fingerprint(data.decode("ascii")) != pins["after_backup"]
              for name, data in before.items() if name.endswith(".pem")), "wrong backup approval")
    return before, new


def _boundary(root, committee, checkpoint):
    """Commit to fixed local bytes and file identities without publishing them."""
    marks = {}
    for i, role in enumerate(VOTERS):
        home = directory(root / role)
        ledger = directory(home / "store")
        directory(directory(home / "node") / "decision-1")
        directory(root / f"guard-{i}")
        objects = directory(ledger / "objects")
        history = regular(ledger / "public-history", 32).hex()
        receipt = home / "receipt-1.json"
        row = json.loads(regular(receipt), object_pairs_hook=unique_fields)
        slot = regular(home / "node/decision-1/slot", 1)
        check(slot in (b"1", b"2") and type(row["id"]) is int and row["id"] == i
              and row["committee"] == committee and row["parent"] == "genesis"
              and row["result"]["height"] == "1" and row["result"]["live"] == slot.decode()
              and row["result"]["history"] == history and row["result"]["checkpoint"] == checkpoint,
              "different stopped payment")
        marks[receipt] = rotation._mark(receipt)
        for address in (history, checkpoint):
            path = objects / address
            marks[path] = rotation._mark(path)
            check(marks[path][2].hex() == address, "different checked ledger object")
        pair = ledger / f"{history}.rounds"
        marks[pair] = rotation._mark(pair)
    marks.update(rotation._fixed(root))
    for role in ROLES:
        queue = directory(root / role / "queue")
        for index, path in enumerate(queue.iterdir()):
            check(index < 8 and re.fullmatch(r"[0-9a-f]{64}\.(payment|attempts)", path.name),
                  "unexpected queue record")
            marks[path] = rotation._mark(path)
    records = sorted((str(p.relative_to(root)), dev, inode, value.hex())
                     for p, (dev, inode, value) in marks.items())
    return sha256(b"VERTRA_STOPPED_H1_V1" + _encode(records)).hexdigest()


def _record(root, pins, before, new):
    _credentials(root / "backup/retired-tls", before[LEAF])
    for role in ROLES:
        pem = new if role == "backup" else before[f"trust/{role}.pem"]
        _credentials(root / role / "tls", pem)
    return dict(schema=SCHEMA, **pins,
                after_configuration=preflight._configuration_digest({**before, LEAF: new}),
                boundary_sha256=_boundary(root, pins["committee"], pins["checkpoint"]))


def approve(root, committee, checkpoint, before_configuration, before_backup, after_backup):
    """Freeze an independently approved operation before changing any public pin."""
    pins = dict(committee=committee, checkpoint=checkpoint, before_configuration=before_configuration,
                before_backup=before_backup, after_backup=after_backup)
    with rotation.stopped(root):
        before, new = _configuration(root, pins)
        check(rotation.pending_backup(root, before, new) == ROLES, "already started installing backup")
        # Historical checks at issuance are not permission to deliver again.
        rotation._queues(root, Context(committee, 1, "genesis"), staged=True)
        raw = _encode(_record(root, pins, before, new))
        check(len(raw) <= 1024, "oversized backup approval")
        if not os.path.lexists(root / FILE):
            store(root / FILE, raw, immutable=True)
        check(regular(root / FILE) == raw, "different saved backup approval")
    return sha256(raw).hexdigest()


def read_approval(root, approval_sha256):
    """Validate the same bounded public bytes during installation and offline audit."""
    raw = regular(directory(root) / FILE)
    check(len(raw) <= 1024 and sha256(raw).digest() == digest(approval_sha256),
          "backup approval digest mismatch")
    row = json.loads(raw, object_pairs_hook=unique_fields)
    check(type(row) is dict and row.keys() == {*PINS, "schema", "after_configuration", "boundary_sha256"}
          and row["schema"] == SCHEMA and raw == _encode(row), "invalid backup approval")
    for name in (*PINS, "after_configuration", "boundary_sha256"):
        digest(row[name])
    return row


def resume(root, approval_sha256):
    """Restart with no controller memory, staging handles or new authorization."""
    row = read_approval(root, approval_sha256)
    pins = {k: row[k] for k in PINS}
    before, new = _configuration(root, pins)

    def verify():
        check(read_approval(root, approval_sha256) == row and _configuration(root, pins) == (before, new)
              and _record(root, pins, before, new) == row, "approved stopped state changed")

    return rotation.install_backup(root, before, new, verify=verify)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_subparsers(dest="action", required=True)
    start = modes.add_parser("approve")
    start.add_argument("root", type=Path)
    for key in PINS:
        start.add_argument(key)
    finish = modes.add_parser("resume")
    finish.add_argument("root", type=Path)
    finish.add_argument("approval_sha256")
    args = vars(parser.parse_args())
    try:
        if args.pop("action") == "approve":
            print(approve(**args))
        else:
            print(json.dumps(dict(installed=resume(**args))))
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
