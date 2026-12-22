# Resume a stopped backup installation

This local exercise starts after the first checked payment and before
the second admission. Keep the issuer, both relays and all four stations
stopped. The original public exchange remains in `ROOT/exchange`. The
new leaf is in `ROOT/next-exchange/backup.pem`. The replacement key pair
must already be in `ROOT/backup/tls`, with the original pair retained in
`ROOT/backup/retired-tls`. All seven public trust directories must still
have the old leaf when approving the change.

Use the independently checked committee and first checkpoint, the
original shared preflight configuration digest, and the approved old
and new backup fingerprints. The fingerprints are SHA-256 over the
DER certificates. From the repository root, set `VERTRA_KEYS` to the
local Rust signature helper and run

```sh
installer=runtime/vertra-consensus/backup_install.py
python3 -B "$installer" approve "$ROOT" "$COMMITTEE" "$CHECKPOINT" \
  "$BEFORE_CONFIGURATION" "$BEFORE_BACKUP" "$AFTER_BACKUP"
```

Keep the printed SHA-256 digest separately under operator control.
The public approval `ROOT/backup-install.json` is at most 1,024 bytes.
It binds both configurations and leaves, the payment pins and a digest
of the stopped records and their file identities. Do not obtain the
expected digest by hashing an installation directory after a failure.

Start the installation or continue an interrupted one with the same
independently retained value.

```sh
python3 -B "$installer" resume "$ROOT" "$APPROVAL_SHA256"
```

The only permitted split follows the installation order `issuer`,
`relay`, `v0`, `v1`, `v2`, `v3`, `backup`. The command checks every
role, the staged key pairs, the original queues and attempt records,
and the stopped ledger and signer markers before replacing remaining
leaves. A completed retry reports an empty `installed` list. Rerun the
ordinary public preflight before restarting services. On refusal, keep
the services stopped and investigate against the original approval.

Run `python3 -B runtime/vertra-consensus/test_rotation.py -v` with
OpenSSL and the built Rust helper for the loopback regression. Two
controller processes exit after the fourth and fifth replacements.
The test uses real signed submissions and TLS, with opaque local ledger
markers. The funded `--handoff` exercise uses the same installer on the
checked ledger without forcing those interruptions.

## Check the funded installation record

In `sh scripts/check_vertra_consensus.sh --precommit --funded`, the
controller records the installation approval digest before any public
replacement. Retain it separately with the original configuration
digest, both approved leaf fingerprints, the committee and the two
ledger checkpoint pins. Supply the original approval as the last
argument when checking the saved public observations.

```sh
python3 -B runtime/vertra-consensus/rotation_report.py "$VERTRA_OBSERVATIONS" \
  "$COMMITTEE" "$FIRST_CHECKPOINT" "$SECOND_CHECKPOINT" \
  "$BEFORE_BACKUP" "$AFTER_BACKUP" "$BEFORE_CONFIGURATION" "$APPROVAL_SHA256"
```

The public `backup-install.json` must match the retained digest.
`installation.json` records the four controller processes. The first
exits after updating the issuer, primary relay, v0 and v1. The next
exits after updating v2. A third installs v3 and the backup. The last
repeats the same request and must leave every leaf untouched. The
verifier compares the exit codes, ordered changes and four validator
configuration digests at each stop against the approval and the two
public configurations in the rotation report. The original `--handoff`
report takes the same arguments through `BEFORE_CONFIGURATION`.

The offline check can authenticate the signed payment references and
compare the public approval with its independent pin. Process exits,
file identities, unchanged private records and TLS refusals are local
observations. The funded driver checks them while the stopped homes
are available.

These checks assume trusted local files at approval, cooperative stopped
writers and intact storage. They do not replay proofs or authorize a
payment. An earlier valid installation prefix restored in full can look
like an interruption. The exercise covers process exit during public
updates. It makes no guarantee for private key staging, machine failure,
coordinated rollback or simultaneous changes across hosts.
