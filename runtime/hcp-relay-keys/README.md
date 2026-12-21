# Vertra relay keys and validator signing

This development helper signs and verifies exact bytes with Ed25519. The
[relay](../../lean/Protocol/Routing/LocalRelay.lean) uses it for advertisements
and handoffs. The [fixed-height validator](../vertra-validator/README.md)
uses a separate signing command that reserves a slot before issuing a vote.
The two-phase commands below maintain a validator's local lock across
processes. Use a separate seed for each role and each validator.

Run the following from this directory with Rust 1.89 or newer on a POSIX
filesystem that supports file locks, atomic replacement and directory sync.

```sh
cargo build --locked
cargo test --locked
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
```

## Two-phase signing across heights

```text
series-init NODE ID PIN_HEX ROSTER_FILE GUARD_DIR [CANDIDATE_DIR]
series-advance NODE GUARD_DIR PREVOTE_QC PRECOMMIT_QC CHOSEN_TARGET_FILE [CANDIDATE_DIR [EXPECTED_ID]]
series-vote NODE GUARD_DIR ROUND PHASE TARGET_FILE QC_OR_DASH NEW_SHARE
series-timeout NODE GUARD_DIR HEIGHT ROUND
series-status NODE GUARD_DIR [PIN_HEX ROSTER_FILE TARGET1 TARGET2]
series-check ROSTER_FILE PIN_HEX HEIGHT ROUND PHASE TARGET_FILE QC_FILE
```

Create a private node directory with a 32-byte `seed` and provision a
separate, durable guard directory for that validator. Keep the guard at
the same canonical path throughout the series. The two directories must
be disjoint. For independent rollback detection, arrange separate backup
and restore policies so a node rollback leaves the guard intact.

1. The trusted admission code verifies the registry, funding, owner proof
   and transition, then stages the two accepted targets in
   `candidate-1.target` and `candidate-2.target`. These names denote **slots**
   and can refer to different resource IDs at later heights. Supply a private
   staging directory as `CANDIDATE_DIR` or use the default `NODE`. The signer
   reads these files only when admitting a candidate pair.
2. Initialize at height 1. The signer checks that its seed matches the
   registered key at `ID` (0–3). It pins the raw roster, committee digest and
   both canonical targets. The two candidates must differ and share a parent
   block digest and before-state root. Each target must encode epoch 1, the
   requested height, eight proposal digests and a Valid judgment.
3. Submit a `prevote` or `precommit` for one exact, admitted target. Use
   `-` for an ordinary prevote. A precommit requires a prevote quorum for
   the same target and outer round. Each precommit replaces the lock.
   Prevotes for a different locked value require a prevote certificate for
   the proposed value from a round strictly between the lock and the
   current round. A justified prevote alone leaves the previous lock intact.
4. A timeout closes the requested round, including any skipped earlier
   rounds, and preserves the lock. Under the same lock the signer checks
   the supplied height, rejecting a delayed timeout from an old peer. Signing cannot
   move backwards or issue conflicting votes for one round and phase.
   Retry the latest vote with its required evidence and a new output file
   if publication failed. Closed or superseded steps stay closed.
5. To advance, provide the exact chosen target from the prior pair and
   both verified quorums for it at one outer round. The Lean caller also
   supplies the expected signer ID with the staged pair. Each child must have
   the next height, the chosen block digest as its parent, and the chosen
   after-state root as its before-state root. Only a successful advance
   starts a fresh round state with no lock. Retrying initialization at
   height 1 or the most recent advance with the same inputs never resets
   a vote, lock or timeout. Re-publish the staged public candidate files
   after success if a prior attempt stopped before that step.

Only `series-status` writes to standard output. It verifies the guard
and signed local state on every call. The optional four arguments also
compare the configured committee digest, raw roster and both ordered
candidate files with that state. For example, after closing round 8 with
a lock on the first candidate at height 1, the reply can be

```json
{"id":1,"height":1,"round":8,"step":"closed","candidate":null,"locked_round":8,"locked_candidate":1}
```

The step is `idle`, `prevote`, `precommit` or `closed`. An idle round is
`null`. The latest candidate is 1 or 2 on a vote and `null` otherwise.
Both lock fields are `null` until a precommit.

## Wire and verification boundary

The roster consists of four distinct 32-byte public keys in ID order, with
unit weight. The caller supplies the 64-character lowercase committee pin
after checking that this roster belongs to that profile. The signer checks
an exact match with the pin in each target. It cannot recompute the
profile-bound digest from the raw keys alone. The same trust requirement
applies to the standalone `series-check` and `round-check` commands.

A target is the complete [canonical vote encoding](../../lean/Protocol/Evidence/TransferCodec.lean)
up to 4,096 bytes. Its original proposal round and phase stay unchanged.
Heights are positive unsigned 64-bit values encoded as minimal base-256
little-endian natural-number frames. The [outer ballot](../../lean/Protocol/Consensus/RoundBallot.lean)
is the ASCII domain `VERTRA_ROUND_V1`, followed by an unsigned 64-bit
big-endian round, one phase byte (0 for prevote or 1 for precommit), and
the exact target. A share contains the signer ID byte and 64 signature
bytes. A certificate starts with `VERTRA_QC_V1`, the same round and phase,
then three or four shares in strictly increasing ID order. Verification
checks every signature against the supplied target.

## Persistence and failure model

Cooperating processes lock stable files while reading, updating and
publishing votes. The state includes the exact candidates, the previous
chosen target, the latest step and the active lock. Ed25519 authenticates
the snapshot under the local seed, including the guard's canonical path.
The generic signer rejects the reserved ballot and state domains.

Each update uses same-directory temporary files, file sync, atomic
replacement and directory sync in this order.

1. Write a signed intent to `GUARD_DIR/series.guard` naming the prior
   snapshot's signature and the complete proposed signed snapshot.
2. Replace `NODE/series.state` with the new snapshot.
3. Replace the guard intent with the new snapshot's 64-byte signature.
   Only then may the signer issue a ballot.

On restart, a committed guard must match the authenticated node snapshot.
A signed pending intent can finish only if the node holds that exact
predecessor or successor. First initialization alone permits an absent
predecessor. Loss or rollback of one committed file fails closed. Never
reset the other copy to bypass a mismatch. Restoring **both** stores to
an older consistent pair, copying a seed into a second signer, or bypassing
the trusted admission code can violate the safety premise. The tests
simulate interrupted writes and independent file rollback. They do not
establish power-loss guarantees for a particular disk or filesystem.

## Earlier interfaces

```text
keygen NEW_SECRET NEW_PUBLIC
sign SECRET MESSAGE_FILE NEW_SIGNATURE
verify PUBLIC_FILE MESSAGE_FILE SIGNATURE_FILE
vote SECRET PUBLIC_FILE MESSAGE_FILE JOURNAL_SLOT NEW_SIGNATURE
round-init NODE ID PIN_HEX ROSTER_FILE
round-vote NODE ROUND PHASE TARGET_FILE QC_OR_DASH NEW_SHARE
round-timeout NODE ROUND
round-check ROSTER_FILE PIN_HEX ROUND PHASE TARGET_FILE QC_FILE
```

The `round-*` interface retains its signed `round.state` format and
height-one semantics. It has no independent rollback guard. Use separate
node directories and keys for the two profiles. The earlier `vote` command
relies on the caller to assign one stable journal slot per validator and
ballot position.
