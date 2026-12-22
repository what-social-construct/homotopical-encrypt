# Vertra validators

The [series validator](series.py) checks a height from local files.
The [routed station](../vertra-consensus/station.py) calls that same
`LocalValidator` after collecting the input objects. The
[weighted example](#one-validator-certified-vertra-transfer) below uses
its own registry, command set and store.

## Checking one height without a network

For a complete local example from the repository root, run
`sh scripts/check_vertra_validator.sh --series`. An optional last argument
can supply a development setup containing `params.bin` and `vk.bin`.
The [driver](check_series.py) creates four registries and stores, tests
a missing input, verifies both spends and supplies an ordinary pair of
round-zero certificates. Each validator checks, commits and reopens the
same payment. The driver also checks that a wrong height cannot
advance the ledger and that a wrong height or parent cannot create
an export. The fixture creates the certificates on a fixed schedule.
The [peer run](../vertra-consensus/README.md) exercises agreement over TCP.

For individual commands, use a stopped, provisioned validator home,
the independently approved committee and parent pins, and the existing
guard directory. At height
one the parent is `genesis`. For each later height supply the previous
checkpoint digest. [Provisioning and local roles](../vertra-consensus/HOSTS.md)
describes the registry, signing key and guard. The source public key
belongs in the registry before enrollment for the signed reading profile.

From the repository root, run the adapter tests and build the checker
and its two local verification tools.

```sh
python3 -B runtime/vertra-validator/test_series.py
cargo build --locked --manifest-path runtime/hcp-relay-keys/Cargo.toml
cargo build --locked --release --manifest-path runtime/vertra-zk/Cargo.toml
export VERTRA_KEYS="$PWD/runtime/hcp-relay-keys/target/debug/hcp-relay-keys"
export VERTRA_ZK="$PWD/runtime/vertra-zk/target/release/vertra-zk"
cd lean
lake build Protocol.Storage.PublicStack.ValidatorChain
```

The remaining commands run in `lean/`. Set the variables to absolute
paths and the original payment context. `inputs` holds `cell`, `ticks`,
`1.proof` and `2.proof`. The issued and expiry times in Unix seconds
come from the authenticated submission. This local interface trusts
the supplied interval. The station verifies the signed submission,
recipient, route and object digests before calling it.

```sh
check_vertra_height() {
  lake env python3 -B ../runtime/vertra-validator/series.py \
    "$home" "$committee" "$height" "$parent" "$id" "$guard" "$@"
}
check_vertra_height status
check_vertra_height admit "$inputs" "$issued" "$expires"
```

`status` rechecks the parent. Missing inputs return `hold`. The checker
also holds an undetermined reading and rejects an invalid one. Only
`ready` names the two ordered successor roots. Admission replays the
parent, checks both owner proofs and the reading, rechecks the time
window, and prepares the guarded signer and peer targets. It does not
cast a ballot or publish a ledger successor.

When [consensus](../vertra-consensus/README.md) has supplied the slot,
prevote certificate and precommit certificate in
`node/decision-HEIGHT/`, the same interface can verify and publish the
outcome. Keep the original parent for `resume`. Use the committed
checkpoint for `export` and supply a fresh destination directory.
Lean checks the requested height before publishing and checks both
the height and predecessor before creating the export. These checks run
under the same store lock as the write.

```sh
check_vertra_height commit "$inputs"
check_vertra_height resume
check_vertra_height export "$checkpoint" "$dest"
```

If interrupted, run `resume` first. A checked summary recovers the
published result without voting. `pending` means the station still needs
the normal admission and decision path. An inconsistent published
decision is an error. The CLI and station take the same exclusive lock.

[Series.lean](Series.lean) dispatches both one-shot commands and the
local worker protocol to [ValidatorChain](../../lean/Protocol/Storage/PublicStack/ValidatorChain.lean).
The station keeps a worker open across operations. Each command opens
the pinned inputs again. The compatibility paths under
`vertra-consensus/` point here. This checker has no listeners, relays,
peer timers or proposer selection.

## One validator-certified Vertra transfer

Run `sh scripts/check_vertra_validator.sh` from the repository root with
the pinned Lean dependencies, Cargo, Python 3.9+ and OpenSSL available.
The integration test needs permission to listen on IPv4 loopback. It
checks this before generating the test keys and proofs. To check just
the formal results, run `lake build Protocol.Vertra` from `lean/`.
Pass an existing local Groth16 setup directory as the only argument to
reuse its `params.bin` and `vk.bin`. The default run creates a temporary
setup, four signing keys, a store and an independent replica. The test
uses the [bounded wallet example](../vertra-zk/README.md) with published
witness material and teaching key `1`. Anyone can reproduce the owner proof.

The example asks whether independent parties can check the **same transfer**.
It fixes epoch 1, height 1, phase 0, the funded genesis, resource 0 worth
seven units, fresh output 1, its owner and one 39-byte ciphertext. There
are no arbitrary payments, validator elections or cross-round finality here.

Use this **weighted, single-phase** example to check how validators
certify each of three judgments on a supplied numeric reading. For
independent source signatures and two competing spends, follow the
[routed series guide](../vertra-consensus/HOSTS.md). That exercise uses
four unit weights, a different committee pin and a three-vote quorum in
each of two phases. Keep the registries, keys and stores separate.

## What each party trusts

| Party | Independently provisioned input | Check |
|---|---|---|
| Owner | Genesis, chain policy, committee pin and local proving setup | Authorize the anchored intent for this parent and ciphertext. Round and phase can change without the owner. |
| Validator | Same genesis and committee pin, trusted verifier executables, local seed and intact journal | Check all four possession signatures, the owner proof and public opening. Recompute the state roots and the judgment from a supplied reading. |
| Replica | Same committee pin, trusted verifier executables, expected local parent and target history pins | Rebuild the one-cell archive, reproduce the exact packet and target, and verify the detached votes before activating the history. |
| Relay | Approved route pin, adjacent endpoint credentials and signed capabilities | Authenticate a particular bucket on a particular edge. Relays have no voting authority. |
| Recipient | Replica checks plus separately provided teaching key | Read the verified cell from the pinned history and open it offline. |

The operator chooses the trusted registry and verifier at initialization.
The `pin` command checks possession and reports what was supplied. Obtaining
that digest from an untrusted sender would let the sender choose the trust
root. [Registry](../../lean/Protocol/Consensus/ValidatorRegistry.lean) ·
[Validator](../../lean/Protocol/Consensus/LocalValidator.lean) ·
[Funding and evaluation](../../lean/Protocol/Transfer/Owned/BoundedProof.lean)

## Reproduce individual steps

[The integration test](check.py) shows the complete argument order and file
layout. From `lean/`, run `lake build Protocol.Storage.PublicStack.CertifiedChain`
and prefix the commands below with `lake env lean --run ../runtime/vertra-validator/Run.lean`.
Set `VERTRA_KEYS` and `VERTRA_ZK` to the trusted local executables built by the
[script](../../scripts/check_vertra_validator.sh). The registry directory
contains the owner verification key `vk.bin`, public keys `0.pub` through
`3.pub`, then `0.pop` through `3.pop`. Each validator keeps a separate
directory with its own `seed` and journal. Use fresh validator keys.

```text
init STORE
enroll REGISTRY ID NODE/seed
pin REGISTRY
prepare REGISTRY PIN NEW_OWNER_DIRECTORY
vote REGISTRY PIN NODE ID PROOF CELL ROUND TICKS NEW_SHARE
submit REGISTRY PIN STORE PARENT PROOF CELL ROUND TICKS CERTIFICATE
replay REGISTRY PIN STORE HISTORY NEW_CIPHERTEXT
sync REGISTRY PIN STORE CURRENT BUCKET TARGET CERTIFICATE
```

1. Generate keys with `hcp-relay-keys keygen NODE/seed REGISTRY/ID.pub`.
   Once all four public keys and the verification key are present, each
   validator runs `enroll`. Verify the resulting registry with `pin`.
2. Initialize both stores. Keep the empty history digest separate from the
   committee pin. Run `prepare` once. The owner runs `vertra-zk prove PARAMS
   OWNER/witness.bin OWNER/public.bin NEW_PROOF` and can go offline.
3. Each validator reads the proof and `OWNER/ciphertext.bin`. A missing
   ciphertext causes a local hold without a share. A malformed or substituted
   input fails. Each successful vote prints the proposed state root and
   writes one signer byte followed by a 64-byte Ed25519 signature.
4. Concatenate shares in strictly increasing ID order. Weights are 2, 2,
   1 and 1. IDs 0 and 1 have exactly two thirds and fail. Adding ID 2
   gives five sixths. The verifier checks every share on the recomputed
   canonical vote. A submitted ID, count or output cannot change the roster.
5. The test submits weight five at 99 ticks in round 0, 98 ticks in
   round 1, and 100 ticks in round 2. The first returns the unchanged
   parent, the second rejects, and the third publishes the sole successor.
   The same owner proof works in all three rounds. The votes cannot move
   between them. Changing a reading from 100 to 101 also invalidates the
   votes even though both readings pass. An independent parser also reads
   the three journals, checks that they contain identical bytes and tests
   a change to each of the fourteen signed fields.
6. Use the ordinary local chain's `read-bucket` to export the pinned objects.
   The certificate is detached at `STORE/HISTORY.cert`. The replica receives
   it separately, calls `sync` and rechecks it on `replay`. The receiving
   store starts with just the empty index. A separate store exercises
   certificate rejection so cached objects cannot supply the transfer.
   A retry checks the bucket again and leaves the active pointer in place.
   The [network test](../vertra-network/README.md) disconnects before
   acknowledgment, changes to a second approved middle relay and then
   retries the original route. The sender and recipient identities, bucket,
   committee, certificate and history pin stay fixed. The recipient already
   has the certificate and pins. Only the signed bucket travels on the route.

## Exact boundaries

The snapshot orders active keys by ID. Its SHA-256 digest binds epoch,
weights and the profile digest. The profile names the genesis tip, evidence
and state content, catalog entries, verifier metadata including the key
digest, public native instance and spectral policy. Possession covers the ID
and entire snapshot in a separate signing domain. The proof input frames
the native instance and [stable owner message](../../lean/Protocol/Transfer/Signing/StableValue.lean).
The packet adds the actual round, phase, proof, zero opening, spectral tag
and ticks. The signed [vote bytes](../../lean/Protocol/Evidence/TransferCodec.lean)
include every public proposal field and the recomputed judgment. The
[calibration](../../lean/Axioms/SpectralV1.lean) checks a supplied number,
with no attestation that a physical measurement produced it.

In the separate [routed series](../vertra-consensus/README.md#signed-readings-and-delivery),
the source signs a reading for the ordered pair of owner proofs. The V2
`dispatch.py publish` command checks the signature and judgment before
queueing references. At the station, Lean receives the intact signed
record and independently checks both candidates. Only a valid pair can
reach the two-phase signer. The source signature identifies the supplier
of the reading. Measurement accuracy remains an external assumption.

The signing helper reserves the exact target in a per-slot file before
signing. [Same-slot agreement](../../lean/Protocol/Consensus/VoteJournal.lean)
requires an intact, nonforking journal per honest key, authentic signatures
and faulty weight below one third. Copying the seed, restoring an old
journal or running a different signer breaks that premise. The [two-phase Lean model](../../lean/Protocol/Consensus/RoundLock.lean)
adds separate prevote and precommit rounds around a fixed target. Its
agreement proof requires persistent locks. The commands above implement
only single-phase votes and provide no progress guarantee. The
[two-phase peer](../vertra-consensus/README.md#signer-recovery) retains
quorum certificates for both precommit locks and prevotes that depart
from a lock. These files belong to the peer's local history. The
[one-step store](../../lean/Protocol/Storage/PublicStack/CertifiedChain.lean)
serializes cooperating writers and publishes its pointer last. Tests cover
process restart, without claiming power-loss recovery or rollback resistance.

The [ordinary V1/V2 chain](../../lean/Protocol/Storage/PublicStack/LocalChain.md)
keeps its original fixture verifier. Certified admission has a distinct
entry point and never falls back to it. Use separate stores. The network
delivers public bytes, and each peer sees the supplied route. This loopback
test uses a shared operating-system account. Operators must independently
approve the setup and establish the expected history pin. The route
provides no anonymity.
