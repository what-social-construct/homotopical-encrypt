# Proof-Carrying Transactions for Homotopical Encryption

Paper 2 specifies how transactions store, verify and act on the same encrypted
cochain. It uses the encryption, recovery and transport interface established
in [Paper 1](../paper1/README.md). Read the [protocol PDF](construction.pdf),
its [TeX source](construction.tex), or the [working inventory](DRAFT.md).

An exact-component commitment can remain fixed while the full encrypted
cochain changes. The protocol therefore names both objects in one manifest,
retains its root through authorization and accepted history, and uses a
separate native certificate to connect the selected ciphertext to its
original Hodge observation. Recipient recovery consumes the same contexts,
held transport token and available ciphertext bytes.

| Construction | Proved protocol behavior |
|---|---|
| Checked owned transfer | Acceptance derives the computed update, value preservation, input consumption, output creation and replay rejection. |
| Weighted acceptance quorum | Registered supporters sign the complete proposal and judgment. With more than two-thirds support per certificate and less than one-third faulty weight, two certificates share an honest signer. Agreement on their targets also requires the no-double-vote premise. |
| Native manifest and history | The signed intent, checked transfer and computed history anchor retain the same exact artifact, ciphertext directory and manifest root. |
| Original-observation certificate | The actual raw seal and decoded bytes are related to the original bound HCP observation and harmonic message. |
| Certificate subjects and gates | Canonical subjects retain the full intent and metadata; later verification consumes every predecessor check on the same seven-leaf bundle and database. |
| Sampled scalar check | The retained intent fixes the pair before one uniform field challenge. Acceptance on a far modular cochain is bounded by the pair's MCA bad-challenge fraction. |
| Scoped delivery and hash lookup | Canonical token/context checks join available bytes to original-coefficient recovery or an actual hash-collision alternative. |
| Encrypted cell index | The SHA-256 address names the complete stored byte record. A direct lookup verifies the entire response before returning it. |
| Checked cell directory | A trusted context and directory root bind the ordered cell IDs and ciphertext digests. Verified fragments agree on overlaps and resolve IDs for whole-record reads. |
| Local restart reads | A writer verifies the directory and all referenced ciphertexts before atomically publishing the checkpoint. A fresh reader checks it against an independent pin and verifies the selected ciphertext. |
| Incremental public stack restore | The accepted release root names the directory, public snapshot descriptor, original cochain, and vote target. A replica reuses verified objects and publishes the root once every reference verifies. |
| Historical proof-packet replay | A fresh reader uses the restored packet and ciphertext with the original prior state and configured verifier. The checked packet must reproduce the accepted vote target. |
| Ordered history replay | An authenticated list of archive roots and one trusted starting state let a fresh reader check successive transfers and recover the final historical state. |
| Incremental history replication | A partial replica fetches objects by digest across all archived steps and activates the history after successful ordered replay. |
| Ledger checkpoint | After checking the active history, an issuer names the complete successor by a separate authenticated digest. A fresh reader can reopen the state directly. |
| Checkpoint continuation | The verified indices establish an exact ordered prefix. The replica checks the suffix from the checkpoint state and issues the successor checkpoint. |
| Bounded native credentials | Canonical witness/program/instance codecs check the original matrix, message, opening and credential bounds. |
| Approved execution | The owner checker uses the exact expected program, parsed verifier key, CRS, public names and full signing message. |
| Raw-root CRS reference | Fresh completion inherits the conditional five-term adaptive forgery bound on the original sampled execution. |
| Nonce-bearing version | Its separate native relation and approved owner checker retain the original snapshot/context and actual private operator opening. |
| Nonce-bearing release recovery | The original checked release factors through the public instance, matched template and two evidence byte strings. The recovery bound transfers under a simulation premise on the joint prefix, including the sampled message and live byte-oracle cache. |
| Honest release experiment | The selected CRS prover uses the original nonce-bearing witness and full V2 signing input. A conditional comparison from the common native prefix implies the joint-prefix recovery premise. |
| Generated release acceptance | The generated owner and payload proofs pass the original packet checker under the stated setup, approval, observation binding and primitive correctness hypotheses. |
| Proof relation arithmetic | Paper 1 supplies the prime-field refinement of the bounded ciphertext equations for the native proof relation. |

The adaptive CRS reduction uses the raw-root relation. The nonce-bearing
version uses the private operator commitment and its own witness, program,
instance and original-context checker. In its release experiment, the
simulator receives the exact intent, signing input and full ciphertext.
With `m` disclosure values and query budgets `S` for the simulator and `Q`
for the decoder, the recovery bound is `m/2^n + (S+Q+2)/256^32 + ε` under a joint
prefix simulation error of at most `ε`. The one-use experiment retains
failed releases in its probability space. The honest branch samples proof
randomness internally and runs the selected CRS prover alongside the supplied
payload prover. Its common-prefix theorem reduces the joint simulation
premise to a conditional comparison of the released view and resulting cache.
The chosen backend still needs a quantitative simulation estimate and a
proof that its circuit implements the canonical relations.

The remaining protocol work is secure proof/signature primitive
instantiation, semantic setup refinement, complete field-circuit byte/hash
compilation, authenticated delivery and lifecycle enforcement, and security
for the full released view. Consensus finality and runtime refinement remain
separate from the transaction interfaces here.

The finite byte-owner example executes the canonical packet check and computes
the same successor as the specification. It moves seven units from resource
`0` to `1` and checks manifest substitution and both replay attempts. The
example supplies fixture hashes and verifiers. [Executable checker](../../lean/Protocol/Transfer/Owned/Executable.lean) · [Demo](../../lean/Protocol/Transfer/Owned/Demo.lean)

From `lean/` with the pinned dependencies:

```sh
lake build Protocol.Transfer.Owned.Demo
lake env lean --run Protocol/Transfer/Owned/Demo.lean
```

To reproduce the two-transfer history in independent writer and reader processes,
run the following from `lean/`. The fixture supplies the starting state,
history digest and verifier. The reader checks both archived packets and rejects
a reversed history, a duplicate spend, a sibling from a different predecessor,
and substituted index bytes.

```sh
lake build Protocol.Storage.PublicStack.HistoryDemo
history_dir=$(mktemp -d)
lake env lean --run Protocol/Storage/PublicStack/HistoryDemo.lean write "$history_dir/store"
lake env lean --run Protocol/Storage/PublicStack/HistoryDemo.lean verify "$history_dir/store"
```

For caller-supplied ciphertexts, the [local chain walkthrough](../../lean/Protocol/Storage/PublicStack/LocalChain.md)
shows how to initialize a store, append a transfer against its expected
history pin, reopen the ledger and retrieve the complete encrypted cell by
output resource ID. This profile checks the canonical ciphertext encoding
and uses deterministic fixture authorization and payload verification. The
recipient's wallet holds the key for message recovery.

The [shared parity register](../../SEMANTIC-PARITY.md) maps the original
objects and proved statements to Lean. Useful protocol entry points include:

- [Native manifests](../../lean/Protocol/Storage/NativeManifest.lean) and
  [checked owned transfers](../../lean/Protocol/Transfer/Native.lean).
- [Scoped native delivery](../../lean/Protocol/Ephemeral/NativeDelivery.lean)
  and [native retrieval](../../lean/Protocol/Storage/Retrieval/Native.lean).
- [Encrypted cell index](../../lean/Protocol/Storage/EncryptedCell.lean)
  and [whole-record retrieval demo](../../lean/Protocol/Storage/EncryptedCell/Demo.lean).
- [Checked directory and fragment reads](../../lean/Protocol/Storage/CellDirectory.lean)
  and [directory demo](../../lean/Protocol/Storage/CellDirectory/Demo.lean).
- [Local checkpoint publication](../../lean/Protocol/Storage/CellDirectory/Persistence.lean)
  and [separate-process restart demo](../../lean/Protocol/Storage/CellDirectory/Persistence/Demo.lean).
- [Public stack release](../../lean/Protocol/Storage/PublicStack/Release.lean),
  [incremental restore](../../lean/Protocol/Storage/PublicStack/Restore.lean),
  and [replica demo](../../lean/Protocol/Storage/PublicStack/Demo.lean).
- [Historical proof-packet replay](../../lean/Protocol/Storage/PublicStack/Replay.lean)
  and [cold verification demo](../../lean/Protocol/Storage/PublicStack/ProofDemo.lean).
- [Ordered history replay](../../lean/Protocol/Storage/PublicStack/History.lean)
  and [consecutive-transfer demo](../../lean/Protocol/Storage/PublicStack/HistoryDemo.lean).
- [Incremental history replication](../../lean/Protocol/Storage/PublicStack/HistorySync.lean).
- [Authenticated ledger checkpoint](../../lean/Protocol/Storage/PublicStack/CheckpointIO.lean).
- [Checkpoint continuation](../../lean/Protocol/Storage/PublicStack/Continuation.lean).
- [Authenticated quorum intersection](../../lean/Protocol/Consensus/Quorum.lean),
  [proposal-bound acceptance](../../lean/Protocol/Ledger/Certified.lean) and
  [the certified transition fixture](../../lean/Protocol/Ledger/EvidenceExamples.lean).
- [Certificate profiles](../../lean/Protocol/Transfer/Certificates/Profile.lean)
  and [profile authentication](../../lean/Protocol/Transfer/Certificates/ProfileAuthentication.lean).
- [Sampled scalar transfer check](../../lean/Protocol/Transfer/Certificates/SampledMCA.lean)
  and its [canonical metric handoff](../../lean/Protocol/Storage/CanonicalCalibration.lean).
- [Raw-root native security](../../lean/Protocol/Transfer/PathSignature/NativeSecurity.lean)
  and its [application adapter](../../lean/Protocol/Transfer/PathSignature/NativeApplication.lean).
- [Nonce-bearing relation](../../lean/Protocol/Transfer/PathSignature/NativeCommitted.lean)
  and [original-context owner checker](../../lean/Protocol/Transfer/PathSignature/NativeCommittedContext.lean).
- [Nonce-bearing release assembly](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease.lean)
  and [joint-prefix recovery bound](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean).
- [Honest evidence producer](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/HonestEvidence.lean)
  and [common-prefix comparison](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Honest.lean).
- [Generated payload and packet acceptance](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Payload.lean)
  and [Paper 1's finite-field refinement](../paper1/README.md).

Build the reading copy from this directory with
`latexmk -pdf -interaction=nonstopmode -halt-on-error construction.tex`.

## Proposed example of resuming a private trade

Suppose two traders have agreed on terms and funded escrow. After a
disconnect, one reconnects at a different onion address. What evidence
lets the counterparty recognize the trade and authorize its next step?
Haveno documents how an address change can break recognition. Its
publishers supply initial application peers, while Tor supplies its own
relay directory. The archived sheaf-onion design also selected from a
relay list. The proposed extension would let a client compose a route
from independently authenticated local advertisements and keep the route
off the settlement ledger. [Haveno connectivity](https://docs.haveno.exchange/users/connectivity/hardened-tor/) · [Publisher roles](https://docs.haveno.exchange/overview/roles/publishers/) · [Tor relay discovery](https://spec.torproject.org/intro/index.html) · [Archived design](../../docs/archive/STORAGE_AND_ROUTING.md#routing-process)

For a specified path, the proposed verifier checks the issuer and validity
of each advertisement. The first proof target is that consecutive patches agree
on the session, epoch and forwarding capability for their shared handoff.
Today's storage theorem gives a unique merged lookup for two patches
checked against one directory authority. A trade also needs agreement on
the terms, escrow and predecessor state. Haveno releases funds from a
Monero 2-of-3 wallet. For the external payment leg, the example must
specify whose acknowledgment of receipt or dispute decision authorizes the transition.
Using Vertra for escrow would require its own release and dispute rules.
[Storage gluing](../../lean/Protocol/Storage/CellDirectory/Patch.lean#L129) · [Checked update](../../lean/Protocol/Transfer/Owned.lean#L245) · [Haveno trade protocol](https://docs.haveno.exchange/overview/trade-protocol/)

Keep SHA-256 for fetching the complete encrypted cell. Restore can reuse
verified bytes after a disconnect. An observer who sees the same digest
in both sessions can also link the requests. Specify what the counterparty,
colluding relays and storage peer each see, including timing, sizes and public
certificates. The privacy target is indistinguishability of two permitted
communication associations with the same allowed leakage. Multiple
executions consistent with one view establish ambiguity alone. Using homotopy
here would require a proof that equivalent executions induce computationally
indistinguishable views for the specified observer.
[Restore](../../lean/Protocol/Storage/PublicStack/Restore.lean#L43) · [Existing conditional message-recovery bound](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean#L156)

The private operator commitment already takes a hash backend and a private
32-byte nonce. For a hybrid profile, require the certificate to bind its
openings to the same ciphertext, operator context and action. Two digests
can preserve binding if either hash resists collisions when the verifier
checks both on the same canonical input. A hash of an algebraic commitment
preserves any ambiguity in its openings. Publishing a second component
requires a hiding argument for the joint view. The approved profile should
fix the algorithms, domains, encodings, widths and required checks. A
two-digest encoding must specify each digest width separately from the nonce length.
Compare the cost of hashing retrieved bytes, proving an opening, and
transmitting the proof before selecting an inner commitment.
[Operator opening](../../lean/Protocol/Storage/OperatorCommitment.lean#L40) · [Verifier profile](../../lean/Protocol/Transfer/Certificates/Profile.lean#L39)
