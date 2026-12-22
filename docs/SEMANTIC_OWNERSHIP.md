# Semantic Ownership

The [manuscript parity register](../SEMANTIC-PARITY.md) is the current
three-paper object/result ownership index. Paper 1 owns the HCP encryption
mechanism: primitives, the problem, coupled cellular geometry and intrinsic
lattices, finite encoding/recovery, semantic/ciphertext transport, private
operator commitments, one-use random-oracle recovery and CVP comparisons.
Its appendix maps the current canonical results to Lean and preserves the
historical Palomar crosswalk. The submission metadata records the verification
of its earlier six-group, 36-declaration selection.

Paper 2 owns exact-payload commitments, opening quotients, modular source and
layout data, released-view and snapshot binding, scoped delivery, storage,
evidence, certificates, approved verification and conditional transaction
security. [Paper 2 §§5–7](../papers/paper2/README.md) also own validator
judgments, weighted quorum safety, replica replay and authorized delivery.
The [signer model](../lean/Protocol/Consensus/RoundJournal.lean)
constructs a replay journal from reachable reservations, timeouts, releases
and saved evidence. The [two-phase replay theorem](../lean/Protocol/Consensus/RoundReplay.lean)
uses checked histories and honest signature origins to establish the lock
rules. [CertifiedPrefix](../lean/Protocol/Consensus/CertifiedPrefix.lean)
uses one common trace at each shared height to compare the original targets.

The [one-round bound](../lean/Protocol/Consensus/RoundProgress.lean) begins
when the first responder enters a suitable round. A highest lock holder can
justify a proposal during a [quiet rotation](../lean/Protocol/Consensus/RoundOpportunity.lean).
A bounded number of intervening precommit rounds also yields a
[checked starting prefix](../lean/Protocol/Consensus/RoundChange.lean).
At an actual fresh round, the [current proposer](../lean/Protocol/Consensus/RoundProposal.lean)
can instead use the newest eligible certificate it received, provided
its evidence covers the responders' locks. This last result places no
bound on earlier changes.

[RoundEntry](../lean/Protocol/Consensus/RoundEntry.lean) accounts for one
preceding timeout. Three fresh responders close a silent turn without
voting or skipping ahead. The next proposer gathers each responder’s
newest eligible certificate, when present. Under the stated entry,
summary and delivery bounds, Lean derives coverage of all current locks.
The checked decision also requires a common clock, retained observations,
authenticated voting, bounded processing and a sufficiently late expiry.

[RoundCatchup](../lean/Protocol/Consensus/RoundCatchup.lean) allows each
responder to take a different finite path of timeouts and jumps. A jump
requires reports from two distinct registered peers. At least one honest
sender had reached the jump round or a later one when it sent its report.
The signer may change its lock before advancing. Its older reservations and
their evidence survive. If the three paths reach a common turn, their
lengths and local timing bounds give the entry spread needed for gathering.
The result assumes authenticated reports and does not force convergence.

[RoundHeal](../lean/Protocol/Consensus/RoundHeal.lean) derives common
entry for one restart pattern. Two responders reopen at the same fresh
turn and a third reopens behind them. The reports must be authenticated
and timely. Through the specified cutoffs, no report can carry a higher
round and the lagging responder sees no intervening future round. The
first pair of distinct future senders then takes it directly to the
shared turn. Progress there still depends on the proposer, retained
evidence, service and clock bounds.

[RoundStair](../lean/Protocol/Consensus/RoundStair.lean) treats three
different restart rounds. The lagging responder first hears the highest
round and then the middle round. It advances to the middle round and
retains the higher report. After the middle responder times out, its new
report completes the second pair before the lagging responder can propose.
The proof bounds both jumps under the specified report order, interference
and timer restrictions. The leading responder keeps its original timer.
Checked progress still requires reachable fresh signers, retained evidence,
timely summaries and authenticated voting within the service bounds.

[RoundShared](../lean/Protocol/Consensus/RoundShared.lean) gives a second
schedule for those same two jumps. All responders configure the same
timeout and gather duration. When the middle responder opens first,
lower bounds on the other entries can leave enough time on the leading
responder's original alarm. In a separate failure case that responder
expires by the offer and cannot prevote. With only the three modeled
emitters and no imported certificate, two remaining votes cannot decide
that round. Failure of a sufficient timing inequality alone does not
establish this obstruction.

[RoundBuffered](../lean/Protocol/Consensus/RoundBuffered.lean) adds
conditions for the next round. Validator 2 has timed out and validator 0
misses the offer for five. Validator 1's lone prevote renews its timer
without changing its lock. Both lower responders buffer validator 2's
proposal and prevote for six. After 0 times out, its report together with
2's earlier report lets 1 advance. Checked progress requires the retained
round-two certificate, fresh matching signer histories, authenticated
messages, the specified missing delivery, no interfering advance and
enough time after each reset.

[HeightIsolation](../lean/Protocol/Consensus/HeightIsolation.lean) follows
that payment into the next height under the same roster. An observation
of the old signed message cannot add voting support at a different height.
The explicit height in the peer scope also excludes a delayed report
before the receiver updates its catch-up state. These results require
the receiver to know the current height. They leave signature verification,
the parent link and the new payment's validity to their respective checks.

[RoundRejoin](../lean/Protocol/Consensus/RoundRejoin.lean) treats the
restart of station 3 before its first vote at height two. No prefix of
old frames, heartbeats at zero or reports from 2 supplies two advanced
senders. After a current report from 2 at or above one, a verified report
from 1 at one before the alarm fixes the first jump at one. For the same
committed image and guard, the replay journal after a common first
prevote reservation agrees with the uninterrupted path. This assumes
authenticated decoding and a receive interval free of competing local
actions. Pending writes and joint rollback are outside the proof.

[RoundResend](../lean/Protocol/Consensus/RoundResend.lean) starts after a
first prevote reservation and before broadcast. For the unlocked step,
reopening the authenticated image and committed guard preserves the
reserved target. Under faithful lock recovery and deterministic signing,
an exact retry returns the original share. A competing target produces
no share or state change. The replay journal survives any number of
releases. Repeated observations are idempotent, and the ballot checker
rejects a repeated signer ID anywhere in a certificate.

[RoundHandoff](../lean/Protocol/Consensus/RoundHandoff.lean) compares
two receivers when 1 has retained that verified share and 2 has no
corresponding vote from 3. Further copies leave 1's table unchanged.
The first verified copy at 2 contributes exactly the missing vote.
Agreement on support from every other registered ID gives the same
quorum judgment, which may still be negative. Checking the ordered
three-share certificate additionally needs the two other verified
signatures and sufficient registered weight.

[RoundPrecommit](../lean/Protocol/Consensus/RoundPrecommit.lean) starts
after validator 3 reserves a precommit. With reachable signer histories,
the same committed guard and cursor, and the retained lock file, both
journals identify the same checked prevote certificate for that lock.
The signer rechecks it on retry. A different target or missing or invalid
evidence leaves the signer unchanged. After verification of the carried
prevotes, inserting the precommit preserves every prevote check.

[Owned.Precommit](../lean/Protocol/Transfer/Owned/Precommit.lean)
then checks the remaining deliveries of precommits from 1 and 2. With
the verified signatures and sufficient registered weight, each active
view checks both ordered certificates. The authentication wrapper
restores the outer round and phase on the canonical target bytes.
Given the same checked packet, spectral judgment and runtime contract,
the three certificates bind one computed successor and resource firing.
A checked first-height precommit and its trusted tip and state root
supply the parent for a certified two-target prefix.

The [consensus examples](../runtime/vertra-consensus/README.md) separate
the scheduled 17-share audit from a [14-ballot journal check](../runtime/vertra-consensus/Journal.lean)
and two successive payments with independent timers. The
[routed check](../runtime/vertra-consensus/routed.py) exercises source-signed
observations, two approved submission queues and recovery from one mirror.
By default the [replica](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
recomputes each successor from genesis. In the signed profile it also
verifies the archived reading against the chosen proof and cell. The
[continuation exercise](../runtime/vertra-consensus/continuation.py)
reuses a fully checked local prefix only with its prior checkpoint pin
and a separately retained token covering the detached certificate pairs.
The [publication model](../lean/Protocol/Storage/PublicStack/Recovery.lean)
counts tip changes separately from replies. The
[recovery exercise](../runtime/vertra-consensus/recovery.py) uses the
same replica for two successive extensions. It interrupts a reader
before the first activation and after the second, then starts a new
reader under the same pins to resolve each outcome.
The [piece model](../lean/Protocol/Storage/PublicStack/Pieces.lean)
counts only verified payload entering the cache. It also relates the
ordered roots of successive extensions to those of a single extension.
The [comparison](../runtime/vertra-consensus/piece_run.py) uses one
committee for a funded decision under the three-round restart schedule
at height one and two further payments in round zero. It compares full
height-three replay, successive extensions and one interrupted, resumed
transfer of both new heights over mutual TLS. The reader retains its own
prefix token and verifies the new blocks and both quorums at each height.

[PieceBudget](../lean/Protocol/Storage/PublicStack/PieceBudget.lean) fixes
one inventory and allowance across restarts. A verified cache miss costs
one reservation before the first mirror lookup. The cost survives a
failure or an interruption before installation. The [routed reader](../runtime/vertra-consensus/routed_recovery.py)
uses this policy when resuming the second payment from a verified first
checkpoint. It compares the result with a full replay after taking the
mirrors offline. The theorem assumes an initially empty cache and intact
accounting. It bounds application charges only.
For a separate comparison the reader stops after its first reservation,
before opening a connection. Two isolated caches use the same approved
target and prior checkpoint. At the exact limit one surviving mirror can
supply the entire suffix. One byte less rules out the last missing piece.
The reader must retain its original balance on retry, leave the checked
prefix untouched and publish no partial download.

The [timing observer](../runtime/vertra-consensus/measure.py) compares
unsigned operator reports from separate processes. The
[three-peer comparison](../runtime/vertra-consensus/entry.py) follows the
timeout and next proposal on preapproved targets or on two admitted
spends. The [funded run](../runtime/vertra-consensus/funded_entry.py)
checks its own 14 observed ballots against the pinned committee,
replays the four journals and checks the restored checkpoint. The
[catch-up exercise](../runtime/vertra-consensus/test_cluster.py) interrupts
a precommit after two missed turns. Its [observer](../runtime/vertra-consensus/catchup.py)
checks local event order, matching frames and the repeated ballot digest.
These crash observations do not establish a common-clock decision bound.
The [restart observer](../runtime/vertra-consensus/heal.py) for `--heal`
starts its comparison at the first fresh entry after restart and ends
at the third local vote decision. Its margins depend on stated wall-clock
errors, duration errors and timer drift. The later relay to the fourth
peer is checked separately. Adding `--funded` uses admitted spends and
the same four-journal audit.
The [three-round observer](../runtime/vertra-consensus/stair.py) compares
two intervals ending at the third vote decision. One starts at the first
responsive restart and the other at proposer 1's entry into round five.
The [shared-timer observer](../runtime/vertra-consensus/shared.py) compares
two launch orders. The quick check uses preapproved targets. The funded
variant enrolls each case independently, admits both owner proofs and
replays the result under that case's committee pin. [Journal replay](../runtime/vertra-consensus/Journal.lean)
checks 14 distinct ballots on the feasible schedule and 15 on the expiry
schedule, including the lone round-five prevote. Compare the resulting
payment state across the two histories. Their committee, history and
checkpoint digests are distinct.

The [two-payment exercise](../runtime/vertra-consensus/follow.py) keeps
one enrollment and the same guarded signers for both routed payments.
After the first payment recovers in round six, the
[delayed-message probe](../runtime/vertra-consensus/stale.py) authenticates
two earlier round-five reports and the frame carrying the lone prevote.
Before height-two voting starts, an idle peer must reject those frames
and a newly signed envelope carrying the old vote. Current heartbeats
from the same senders must pass. This probe invokes the receive method
directly while the station peers are stopped.
The backup relay delivers the successor with the issuer offline. Three
validators must decide at height two in round one before validator 0
joins its peers.
The [reader](../runtime/vertra-consensus/routed_recovery.py) retains its
checked prefix before the second payment and compares the extension with
full replay after both mirrors stop.

The [restart exercise](../runtime/vertra-consensus/rejoin.py) adds a
station restart after admission. Delayed frames travel over local TCP
while 3 has one advanced sender. The [trace checker](../runtime/vertra-consensus/rejoin_trace.py)
requires 2's report at one, 1's heartbeat at zero and 1's report at one
in that order. It checks the two distinct jump witnesses and the later
vote decisions from local logs. The theorem ends at the first reservation.

In the [interrupted prevote exercise](../runtime/vertra-consensus/resend.py),
all three active peers time out of round zero. Station 3 stops after
reserving its vote in one. The [trace checker](../runtime/vertra-consensus/resend_trace.py)
matches the recovered share to the first reservation and checks delivery
to 1 and 2. The [report checker](../runtime/vertra-consensus/resend_report.py)
connects these observations to the later certificates and ledger tip.
These are separate checks beyond the local signer theorem.

In the [partial delivery exercise](../runtime/vertra-consensus/handoff.py),
peer 3 stops after 1 receives its prevote. The
[report checker](../runtime/vertra-consensus/handoff_report.py) compares
the retry at 1 with the first delivery at 2. Until the other votes arrive,
the views contain at most IDs 1 and 3. Their two unit weights fall short
of the threshold in this four-member roster. The proof assumes verified
receipts. Network delivery and later decisions are runtime observations.

The [locked precommit exercise](../runtime/vertra-consensus/precommit.py)
uses synthetic targets at two heights. Its [report checker](../runtime/vertra-consensus/precommit_report.py)
compares the signed precommit and its backing certificate across the
interruption. The earlier frame also carries a standalone prevote.
The repeated precommit at 1 adds no support. Its first verified receipt
at 2 supplies only the missing precommit from 3.
With equal weights, neither pair of precommitters can supply a quorum.

The [funded exercise](../runtime/vertra-consensus/funded_precommit.py)
also interrupts installation of replacement relay pins. At the second
height, the [station exercise](../runtime/vertra-consensus/locked_station.py)
reopens peer 3 with the same lock and resends its precommit. The other
two voters send their shares to 3 and to one another. Pin installation,
admission against the retained parent, publication and offline replay
are distinct runtime checks.

Run the [consensus checker](../scripts/check_vertra_consensus.sh) from
the repository root, using a new report path for the transfer comparison.

```text
sh scripts/check_vertra_consensus.sh --stair [--funded [SETUP]]
sh scripts/check_vertra_consensus.sh --shared [--funded [SETUP]]
sh scripts/check_vertra_consensus.sh --follow
sh scripts/check_vertra_consensus.sh --rejoin
sh scripts/check_vertra_consensus.sh --resend
sh scripts/check_vertra_consensus.sh --handoff
sh scripts/check_vertra_consensus.sh --precommit
sh scripts/check_vertra_consensus.sh --precommit --funded [SETUP]
sh scripts/check_vertra_consensus.sh --pieces REPORT.json [SETUP]
sh scripts/check_vertra_consensus.sh --routed
```

The separate [history benchmark](../runtime/vertra-consensus/history.py) checks complete
exports at successive heights on a fixed signing schedule without peers
or network transport. The tests use one machine. Independent failure
domains, general progress, membership changes
and association privacy remain open. Paper 2 consumes the same mathematical
objects and results from Paper 1.

Paper 3 owns coding, projective reconstruction, metrics/calibration and
proximity. Physical Lean module paths do not determine manuscript ownership.

The [complete family index](../SEMANTIC-PARITY.md#complete-family-coverage)
accounts for construction, conditional, supporting and deferred objects,
including generic ledger and quorum objects, TCB/proof contracts, PoV/policy,
legacy chain, coregulator and future stack/network classes. Ownership is per
object or result, not per filename. Paper 2 defines actual payload/layout/view
and evidence data; Paper 3 proves the quantitative statements about those
same objects. A named contract or certificate is not a constructed secure
primitive or a completed protocol.

## Canonical Object Vocabulary

This table separates current Lean identifiers from planned cross-layer
vocabulary. Historical documents under `archive/documentation/` may retain older language.

When an older Python or Rust object overlaps a current Lean object, the Lean
type and theorem statement take precedence. Runtime code may refine that
interface or expose a missing obligation, but it does not silently redefine the
mathematical object.

| Canonical term | Status | Meaning | Must not be conflated with |
|---|---|---|---|
| Role provisioning | Paper 2 [local provisioning](../runtime/vertra-consensus/provision.py) and [source key generation](../runtime/vertra-consensus/observation.py). | Each role generates its private keys locally. Installation checks the independently approved public exchange. The signed series profile incorporates the observation key into the committee pin before validator enrollment. Removing the key changes the pin. | Authentication of the exchange itself, independent guard custody or a membership-change protocol. |
| Signed spectral observation | Paper 2 [Observation.verify](../lean/Protocol/Consensus/Observation.lean) and [SpectralV1.judgment](../lean/Axioms/SpectralV1.lean). | A separate Ed25519 source signs exact ticks, calibration version, committee, epoch, height, parent checkpoint, cell digest and both proof digests. Admission checks each proof against the record. The archived record authenticates the selected slot on replay, leaving the discarded proof's digest signed. | A physical measurement guarantee, an owner authorization, a validator vote or an operator timing report. |
| Payment submission | Paper 2 [issuer and relay](../runtime/vertra-consensus/dispatch.py) and [validator station](../runtime/vertra-consensus/station.py). | The issuer binds the operation, recipient, committee, height, epoch, parent, path, time window and four object addresses. V2 attempts both approved queues with the same envelope per recipient. The signature fixes the ordered relay identities and endpoints, destination and forwarding limit. | An owner proof, an acceptance vote, a decision certificate or evidence of delivery beyond the acknowledging hop. |
| Station inbox and renewal | Paper 2 [submission trace](../lean/Protocol/Routing/Submission.lean). | At one authenticated scope, intact per-relay counters bound attempts and the station preserves all four references across a route change. `Trace.ordered` derives the order of all renewals from the latest-entry check. The model assumes the authenticated scope, decoded fields and reliable local writes. |
| Forwarding attempts | Paper 2 [submission hop](../runtime/vertra-network/submission.py) and [retry checks](../runtime/vertra-consensus/test_dispatch.py). | Each V2 relay records a reservation before connecting. Four attempts per recipient and payment survive restart and renewal for unchanged references. Both approved relays feed one station queue. An acknowledgement covers durable local intake. | A global rate limit, guaranteed receipt or a bound that survives cloning or rollback of attempt records. |
| Admission and restart | Paper 2 [validator reader](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean). | The V2 publisher checks the reading before queueing. A new reading can reuse the owner proofs before the first submission. Lean independently evaluates both candidates. Missing data or an Undetermined reading holds admission. An Invalid reading rejects it. Only Valid proceeds to the signer after `admit-at` checks the height and time window. `resume` returns `pending` or replays a published successor against its parent and saved decision. | Expiry of a committed payment, authority to spend twice, general trade resumption or a proof of filesystem durability. |
| Public history graph | Working Paper 2 architecture role; no generic Lean graph type yet. | Directed block/event history whose entries authenticate snapshot/context and retained artifact-manifest references. `TransitionAnchor`/`ProjectionAnchor` supply the bounded semantic join under explicit profiles. A block-history cellular complex would be separate. | The application HCP base complex, physical peer graph, a concrete wire/hash implementation or global finality. |
| Ciphertext content ID and public audit links | [EncryptedCell](../lean/Protocol/Storage/EncryptedCell.lean) implements direct SHA-256 reads. `Storage.Retrieval.ContentAddress` checks downloaded records against a directory. The native codec and original-observation binding are in `Storage.CoupledCiphertext`. Whole-stack public history remains a protocol profile. | Hash of the complete selected encrypted bytes for fetching and tracing. Explicit public records may link that ID to contexts, evidence and successor actions. Those links can trace a record without serializing private witness fields. Repeated IDs, direct requests and action links are observable. | A homotopy classifier, a decryption key, an identity-anonymity guarantee, or a hash of every private witness field. Exact artifact, ciphertext, snapshot, evidence and block preimages remain distinct. |
| Auditable actions with private identity | Intended Paper 2 privacy profile; concrete credential/proof and metadata-security construction remains open. | Public action/ciphertext IDs and policy evidence allow action tracing without decrypting the identity witness. Identity and authorization secrets remain outside the selected public encoding. PIR/OMR address retrieval/recipient metadata separately. | The bounded owned-transfer release, which publishes owner/signer IDs; efficient PIR; automatic legal compliance; or an identity-opening mechanism selected by default. |
| Private geometric presentation | Existing source data in `CellularSheaf`, `IntegralStructure` and optional `HarmonicLatticePresentation`; no duplicate geometry record. | The selected incidence complex, stalk dimensions/maps, standard coordinate Euclidean metrics, integral lattices and coefficient presentation determine the cochain carrier and derived operators. The coupled profile reconstructs them from dimensions and `B`. | A bare arbitrary positive matrix, a homotopy-class label, or a generic finite encoding of independently variable topology, metrics, lattices and bases. Generic `HCPBridge.Realization` retains separate interpretation/operator maps; actual cellular alignment must be supplied or constructed, as in the coupled realization. |
| `CellularSheaf` | Current Lean identifier. | Paper 1 finite (0/1/2)-cell sheaf with real-linear stalks and face-to-coface maps. | The mutable chain state, a protocol execution graph, or a Helfer/Grothendieck fibration merely because all use fiber language. |
| `CellularSheaf.Morphism` | Current Lean identifier. | A same-base stalkwise linear natural transformation commuting with the incident cellular restrictions; it induces maps on `C0`, `C1`, and `C2` that commute with both coboundaries. | A pullback/pushforward along a topology map, hidden-path transport, or an adjunction. |
| `SheafState` | Planned Paper 2 protocol term recovering the original state-bus intent; the archived Python class is legacy, not canonical. | Volatile bus advancing a fixed snapshot/artifact context through typed projection/certificate stages. Exact acceptance is a separate predicate; runtime lifecycle granularity remains open. The checkpoint core requires a receipt for the exact sealed manifest before local consumption; runtime erasure remains separate. | The persistent checkpoint store, the whole mutable node/ledger/economics state, a global section, or a finalized content-addressed block. |
| `SheafStateSnapshot` | Generic Lean interface; the coupled canonical operator-opening/context-root refinement is constructed in H122–H124. General snapshot authentication remains a supplied profile. | Immutable sheaf-indexed input name carrying a 32-byte root, topology tag, and explicit canonical-encoding/root-binding obligations. `Storage.Context` retains the bound original artifact; acceptance is checked separately. | The mutable projection bus, a serialized/reconstructible sheaf, a proved canonical byte encoding, or the ledger before/after root. |
| Coupled native presentation and full ciphertext | Constructed optional integral profile in `Sheaf.HCPCoupledFamily`, `HCPCoupledEncoding`, `HCP.CoupledSemantics` and `Storage.Coupled*`. | Canonical integer-matrix bytes determine the coupled sheaf, standard integral structure and metric. Separate full-ciphertext bytes decode to the original Hodge observation. The constructed cochain/lattice equivalences preserve public class and integer coefficients; the snapshot/observation relations retain the existing context. | A new storage bus, equality of complete public views, a replacement for the exact payload, a transport-material release policy, or a cryptographic hiding theorem. |
| Coupled core geometry and recovery square | Constructed [CoupledGeometry](../lean/HCP/CoupledGeometry.lean). | The actual Hodge action is `(a,−Bᵀ(y−Bx),y−Bx)`; either the actual degree-one differential or Hodge operator/matrix determines `B` in the fixed profile. Coordinate assembly, harmonic projection and coefficient readout give two triangles and `P_C L_(B→C)=S_(B,C) P_B` on all real cochains. The native map and semantic shear agree on harmonic messages and the intrinsic lattice. | Projection covariance for the shear on arbitrary cochains (explicitly refuted), a generally functorial Laplacian, arbitrary-metric reconstruction, a new geometry carrier, or account/key lifecycle policy. |
| Intrinsic harmonic lattice and chosen presentation | Original `IntegralStructure.harmonicOneLattice` and `HarmonicLatticePresentation`; full coupled charts in [CoupledLattice](../lean/HCP/CoupledLattice.lean). | The intrinsic subgroup is `C¹_ℤ ∩ ker Δ`. A chosen full-real-span harmonic presentation can be a sublattice. The coupled graph chart exhausts the original subgroup, agrees with the existing point encoding, and gives an integer basis, rank, discreteness and Mathlib `IsZLattice` after restricting to harmonic space. | A full lattice in the larger cochain space; automatic intrinsic coverage from full real span; or generic adjoint preservation from the integral restriction-map laws. |
| Direct finite encryption and private recovery | Existing `CoupledCiphertext.sampleBytes`, [CoupledDecoding](../lean/HCP/CoupledDecoding.lean) and [CoupledRecovery](../lean/Protocol/Storage/CoupledRecovery.lean). | Actual canonical private-matrix and full-ciphertext bytes feed the rational inverse and integer check. On every byte input the result equals canonical parsing followed by original harmonic-lattice decoding; success for `z` is exactly membership in the original unbounded integer Hodge-encryption language for `z`. The native witness's target uses those same bytes. | Reading a sample's message field, requiring a rotation token, enforcing bounded noise/credential profiles, ciphertext authentication, key generation or full-view security. |
| Coupled native ciphertext transport | Constructed real equivalence in `HCP.CoupledTransport` and exact rational reference algorithm in `HCP.CoupledRational`. | `M_C M_B⁻¹` carries original generated samples with the same integer message and opening coordinates. Executable rational inverse, transport and private coefficient recovery refine the original real operators; identity/inverse/composition and generated-sample integrality are proved. | The strict cochain shear, a norm isometry, a polynomial runtime bound, or a safely public evaluation key. Transport to the known zero presentation reveals coefficients. |
| Native transport scope and token | Constructed codecs in `Ephemeral.ScopeCodec`, `Storage.TransportCodec` and `Ephemeral.TransportToken`. | Canonical original recipient/epoch/context scope and derived rational map; complete scope/token-hash checks, dimensions, roundtrip, injectivity and malformed-input rejection. The source/target matrices are omitted as separate fields. | A key-hiding guarantee for the derived operator, caller authentication, replay prevention, a per-ciphertext/single-use capability, or a protected delivery envelope. |
| Held-token native delivery and retrieval | Constructed `Ephemeral.NativeTransport`, `NativeDelivery` and `Storage.Retrieval.Native` over the existing `ScopedDelivery` receipt. | The receiver executes with held token bytes and canonical ciphertext bytes; retained-base recovery takes its private source presentation explicitly. Contexts and byte bindings retain the original observations, with the full-ciphertext digest checked separately from the exact artifact digest. | Regeneration of the map from both private endpoints at the receiver, cryptographic confinement of copied matrix data, a concrete authentication/channel primitive, or a full-view security theorem. |
| Ciphertext manifest and native history association | Canonical [CiphertextManifest](../lean/Protocol/Storage/CiphertextManifest.lean), separate [NativeManifest.BindsOriginal](../lean/Protocol/Storage/NativeManifest.lean) refinement and actual [Transfer.Native](../lean/Protocol/Transfer/Native.lean) adapter, reusing `SealedManifest` and `TransitionAnchor`. | The raw two-slot seal retains the original exact artifact and selected ciphertext bytes/digest. Its root enters the owned-transfer intent, signing message and packet check. The separate native certificate relates those same bytes and context to the original Hodge observation. On the actual checked transfer, canonical sample-byte equality and private delivery yield the original harmonic message, accepted update and recovery-or-collision result under the same computed history anchor. | Full-ciphertext validity from raw sealing or exact-payload acceptance, a concrete root codec/hash-security proof, authenticated history/availability, a relation from coefficients to catalogue actions, identity privacy or efficient PIR. |
| Typed projection certificates | Current `HardGateCertificate`, `NaturalityGateCertificate` and `CalibratedFinalCertificate` in [Gates](../lean/Proximity/Concrete/Gates.lean). | Retain the exact projection chain and preceding certificate; final separation needs its explicit calibration witness. | Internal invariant-abort behavior, validation of arbitrary received bytes, or the proposition-only legacy `StageAdmissibility` interface. |
| Exact-intent certificate reflection | Generic [Transfer.Certificates](../lean/Protocol/Transfer/Certificates.lean) and constructed [Statement](../lean/Protocol/Transfer/Certificates/Statement.lean), [Native](../lean/Protocol/Transfer/Certificates/Native.lean) and [Projection](../lean/Protocol/Transfer/Certificates/Projection.lean) adapters. | `Statement.withVerifier` executes the selected byte algorithm on the actual encoded intent/metadata/ciphertext subject, with reflexive algorithm agreement. Canonical decoding proves reflection for its declared actual-object meaning. Native certification uses the existing `BindsOriginal`; projection meaning retains the exact record certificate and original input relation. Missing certification after checking is traced to actual backend false acceptance. | A Boolean verifier's soundness, circuit/CRS implementation, extraction/knowledge, or authenticated semantic profile registration. |
| Finite evidence and ordered gate checks | Current [Codec](../lean/Protocol/Transfer/Certificates/Codec.lean), [Calibration](../lean/Protocol/Transfer/Certificates/Calibration.lean), [Evidence](../lean/Protocol/Transfer/Certificates/Evidence.lean) and [Bundle](../lean/Protocol/Transfer/Certificates/Bundle.lean). | Canonical public subjects, rational calibration realization, subject-and-proof leaf hashes, and one immutable seven-entry bundle/root. Hard/naturality/final checks require the same first five/six/seven entries; failed earlier checks reject later operational acceptance. The preferred `Projection.boundConfig` checks all seven computed leaf names/root against the actual existing database; `checked_bound_record` derives `DatabaseBinds` from acceptance. | Certificate truth from hashing, private witness serialization, hash security, or evidence-root/history authentication without their selected binding contracts. |
| Approved finite profile and execution | [Certificates/Profile](../lean/Protocol/Transfer/Certificates/Profile.lean), [Registered](../lean/Protocol/Transfer/PathSignature/Registered.lean) and [NativeRegistered](../lean/Protocol/Transfer/PathSignature/NativeRegistered.lean). | A complete acceptance quorum approves exact descriptor/program/key/CRS bytes. Applicability checks original metadata, parameters, scope/calibration and epoch. The preferred native adapter checks the exact expected program and derives the public key from the existing owner credential, actual context snapshot root and ciphertext digest; the original full message and signature bytes reach the selected parsed verifier. | Discharging source/setup equations without the actual joins below; conversion of legacy authentication; owned ledger finality, credential ownership or secure setup generation. |
| Bounded native credential relation | [NativeRelation](../lean/Protocol/Transfer/PathSignature/NativeRelation.lean) and [NativeProgram](../lean/Protocol/Transfer/PathSignature/NativeProgram.lean). | Concrete private matrix/message/opening/salt bytes with bounded validation; salted source credential, target-presentation and ciphertext names; the same original Hodge sample, typed Helfer equivalence and native full-ciphertext transport. | Instantiation of the generic fingerprint/path-to-isometric-rotation interface, automatic original artifact/lifecycle binding, hiding or individual-owner identity. |
| Adaptive CRS reference and native security reduction | [CRS](../lean/Protocol/Transfer/PathSignature/CRS.lean), [NativeSecurity](../lean/Protocol/Transfer/PathSignature/NativeSecurity.lean). | Response-dependent bounded signing generates its actual query log. `WinningHybrid` uses the actual Boolean fresh-forgery test; it needs no statistical all-events premise. The preferred full-view experiment supplies canonical full target-ciphertext bytes while preserving remaining auxiliary data and execution. Its five terms retain hybrid, extraction failure, original coefficient recovery and two byte-hash collision probabilities. | A concrete CRS/SE primitive, numerical/negligible or PPT theorem, statistical zero knowledge, UC security, or a hardness estimate imported from the older HCP/CVP view. |
| Original native context and setup joins | [NativeContext](../lean/Protocol/Transfer/PathSignature/NativeContext.lean). | Actual credential, target snapshot binding, canonical full-sample bytes and selected-hash agreement derive the challenge key. Actual approved parser results identify the selected setup reference; canonical sample equality identifies the application's released ciphertext. | Derivation of source binding or secure setup from public names, freshness, arbitrary adversary-output matching or primitive security. |
| Native application completion and inherited bound | [NativeApplication](../lean/Protocol/Transfer/PathSignature/NativeApplication.lean). | The selected primitive and existing full-view PMF generate the actual target. Canonical message parsing, challenged signer-key equality and supplied payload proof reconstruct the original packet. Fresh accepted completion implies a win in that same transcript. The preferred `nativeSource_application_bound` consumes original credential/snapshot/sample/hash and setup equations and jointly derives the selected owner-key, released-ciphertext and five-term application bound. Its error budget names that event sum without estimating it. | Translation of arbitrary packet adversaries, all accepted/accepted-invalid transfers being forgeries, removal of policy/compromise/payload branches, numerical primitive estimates or complete storage-view privacy. Other public data belongs in the auxiliary remainder. |
| Finite native sampling | [NativeSampler](../lean/Protocol/Transfer/PathSignature/NativeSampler.lean). | Uniform seed law with cardinality `(2K+1)^(2mn+n+m+1) * 256^ell`, injective private-witness decoding, bounded support and an independent fixed cryptographic-tape law with the original marginals. | Uniform/distinct hash-derived public keys, efficient sampling/runtime refinement, or hardness/confidentiality for a family containing zero messages and degenerate matrices. |
| Original native sampler recovery audit | [NativeRecovery](../lean/Protocol/Transfer/PathSignature/NativeRecovery.lean). | An actual canonical-byte predictor recovers the original scalar coefficient with exact probability `7/9` under the full bound-one seed law, for any salt length and appended independent crypto tape. Known-zero samples with nonzero coexact opening reveal a reused scalar operator. | A theorem attacking every growing-dimensional profile, automatic signature-of-knowledge forgery or a small native recovery bound. |
| Fresh-sign ciphertext candidate | [NativeSignSampler](../lean/Protocol/Transfer/PathSignature/NativeSignSampler.lean). | `C=A diag(k)`, `AᵀA=dI`, message `z=d sign(m)` and correlated opening `u=C sign(m)` give equal canonical ciphertext laws under one fresh uniform sign key. Identity and dense Hadamard examples are constructed; private projection recovers the original message. | The default storage profile, repeated-key/oracle security, hiding of public operator hashes, credential/signature views, public-key encryption or computational hardness. |
| Checked fresh-sign byte recovery | Paper 1 H145, [CheckedRecovery](../lean/Protocol/Transfer/PathSignature/NativeSignSampler/CheckedRecovery.lean). | With fixed public `A,d,a`, `AᵀA=dI` and `d>0`, `recover_eq_some_iff_ciphertextBytes` characterizes all accepted ciphertexts by exact equality to the canonical encryption of the returned message under the supplied sign key. | Ciphertext authentication or validation of the supplied sign key's identity. |
| Fresh-sign key reuse | Paper 1 H146, [Reuse](../lean/Protocol/Transfer/PathSignature/NativeSignSampler/Reuse.lean). | Two canonical ciphertexts under the same sign key reveal the messages' coordinatewise agreement. One known message determines the sign key and the other message. `compatible_message_pairs_card` counts exactly `2^n` ordered message pairs compatible with the two public masks and exact openings. The alternate-key law identifies the valid message for any supplied sign key on one ciphertext. | A probability bound under nonuniform message priors or a protocol key-retirement guarantee. |
| Ciphertext-only guessing for the sign candidate | [NativeSignPrivacy](../lean/Protocol/Transfer/PathSignature/NativeSignPrivacy.lean). | The actual joint law of uniform message and independent fresh key factors into an independent message/ciphertext pair. Every total complete-message decoder succeeds with exactly `2^-n`, also for deterministic ciphertext digests and independently sampled fixed random tapes. For positive `d`, an extractor that may report failure returns the entire correct coefficient vector with probability at most `2^-n`. | Nonuniform or message-dependent auxiliary information, public operator roots, credentials/proofs, reuse/oracle security, or a bound for the reference full-view CRS extractor. |
| Bare operator-hash plaintext testing | [NativeOperatorGuessing](../lean/Protocol/Transfer/PathSignature/NativeOperatorGuessing.lean). | Executable parsing and transpose/parity arithmetic recover the masked signs. The true proposed plaintext produces the actual canonical operator bytes and passes its raw hash; a different accepted guess gives an actual canonical-byte hash collision. | A timed chosen-plaintext game, privacy of the enlarged view or any assertion about a hiding operator commitment. |
| Native transport and coexact refresh | [NativeNoiseRefresh](../lean/Protocol/Transfer/PathSignature/NativeNoiseRefresh.lean). | An actual byte correction adds the target coexact sample for desired-minus-retained openings, giving the exact desired target sample. Ordinary migration equals the fresh-sign sample exactly when openings agree. | Fresh-key sampling, a safe public refresh token, secrecy of the correction, one-use lifecycle or preservation of the fresh distribution by transport alone. |
| Finite-field ciphertext refinement | Paper 1 owns the arithmetic in [NativeCircuit](../lean/Protocol/Transfer/PathSignature/NativeCircuit.lean), [NativeCircuitBounds](../lean/Protocol/Transfer/PathSignature/NativeCircuitBounds.lean), and [NativeCircuitRanges](../lean/Protocol/Transfer/PathSignature/NativeCircuitRanges.lean). | The rank-one arithmetic core and binary range constraints admit explicit honest assignments. Under the prime-field modulus bounds, a satisfying assignment has a unique bounded integer lift obeying the original ciphertext equations. This result supplies the arithmetic component for Paper 2's native proof relation. | Canonical credential, salt, nonce, byte and hash checks, the complete proof backend, and arithmetization of arbitrary real projection certificates remain separate. |
| Canonical private operator commitment | [OperatorCommitment](../lean/Protocol/Storage/OperatorCommitment.lean). | Complete private opening codec on the original matrix packet and separate 32-byte nonce; honest checking, complete-preimage collision alternatives and original snapshot/context-root equations. | A cryptographic hash implementation, collision-resistance or hiding estimate for arbitrary supplied hashes. |
| V2 native witness and actual context | [NativeCommitted](../lean/Protocol/Transfer/PathSignature/NativeCommitted.lean), [NativeCommittedContext](../lean/Protocol/Transfer/PathSignature/NativeCommittedContext.lean). | Complete V2 witness/program/instance checking reuses the original bounded witness and three public names. Exact program approval and the actual V2 parser configure the existing owner checker. Original byte recovery and coefficient-or-complete-preimage/ciphertext-collision results remain on the same geometry. | Reinterpreting V1 raw-hash bytes or its security theorem, new owner/geometry carriers, secure CRS generation or primitive security inferred from approval. |
| Finite public-instance recovery and hiding reduction | [NativeCommittedPrivacy](../lean/Protocol/Transfer/PathSignature/NativeCommittedPrivacy.lean). | Independent uniform message, sign key and 32-byte nonce seeds release the actual V2 instance/ciphertext bytes with fixed independent source credential. The fixed-reference operator-root world has exact `2^-n` recovery; real recovery is at most that plus the explicit chosen-operator test advantage. At positive scale the same bound applies to exact recovery of the whole coefficient vector by an extractor that may report failure. | A small/negligible bound for that advantage, proof/storage transcript privacy, arbitrary auxiliary input, oracle/reuse security, or the unchanged V1 CRS forgery bound. |
| Native recovery in the shared byte random oracle | [OperatorCommitment.RandomOracle](../lean/Protocol/Storage/OperatorCommitment/RandomOracle.lean), [NativeCommittedRandomOracle](../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle.lean). | Complete exact-byte hidden-seed adapter and actual public-only oracle decoder game. Uniform nonce address-hit mass is at most `256^-32`. Independent-table ideal recovery has mass `2^-n`; real recovery of all message bits or, at positive scale, of all coefficients by an extractor that may report failure is at most `2^-n+(q+2)/256^32` for `q` decoder queries plus two honest digest calls. This uses the pinned VCVio HiddenSeed event theorem and one coherent public byte oracle. | Pointwise fixed-hash estimates, concrete hash instantiation, quantum-oracle queries, proof/storage transcripts, reuse/oracle-encryption security or the V1 CRS forgery bound. |
| Fixed-pair distinguishing in the native random oracle | Paper 1 H147, [Indistinguishability](../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle/Indistinguishability.lean). | `guess_probability_le` bounds success at guessing the uniformly chosen member of a fixed message pair by `1/2+(Q+2)/256^32`. The challenge includes the actual V2 instance and ciphertext. The shared cache starts empty, the sign key and nonce are fresh, and the adversary can make `Q` adaptive public byte-oracle queries after release. | Prechallenge oracle queries, repeated-key games, an encryption oracle, or Paper 2's proof and storage transcripts. |
| `SheafBlock` | Planned Paper 2 protocol term; `Protocol.Storage` supplies manifest/checkpoint and conditional anchor endpoints without defining this named type. | Persistent checkpoint record for a fixed context. The proposed public form authenticates artifact and evidence subtrees under one canonical SHA-256 manifest address. The semantic candidate/context/seal join now has source definitions; canonical bytes, backend guarantees and concrete chain inclusion remain open. | `Chain.Block`, a cellular global section, the evidence subtree root alone, or the volatile `SheafState`. |
| `CellularSheaf.IsGlobalSection` | Current Lean identifier; overloaded `Proximity.GlobalSection` names remain a migration item. | A degree-zero stalk assignment in `ker delta0`. Ordinary endpoint-by-endpoint compatibility additionally uses the intended graph/incidence profile. | An arbitrary vertex assignment, account table, block, or accepted degree-one cochain. |
| `AcceptedCommittedOneCochain` | Current Lean identifier. | Paper 2's payload `c` bound to one `SheafStateSnapshot`, with opening `a` and decoded exactness `I.decode c = F.delta0 a`. Raw openings are identified modulo `ker delta0`; modular carries are a separate relation. | The decoded geometric cochain itself, a degree-zero global section, or a uniquely determined opening `a`. |
| `HasPathSpace.Path x y` | Current Lean interface with an opt-in continuous-path adapter; no concrete credential-path generation algorithm. | A typed path witness from representative `x` to representative `y`, intended to remain private at the protocol boundary. | A sampled matrix interpolation, equal public classifier values, or equality of a finite invariant tuple. |
| `PathEquivalent x y` | Current Lean identifier. | Mere inhabitation of `HasPathSpace.Path x y`. | A concrete topological path model or a proved equivalence criterion for runtime objects. |
| `PublicClassifier` / `PublicFiber` | Current Lean identifiers. | The public classifier map and its inverse-image fiber. The typed HCP interface optionally adds `ReflectsHomotopyEquivalence`; with closed-test invariance, its fibers are exactly the declared semantic classes. The admitted two-member family proves this profile. | An automatic converse for arbitrary path spaces, an injective representative identifier, or a determined fixed-coordinate harmonic kernel. |
| `Proximity.Gates.Projection.StateBus` | Current Lean proof object; runtime reset/finalization is pending. | One witness-local nested chain of already-checked cochain, plane, and RS payloads/metric handoffs, consumed by the planned protocol `SheafState`. | The persistent checkpoint store, the finalized `SheafBlock`, or an already implemented lifecycle state machine. |
| `TaskSheaf` | Planned Paper 2 term; no Lean definition yet. | A cellular sheaf over a finite execution slice, with stalks of admissible protocol decisions/evidence. | The Paper 1 HCP sheaf, a quorum certificate, or finality by itself. |
| `degreeOneLaplacian` / (Delta_1) | Current Lean identifier. | The true Hodge operator (delta_0delta_0^ast+delta_1^astdelta_1) on (C^1). | The normalized residual projector or network graph Laplacian. |
| `harmonicOneProjection` / `P_H` | Current Lean definition in `Sheaf/Hodge.lean`; `H = ker Delta_1`. | Orthogonal projection of a degree-one cochain onto the harmonic subspace. It recovers the harmonic message from the constructed Hodge sample. | Applying `Delta_1`, taking `I-P_H`, or measuring distance to the exact-cochain subspace. |
| `kernelNormalizedDegreeOneLaplacian` | Current Lean identifier. | (I-P_{\ker\Delta_1}), sharing (Delta_1)'s kernel but generally not its scale or spectrum. | The true Hodge (Delta_1) without a flat-positive-spectrum hypothesis. |
| `exactDistance` / decoded exactness residual | Current Lean definition in `Sheaf/Distance.lean`; `Context.decodedDistance` applies it after the actual decoder. | Paper 3's Euclidean source score to `im delta0`; Paper 2 supplies the original decoder/context. Its zero locus is decoded exactness, namely `Context.Accepted` in that bound context. | The harmonic component, the full-sample score `norm((I-P_H)b)`, or pair Hamming distance. |
| `networkLaplacian0` | Planned protocol term; no Lean definition yet. | Optional degree-zero graph/connectivity operator used by protocol policy. | Paper 1's hidden degree-one Hodge operator. |
| `GrassmannianPlucker.Concrete.ProjectiveShadow` | Current Lean quotient carrier. | Exterior coordinates modulo nonzero real scaling, including the zero orbit. Paper 3 supplies the concrete full-point reconstruction; the intended locus still requires genuine nonzero decomposable frame data. Alternative framed systems retain their declared soundness conditions. | A bundled projective variety, a constructed moduli stack, or a validity guarantee from the raw quotient type alone. |
| `PluckerCochain.PublicBinding.HashedPluckerShadow` | Current Lean semantic record. | Paper 2's mathematical shadow/digest/binding record, consuming Paper 3's full-point reconstruction when that exact shadow is released. | A digest-only wire format or automatic concealment of the full harmonic subspace. |

## Verified Categorical Register

This register owns the status of the objects and arrows used in categorical
diagrams. Archived categorical diagrams and cross-language plans are historical
references. The rows below state the current mathematical objects and arrows;
they do not assert a constructed presentation stack or executable refinement.

### Objects

| Object | Lean owner and status | Exact scope |
|---|---|---|
| `OrientedTwoComplex` | Current structure in `lean/Sheaf/CellComplex.lean`; its boundary-square equation is a field. | Finite vertex, edge, and face carriers with signed incidences through degree two. It is not presently packaged as a Lean face-poset category. |
| `CellularSheaf` | Current structure in `lean/Sheaf/Cellular.lean`; square-zero is proved from its data. | A finite coordinate cellular sheaf with stalk dimensions and maps on the 0/1/2 truncation. It records the needed functor-composition law directly; it is not presently a `CategoryTheory.Functor`. |
| `C0`, `C1`, `C2` | Current Lean abbreviations derived from `CellularSheaf`. | Finite Euclidean cochain carriers. |
| `harmonicOneSubspace` | Current Lean definition in `lean/Sheaf/Hodge.lean`. | The kernel of the true degree-one Hodge Laplacian of one concrete cellular sheaf. |
| `HodgeCoord(W) = W × Wᗮ` | Current objectwise model in `HCP.hodgeDecompositionEquiv`. | Harmonic data together with its orthogonal noise coordinate. The source includes noise; this is not a bijection from harmonic plaintexts alone. |
| `HCPBridge.Realization` | Current Lean interface in `lean/HCP.lean`. | Joins a Helfer interpretation, representative-indexed Laplacian, public classifier, matrix-level public projection, and their factorization laws. No concrete adapter from every `CellularSheaf` to this interface is yet bundled. |
| `FiberSystem` | Current interface in `lean/Axioms/Fibration.lean`. | A dependent family with transport along supplied hidden paths. Its path transport is not a cellular restriction map. |
| Root-level `Fibration` in `lean/Hardness.lean` | Supporting categorical structure outside the selected HCP/CVP claims. | A category over a base equipped with a bundled Grothendieck-fibration instance. Its tagged-copy lemmas do not constitute the HCP realization, a presentation stack or descent. |
| `HCPBridge.Observation` | Current Lean abbreviation. | The public pair `(p, b)` of classifier value and raw cochain. |
| `HiddenHodgeWitness` | Current Lean structure. | A private representative `x` satisfying `classifier(x) = p` for a public observation. |
| `SheafStateSnapshot` and `AcceptedCommittedOneCochain` | Generic interfaces in `lean/Sheaf/Commitment.lean`; the coupled operator-opening and context-root refinement is constructed. General snapshot authentication and payload-wrapper security retain their own contracts. | An immutable sheaf-bound snapshot handle and an accepted exact `C¹` payload bound to it. |
| `HistoryBindings` / `TransitionAnchor` | Current definitions and conditional theorem endpoints in [Storage/Anchor.lean](../lean/Protocol/Storage/Anchor.lean). | An actual candidate, original storage interpretation/artifact and exact sealed manifest, joined under a manifest-inclusion profile indexed by the candidate, context, ordered leaves and roots. Accepted exactness is derived from existing evidence. No concrete hash, storage availability or dynamic geometry is supplied. |
| `ProjectionAnchor` | Current definition and conditional theorem endpoints in [Storage/ProjectionAnchor.lean](../lean/Protocol/Storage/ProjectionAnchor.lean). | Specializes the anchor to an existing `SealedProjection` with its exact final prefix and explicit inclusion of the actual gate database under the same candidate's evidence root. Generic slot completeness alone does not supply these joins. |
| `OracleEta1`, `OracleEta2`, `OraclePipeline` | Current proposition-bearing protocol interfaces in `lean/Axioms/OracleModality.lean`. | They name oracle/node obligations. Despite historical comments, Lean does not define source/target categories, functors, or natural transformations for them. |
| `LedgerState` | Current Lean structure in `lean/Chain.lean`. | A ledger state acted on by explicit update functions. No categorical colimit or universal property is formalized. |
| `TaskSheaf` | Planned Paper 2 object; no Lean definition. | A possible sheaf over a finite execution slice. It is not the Paper 1 HCP sheaf, a quorum certificate, or finality. |

The current protocol/calibration object families additionally include:

| Object family | Owner/status | Exact scope |
|---|---|---|
| `OpenManifest`, `SealedManifest`, `PersistenceReceipt`, `Checkpoint`, `SealedProjection` | Paper 2 constructed/conditional records in `Protocol/Storage/{Checkpoint,Projection}`. | Exact context/list/root and predecessor identities; local consumption needs the matching receipt, not a global erasure or durability theorem. |
| `ValueModel`, `ResourceFlow`, `State`, `Action`, `Candidate`, `Policy`, `Execution` | Paper 2 ledger construction in `Protocol/Ledger/`. | Computed resource transition and conditional conservation/replay laws; catalogue value is not a cochain coordinate. |
| `Committee`, `VoteTarget`, `AuthenticatedVote`, `QuorumCertificate` | Paper 2 committee and quorum construction in `Protocol/Consensus/`. | Registered positive weights and one complete proposal. The outer ballot adds the consensus round and phase while preserving the original target. |
| `RoundJournal.Reachable` and `RoundJournal.trace` | Paper 2 [compact signer model](../lean/Protocol/Consensus/RoundJournal.lean). | Staging alone cannot lock a target. `Reachable.replay` derives checked histories, `lock_eq` matches the current lock on fresh slots, and `retained` and `switched` recover the supporting certificates. Authenticated release origins and the fault bound are additional premises for a common trace. The [runtime comparison](../runtime/vertra-consensus/test_journal.py) samples one execution. |
| `RoundReplay.Trace` and `CertifiedPrefix.Certified` | Paper 2 safety results in [RoundReplay](../lean/Protocol/Consensus/RoundReplay.lean) and [CertifiedPrefix](../lean/Protocol/Consensus/CertifiedPrefix.lean). | A common replay trace and verified observations under the strict fault bound yield agreement across rounds at a height. Applying this at each shared height yields a prefix of targets. Checking a bundle alone does not establish the honest journals. |
| `RoundProgress.Run.Favorable` | Paper 2 [conditional schedule](../lean/Protocol/Consensus/RoundProgress.lean). | A responsive quorum including the proposer enters by `S` with fresh slots and a common acceptable proposal. Given valid emitted signatures, buffered delivery within `D`, work within `P` per stage and expiry strictly after `S + 4P + 3D`, each participant checks both certificates and decides by that bound. The proof does not show how peers reach the required round. |
| `RoundOpportunity.Window.progress` | Paper 2 [rotating proposer](../lean/Protocol/Consensus/RoundOpportunity.lean). | Among three honest responders a highest lock holder has a turn within three advances. Its own checked prevote evidence suffices for the other locks under the stated retention and quiet-interval conditions. Timing starts at the selected turn. |
| `RoundChange.opportunity_spec` and `progress` | Paper 2 [bounded changes](../lean/Protocol/Consensus/RoundChange.lean). | Assume room for the wire rounds and at most `B` distinct responder precommit rounds in `[b,b+3B+3)`. Scanning triples produces a compatible turn by `b+3B+3`. A new run can start from its checked prefix under the service and retention premises. The cut is a proof construction. Live signers cannot erase reservations. |
| `RoundProposal.Covers` and `progress` | Paper 2 [current proposer](../lean/Protocol/Consensus/RoundProposal.lean). | In the actual full journals, each current lock has a checked earlier prevote certificate at least as recent in the proposer's inbox. A certificate of maximum round covers them all. A tie gives the same target by quorum intersection. `Disseminated.ready` derives coverage and freshness from matching reachable states, fresh cursors and delivery of active backing certificates. `one_of_two` guarantees proposer membership only. |
| `RoundEntry.timeout_skew` and `ready_after_timeout` | Paper 2 [entry and summary delivery](../lean/Protocol/Consensus/RoundEntry.lean). | When the fourth proposer is silent, initial skew `S` and advance overrun `R` bound the next skew by `J = S + R`. Each nonempty local pool contributes one newest checked earlier certificate. If preparation plus processing takes at most `A`, transmission at most `D` and the proposer gathers for `G ≥ J + A + D`, these summaries cover the locks. Early arrivals are buffered and ties at the cutoff are processed before selection. |
| `RoundEntry.progress_after_timeout` | Paper 2 [checked decision](../lean/Protocol/Consensus/RoundEntry.lean) and [operator comparison](../runtime/vertra-consensus/entry.py). | Allow `W` for the missed turn, `P` per local voting stage and `T > J + G + 4P + 3D` from each responder’s successor entry. With the remaining service assumptions, all three check both quorums and decide by `W + J + G + 4P + 3D` from first entry to the missed turn. The local comparison uses `W = T`. Incomplete evidence cannot establish a deadline. |
| `RoundCatchup.Second.unique`, `Exit.witness` and `Path.backing` | Paper 2 [authenticated jumps and signer extensions](../lean/Protocol/Consensus/RoundCatchup.lean). | The second-highest report across distinct senders fixes one destination. A report can justify advancing the cursor, never a change of vote. In the four-key profile an honest responder has reached at least the destination. Earlier lock evidence remains in the final files and replay journal even after replacement of the active lock. The [funded capture](../runtime/vertra-consensus/entry_journal.py) and [journal reader](../runtime/vertra-consensus/Journal.lean) test a single history. |
| `RoundCatchup.Routes.interval`, `ready`, `progress` and `progress_after_outsider` | Paper 2 [finite paths to a common turn](../lean/Protocol/Consensus/RoundCatchup.lean). | For initial entries by `S`, between `m` and `n` timeouts and up to `k` jumps, the common turn starts in `[L,U]` with `L=mW` and `U=S+n(W+R)+k(min(W,F+D)+R)`. Both jump reports are sent by local entry plus `F`, reach verified receipt within `D` and trigger the jump by local timeout. Use `J=U−L` for gathering and voting. A final silent outsider adds `W` to `L` and `R` to `J`. Checked progress still requires service at the selected turn. |
| `RoundHeal.Healing.overlap`, `reservations`, `ready` and `progress` | Paper 2 [staggered restart](../lean/Protocol/Consensus/RoundHeal.lean). | Let `B = S + F + Dc + R` cover reopening, waiting to emit after both endpoints reopen, verified report delivery and local advance. With the stated report restrictions and `B + E < W`, entry precedes the initial alarms. Closing skipped turns preserves the earlier choices. For timer error `E`, require `B + A + D + E ≤ G` and `B + G + E + 4P + 3D + E < T`. The decision bound under the remaining journal, delivery and service premises is `B + G + E + 4P + 3D`. |
| `RoundStair.Scenario.convergence` and `progress` (H190) | Paper 2 [two successive jumps](../lean/Protocol/Consensus/RoundStair.lean). | The lagging responder needs a retained earlier report for the second threshold crossing. A delayed copy from the middle round cannot substitute for a new future report. With `J = F + Dc + R` and `U = S + W + E + R`, the stated alarm, journal, gathering and service conditions give a deadline of `U + J + G + E + 4P + 3D` from the first reopen. The clock and authenticated reports are inputs. |
| `RoundShared.Window.convergence`, `Window.progress`, `expired_before_offer` and `no_decision` (H192) | Paper 2 [shared timer settings](../lean/Protocol/Consensus/RoundShared.lean). | On the feasible schedule the middle responder reopens at zero and reaches the final round by `U = W + E + R`. Under the report, journal, service and residual-time conditions all three decide by `U + J + G + E + 4P + 3D`. In the separate three-emitter failure case, equality at expiry loses the leading responder’s vote. A later round is outside that conclusion. |
| `RoundBuffered.Window.progress` (H194) | Paper 2 [recovery with a buffered offer](../lean/Protocol/Consensus/RoundBuffered.lean) and [funded checks](../runtime/vertra-consensus/funded_entry.py). | The isolated prevote at five survives advancement. With the round-six proposal and vote already buffered, the third entry occurs by `J` and the remaining two voting exchanges and local checks finish by `U = J + 3P + 2D` from validator 2's entry into six. The bound from its entry into five is `W + E + R + U`. This schedule requires the stated clock, report, service and timer-reset bounds. |
| `HeightIsolation.check_unchanged`, `recheck_required`, `catchup_iff` and `buffered_successor` (H196) | Paper 2 [separation across heights](../lean/Protocol/Consensus/HeightIsolation.lean) and [peer scope](../runtime/vertra-consensus/peer.py). | A reused share in a successful check needs verification on the current message. A prior frame fails the fixed-width height check even if all digests coincide. Under H194, certification of the two-target list still requires a new height-two certificate. |
| `RoundRejoin.unchanged`, `jump_one`, `rejoin` and `same_prevote` (H197) | Paper 2 [restart before voting](../lean/Protocol/Consensus/RoundRejoin.lean) and [committed guard](../runtime/hcp-relay-keys/src/round/series.rs). | Repeating a report cannot supply the second sender. The first qualifying pair closes only round zero. Reopening the same idle signer preserves the first reservation under the stated assumptions. |
| `RoundResend.retry_after_timeout`, `exact_retry`, `support_iff` and `duplicate_rejected` (H198) | Paper 2 [retry after reservation](../lean/Protocol/Consensus/RoundResend.lean) and [ballot checker](../lean/Protocol/Consensus/RoundBallot.lean). | Given faithful recovery and a fixed deterministic signer, a retry reproduces the reserved share. Only its original voter, round, phase and target can gain support on receipt. |
| `RoundHandoff.partial_delivery`, `quorum_iff`, `certificate_iff` and `certificate_catchup` (H199) | Paper 2 [retry after one delivery](../lean/Protocol/Consensus/RoundHandoff.lean). | The first receiver retains its entire table. The second gains only the missing vote. Matching support from the remaining registered voters suffices for equivalent quorum judgments. The concrete certificate also requires their specified signatures and a strict quorum. |
| `RoundPrecommit.recovered_lock`, `exact_retry`, `prevote_check_unchanged`, `partial_delivery` and `no_quorum` (H200) | Paper 2 [locked precommit retry](../lean/Protocol/Consensus/RoundPrecommit.lean). | Faithful recovery and file retention preserve the checked lock evidence. The same signed precommit can reach the two receivers in different frames. Its insertion adds only the missing precommit and leaves all prevote checks unchanged. |
| `Owned.Precommit.checked_exchange`, `outer_iff`, `certified_exchange` and `extends_parent` (H201) | Paper 2 [certifying the checked payment](../lean/Protocol/Transfer/Owned/Precommit.lean). | Under verified delivery and the runtime contract, all three views certify the same checked successor. The first certificate and trusted checkpoint give the block and state links for the two-target prefix. |
| Successive full restores | Paper 2 [history benchmark](../runtime/vertra-consensus/history.py) and [series reader](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean). | Four guarded signers provide both round-zero certificates at each height. A single warm reader restores each prefix into a different genesis store after all writers exit. The report measures exported bytes and the restore command, including verification and publication. It supplies no network throughput or consensus timing claim. |
| Series `anchor`, `export-suffix` and `restore-suffix` | Paper 2 [series reader](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean) and [mirror inventory](../runtime/vertra-consensus/bundle.py). | The 32-byte token binds committee, exact checkpoint and every ordered certificate pair after full local replay. The reader checks the prior pin, local objects and token, verifies a strict ordered extension under the target pin and replays every new transition and both certificates. The mirror inventory selected by `--after-height` carries no token. Keeping the token independently is an operator obligation. |
| `Recovery.choose`, `Attempts.at_most_once` and `Attempts.acknowledged` | Paper 2 [publication and confirmation](../lean/Protocol/Storage/PublicStack/Recovery.lean) and [`recover-suffix`](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean). | One fixed request can change the pointer at most once. A reply implies one activation at the target. This assumes atomic replacement, intact objects and no intervening tip change. Under the writer lock the reader verifies the extension at the predecessor or replays the active target locally, checking the old token and exact predecessor. Equal roots and unrelated tips fail. The `--recovery NEW_REPORT.json` process exits give no power-loss guarantee. |
| `Pieces.Fetch.complete`, `remaining`, `join` and `never_intermediate` (H191) | Paper 2 [bounded recovery](../lean/Protocol/Storage/PublicStack/Pieces.lean) and [mirror client](../runtime/vertra-consensus/pieces.py). | From an empty cache the verified payload equals the size of the distinct required pieces plus discarded bytes at completion. With no further losses, each surviving piece saves its length. Reassembly preserves repeated occurrences. Two strict extensions compose in order. For a fixed atomic publication request an intermediate root distinct from both endpoints cannot become active. Metadata, failed frames, digest binding, storage durability and availability fall outside the payload theorem. |
| `PieceBudget.Run.account`, `complete`, `can_finish` and `insufficient` (H193) | Paper 2 [fixed allowance](../lean/Protocol/Storage/PublicStack/PieceBudget.lean) and [reader counter](../runtime/vertra-consensus/budget.py). | Charges equal the inventory length plus distinct surviving bytes, lost verified bytes and forfeited reservations. Assuming bounded nonempty pieces, an ideal continuation with no further loss or failure exists exactly when the remaining budget covers all missing distinct bytes. Later losses and failures cannot repair a shortfall. Availability, physical network costs and coordinated counter rollback are outside the model. |
| `PieceBudget.Run.interrupted`, `exact_after_exit`, `short_after_exit` and `refuse_last` (H195) | Paper 2 [forfeiture and last reservation](../lean/Protocol/Storage/PublicStack/PieceBudget.lean) and [routed test](../runtime/vertra-consensus/routed_recovery.py). | One lost reservation from an empty cache raises the ideal completion cost by its length. The exact allowance permits a zero-balance finish. One byte below that amount, a cache holding every distinct piece except the last cannot afford the remaining lookup. The fixture checks the refusal again in another process under the original pins and token. |
| Projection certificate and evidence database | Paper 2 retains `Proximity/Concrete/{Gates,GateEvidence}` and adds `Transfer/Certificates/{Evidence,Bundle,Projection}`; Paper 3 owns the mathematical comparisons. | The mathematical predecessor certificate is retained exactly, including chosen chart/metric functions. The legacy `SlotBinds : EvidenceSlot → Prop` remains slot-only; the separate finite database guard derives actual byte/digest/root equations on that same database from operational acceptance. The bundle check also establishes every required prior Boolean verification; declared-statement truth still requires exclusion of backend false acceptance. |
| Proof/SNARK/compression/observation/verifier/runtime envelopes | Paper 2 contracts in `TCB/` and `Axioms/ZKP`. | Legacy well-formedness includes truth; concrete byte verification and numerical security require the actual primitive profiles. |
| `SourceValidityModel`, `SourceToSourceCalibration`, `SourceToCodeCalibration`, `EvaluationProjection` | Paper 3 mathematical interfaces in `Proximity/Application/`. | Original source/validity/metric and exact extraction with explicit direction/scale; Paper 2 supplies its construction/profile and consumes these laws. |
| Full-point reconstruction and exact-component source obstruction | Paper 3 auxiliary mathematics in `Proximity/Concrete/GrassmannianPlucker/Reconstruction`, `TCB/PluckerObservation`, `Sheaf/ObservationQuotient`. | §§7.1/7.3, outside the coding and application selections. The residual obstruction requires a nonzero coexact direction and does not apply that premise to the `delta1=0` systematic source. |

### Morphisms and derived maps

| Map or relation | Lean owner and status | Exact scope |
|---|---|---|
| `restrict01`, `restrict12`, `restrict02` | Current fields of `CellularSheaf`; `restrictionComp` supplies the incident-flag composition law. | Face-to-coface linear stalk maps. They are not hidden-path transports. |
| `delta0 : C0 → C1`, `delta1 : C1 → C2` | Current definitions; `delta1_comp_delta0` is proved. | Cellular coboundaries assembled from incidence signs and restrictions. |
| `delta0.adjoint`, `delta1.adjoint` | Mathlib adjoints used in `lean/Sheaf/Hodge.lean`. | Metric-dependent reverse maps, not additional sheaf restrictions. |
| `degreeOneLaplacian` | Current derived endomorphism with Hodge properties proved. | `delta0 ∘ delta0* + delta1* ∘ delta1` on `C¹`. |
| `hodgeDecompositionEquiv`, `encrypt`, `split`, `decrypt` | Current definitions and inverse/recovery theorems in `lean/HCP.lean`. | The pointwise equivalence `W × Wᗮ ≃ C¹`; decryption is the `W` coordinate. |
| `operativeHarmonicComponent` / `operativeTarget` | Current definitions and theorems in `lean/HCP.lean`. | The unique target `P_{ker Delta_x}(b)`, not an arbitrary harmonic cochain. It is an idempotent projection; under isometric presentation transport its components satisfy the naturality square. |
| `PublicClassifier.π` and `PublicFiber` | Current Lean function and set fiber in `lean/Axioms/HelferFOL.lean`. | A classifier and its inverse-image fiber. No quotient universal property is assumed. |
| `FiberSystem.transport` | Current path-indexed interface map in `lean/Axioms/Fibration.lean`. | Dependent transport between fibers over hidden representatives, distinct from `restrict01`/`restrict12`. |
| `IsometricCochainEquiv.degreeZero/One/Two` | Current concrete sheaf transport in `lean/Sheaf/Equivalence.lean`. | Degreewise isometries commuting with both coboundaries; adjoint, Laplacian, and harmonic-subspace transport are proved. |
| `IsometricPresentationEquivalence.transport` | Current matrix-level HCP transport in `lean/HCP.lean`. | An isometry with Laplacian naturality. Harmonic-subspace and operative-projection naturality are proved; a category/functor/`NatIso` package is not yet defined. |
| `CellularSheaf.Morphism` and `mapC0/mapC1/mapC2` | Current definitions in `lean/Sheaf/Morphism.lean`; `mapC1_delta0` and `mapC2_delta1` are proved, and identity/composition are bundled. | Same-base stalkwise natural transformations and their induced cochain maps. This remains distinct from pullback/pushforward along topology maps and from the global Hodge-projection square. |
| `applyTransaction`, `applyBlock` | Current functions in `lean/Chain.lean` with freshness/monotonicity consequences. | Ledger updates, not colimit arrows by virtue of their names. |
| `TransitionAnchor.accepted`, `snapshot_root_matches`, `manifest_anchored` and quorum adapters | Conditional theorem endpoints in `Storage/Anchor.lean`. | Derive same-payload exact acceptance, snapshot/root inclusions and the matching quorum's manifest reference from actual-object equalities and supplied authentication relations. Accepted anchors have zero decoded exactness distance; this does not instantiate a positive-radius source profile. |
| `CiphertextManifest.ciphertext_named`; `NativeManifest.ciphertext_bound`; `NativeAnchored.message_eq_of_bound_sample`; `Config.nativeBinding`, `CheckedTransfer.native_history_recovery` | Raw manifest and selected native refinement/retrieval endpoints in [CiphertextManifest](../lean/Protocol/Storage/CiphertextManifest.lean), [NativeManifest](../lean/Protocol/Storage/NativeManifest.lean), [NativeAnchored](../lean/Protocol/Storage/Retrieval/NativeAnchored.lean) and [Transfer.Native](../lean/Protocol/Transfer/Native.lean). | Raw sealing derives directory membership for arbitrary bytes. Separate `BindsOriginal` and canonical sample-byte equality identify the original observation/message on that seal. The checked-transfer adapter retains its actual intent root, original artifact, computed history inclusion and accepted update while composing recovery/collision under canonical-token and byte-availability premises. |
| `ProjectionAnchor.exact_prefix_anchored`, `word_matches_candidate`, `gate_database_included` | Conditional theorem endpoints in `Storage/ProjectionAnchor.lean`. | Carry the same original payload/RS word, exact final prefix leaves and actual gate database into the candidate's authenticated references. The existing far theorem retains its original premise; roots remain distinct and inclusion needs runtime refinement. |
| Historical `η₁`, `η₂` diagrams | Interface-only analogy around `OracleEta1` and `OracleEta2`. | Do not call these natural transformations until categories, functors, components, and naturality laws are supplied. |

## Ownership Layers

| Layer | Meaning | Examples |
|-------|---------|----------|
| Theorem-owned | Lean proves the statement directly. | `Heyting3` residuation, Hodge/CVP statements, spectral classification lemmas |
| Interface-owned | Lean names the obligation; implementations supply witnesses or evidence. | hidden fibration assumptions, oracle modality, stage admissibility |
| Runtime-owned | A future executable backend must refine the specified objects and checks; archived prototypes are historical. | Canonical bytes, authenticated roots, primitive verification and atomic application |
| Policy-owned | Node behavior after a judgment. | `Boundary` → hold/re-evaluate, slashing, mempool retry |
| Concept-owned | Architecture described but not yet formalized. | future fuzzy/L-fuzzy approximation layer, verified extraction |

Internal hard gates describe an intended local abort policy during key
generation, encryption or decryption when an invariant fails. The compatibility
and `StageAdmissibility` interfaces contain proposition-level obligations;
executable guards and their refinement remain open. External acceptance checks
received bytes under the selected codec and verifier. Existing typed mathematical
certificates retain the projection-chain facts independently of these roles.

The finite certificate subject identifies the original intent and metadata,
context/manifest reference, ciphertext digest, selected public profile, claim
and optional rational calibration. Public subject and proof bytes are encoded
separately from private witnesses. The root commits all seven raw subject/proof
entries; it does not certify their truth. Verification of the hard, naturality
or final prefix establishes every earlier Boolean check on that same immutable
bundle. Failed earlier checks reject the actual later operational checker.
The preferred `Projection.boundConfig` also checks the actual retained record's
database against every computed leaf digest and the root; successful checking
derives `DatabaseBound` for that exact parsed bundle and record.

`Statement` constructs the intended byte predicate and proves its canonical
encoding reflection. `Native` instantiates it with the existing original HCP
observation binding. `Projection` identifies the exact retained certificate,
including its chosen chart and metric functions. The original `Storage.Projection.Input` connects the
chain to the same cochain/context. The final statement additionally requires
the rational descriptor to realize all four actual real calibration values.

The selected profile approval now authenticates exact public descriptor,
program, verifier-key and CRS bytes through the existing complete-proposal
quorum. The registered owner checker rejects inapplicable epochs/metadata/scopes
or failed parsing, and then executes those actual parsed objects. Approval is
not a state update, finality or evidence of honest setup generation. The
program's refinement to the intended semantics remains explicit.

The bounded native witness uses integer source/target matrices, message,
openings and salt. Its existing typed Helfer equivalence and full native
transport are separate from the generic `HasPathSpace`/isometric realization
interface. It does not automatically construct an original bound observation
with accepted artifact and lifecycle data.

The CRS construction composes supplied setup/prover/verifier/simulator/extractor
algorithms. Its bounded adaptive interpreter generates actual query histories;
the conditional native forgery bound has five terms: transcript hybrid,
extraction failure, original coefficient recovery, snapshot collision and
ciphertext collision. The preferred `fullViewExperiment` concretely supplies
the canonical full target ciphertext to the adversary alongside its public
credential and commitments. It preserves the remaining auxiliary input, PMF,
adversary, setup and random tapes, and has the same five-term bound. The
earlier `(class,b)` ambiguity or explicit-lattice CVP comparison supplies no
small recovery bound for this richer view.

The native snapshot join uses the existing
[CoupledBinding](../lean/Protocol/Storage/CoupledBinding.lean)
`BindsSnapshot` profile and `context_root_eq`: the canonical target-matrix
hash is the original context snapshot root under that profile. The canonical
sample-byte equation similarly identifies the ciphertext digest. These are
actual context conditions when applying the sampled theorem, alongside the
selected setup/reference and owner-credential equality.

A secure primitive implementation, its quantitative security estimates,
complete hash/range/byte circuit refinement, semantic setup verification and
authenticated inclusion of the computed database root remain obligations.
A declared intended predicate alone does not prove Boolean soundness or
knowledge. Profile-selected requirements still allow an exact native context
without a calibrated far-region certificate.

## Boundary Is Not Implication

The clearest example is the spectral boundary case.

```text
SpectralJudgment.Boundary → Heyting3.Undetermined
SpectralJudgment.Boundary → ConsensusAction.Hold
```

The first map is a public truth collapse. The second map is node policy. Neither
changes the Heyting implication table. In the verified three-element Heyting
chain, implication is residuated, so:

```text
Undetermined ⇒ Invalid = Invalid
```

That does not mean a boundary block is immediately rejected. Rejection/holding is
owned by `ConsensusAction`, while implication is owned by the Heyting algebra.

## Why This Matters

This distinction prevents category errors during verification:

| Do say | Do not say |
|--------|------------|
| Lean proves the public Heyting collapse is residuated. | Runtime hold/retry is Heyting implication. |
| The oracle classifies raw spectral evidence into protocol judgments. | The oracle exposes the hidden fibration or Laplacian. |
| Boundary is non-final and policy-held. | Boundary is logically valid or logically invalid. |
| Executable refinement and primitive security require their own exact-object proofs. | Lean verifies the archived prototypes or a complete cryptographic protocol. |

This follows the same discipline as semantic-accounting approaches to large
formal catalogs: coverage, executable semantics, extensional semantics, and
runtime ownership should be tracked separately rather than collapsed into one
badge.
