# Homotopical Encryption

Harmonic-lattice encryption, exact private recovery, and the Harmonic Cochain
Problem (HCP), formalized in Lean.

HCP asks for the harmonic cochain selected by a private Hodge operator,
given the ciphertext and the public homotopy class. In Paper 1's
positive-scale fresh-sign family, an ideal solver for the closest vector
problem (CVP), given the ciphertext and the generating lattice basis,
returns that cochain as the unique closest point. The decoder reads the
message bits from the signs of its information coordinates.

At fixed public parameters, $2^n$ keys × $2^n$ messages give
$2^n$ ciphertexts × $2^n$ key–message pairs per ciphertext.
Each ciphertext admits one message per key. Each key gives a different lattice.
Their unique closest points are distinct and equidistant from the
ciphertext. For independent uniform keys and messages, all $2^n$ points
are equally likely given the ciphertext and public class, even if the
decoder sees every CVP answer. **Supplying the generating basis raises
optimal recovery success from $2^{-n}$ to $1$, an exact $2^n$-fold gap.**
[Ciphertext recovery probability](lean/Protocol/Transfer/PathSignature/NativeSignPrivacy.lean) · [Recovery with the generating basis](lean/HCP/CoupledRecoverySeparation.lean)

In the one-use experiment the operator commitment is also public and its
uniform 256-bit nonce stays private. Even with the same CVP solver fixed
before the experiment, a public decoder making at most $Q$ adaptive queries
to the byte random oracle after release recovers the message with probability
at most $2^{-n}+(Q+2)2^{-256}$. [One-use recovery theorem](lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle.lean)

Start with the [illustrated abstract](https://what-social-construct.github.io/homotopical-encrypt/), [Paper 1 manuscript](papers/paper1/main.pdf),
[challenge statements](#paper-1-challenge-statements) or
[core Lean construction](#reading-the-construction). The
[shared parity register](SEMANTIC-PARITY.md) maps statements to their canonical
proofs, and the [source ledger](docs/SOURCE_LEDGER.md) indexes the literature.

## The construction

In the coupled cellular family, a private integer matrix
$B\in\mathbb Z^{m\times n}$ determines the stalk maps, Hodge operator and
intrinsic harmonic lattice

```math
\Lambda_B=\{(0,z,Bz):z\in\mathbb Z^n\}\subseteq\ker\Delta_B.
```

Encryption adds exact/coexact Hodge noise to the harmonic message:

```math
\mathrm{Enc}_B(z,a,u)=(a,z-B^{\mathsf T}u,Bz+u).
```

The private decoder recovers $z$ exactly. Canonical private-matrix and
ciphertext bytes feed an executable rational algorithm, proved equal to
parsing followed by the original harmonic-lattice decoder on every byte
input. All layers use the same sheaf, integral structure and intrinsic
lattice derived from $B$ in the fixed scalar Euclidean profile.

## Paper 1 challenge statements

The Palomar comparator checks ten main results and six supporting theorems
across all four numbered sections. In the fresh-sign comparisons, the public
matrix satisfies $A^{\mathsf T}A=dI$ with $d>0$, and the opening coordinate $a$
is fixed. The recovery experiments draw the $n$-bit key and message independently
and uniformly.
[Lean statements](lean/Palomar/PaperOne/Mechanism/Challenge.lean) · [Section crosswalk and proofs](lean/Palomar/PaperOne/Mechanism/README.md)

| Section | Main theorem | Statement |
|---|---|---|
| §1 | `uniqueHodgeDecomposition` | For finite real cochain spaces with $d_1d_0=0$, every cochain has a unique decomposition into pairwise orthogonal harmonic, exact and coexact components. |
| §§2–3 | `samePublicHomotopyClass` | At fixed dimensions the coupled cochain complexes are isomorphic. They give the same public class under the tests for nonzero cohomology in each degree. |
| §§2–3 | `publicObservationHasDistinctOperativeTargets` | Two rank-one encryptions of $+1$ and $-1$ give the same ciphertext cochain and public class. Their private Hodge projections recover different harmonic cochains. |
| §3 | `privateProjectionRecoversMessage` | For every integral coupling $B$ and opening $(a,u)$, private Hodge projection sends $(a,z-B^{\mathsf T}u,Bz+u)$ to $(0,z,Bz)$, recovering the original coefficients $z$. |
| §§3–4 | `key_message_ciphertext_partition` | $2^n$ keys × $2^n$ messages give $2^n$ distinct ciphertext byte strings × $2^n$ generating pairs per string, one per key. |
| §4 | `exact_recovery_comparison` | Given the generating basis, one ideal CVP answer recovers every message bit. At the same ciphertext, a public decoder given all candidate bases’ answers has optimal recovery probability $2^{-n}$. |
| §§3–4 | `sharp_disclosure_probability` | At a fixed ciphertext, if a deterministic key disclosure takes $M$ distinct values, the optimal probability of recovering the entire coefficient vector is exactly $M/2^n$. |
| §4 | `squaredCost_eq_residual_add_error` | All compatible lattices have minimum squared distance $a^2+d(d+1)n$. In each lattice, the excess squared distance at coefficients $w$ is $(d+1)\sum_i(w_i-z_i^*)^2$, where $z^*$ is its minimizing coefficient vector. |
| §4 | `subsetSum_iff_parityTarget` | The constructed graph lattice has a point within squared distance $n$ of the parity target exactly when a subset of the $n$ input weights sums to the specified value. |
| §§3–4 | `canonical_recovery_le` | Publishing the V2 instance and ciphertext, while keeping a uniform 32-byte nonce private, gives full-message recovery probability at most $2^{-n}+(Q+2)2^{-256}$ for a decoder making at most $Q$ adaptive byte-oracle queries after release. |

The comparator also checks **six supporting theorems**.
[Comparator configuration](lean/Palomar/PaperOne/Mechanism/comparator.json) · [Main-result metadata](lean/Palomar/PaperOne/Mechanism/formalization.yaml)

- `ciphertext_fiber` identifies the unique message for each key at fixed ciphertext bytes. `compatible_lattices_card` counts the $2^n$ distinct embedded harmonic lattices compatible with those bytes.
- `one_cvp_query_recovers` reads the message signs from one CVP answer on the generating basis. `cost_gap` gives the lower bound $d+1$ on excess squared distance for any other integer coefficients. `cost_gap_attained` shows that a competitor attains this gap whenever $n>0$.
- `shared_table_recovery_le` proves the recovery bound at a fixed ciphertext mask when the commitment and all public queries use one random-oracle table. The two extra queries hash the credential and full ciphertext.

## Completed constructions and proofs

| Component | Completed result | Canonical source |
|---|---|---|
| Cellular Hodge geometry | The degree-one differential or Hodge Laplacian determines $B$; the assembly, projection and recovery diagrams commute. | [CoupledGeometry](lean/HCP/CoupledGeometry.lean) |
| Intrinsic harmonic lattice | Integer coefficients identify the entire intrinsic lattice, with basis, rank, discreteness, full lattice span inside harmonic space and Gram matrix $I+B^{\mathsf T}B$. | [CoupledCVP](lean/HCP/CoupledCVP.lean), [CoupledLattice](lean/HCP/CoupledLattice.lean) |
| Semantic class preservation | Constructed cochain isomorphisms give typed Helfer equivalences and preserve the declared homological class and integer message coefficients. | [CoupledSemantics](lean/HCP/CoupledSemantics.lean) |
| Encryption and private recovery | Exact rational execution refines the real operators on every rational input. Byte recovery succeeds exactly on the integer Hodge-encryption language. | [CoupledRational](lean/HCP/CoupledRational.lean), [CoupledDecoding](lean/HCP/CoupledDecoding.lean), [CoupledRecovery](lean/Protocol/Storage/CoupledRecovery.lean) |
| Ciphertext transport | The native map $M_CM_B^{-1}$ preserves message/opening coordinates and commutes with harmonic projection, with identity, inverse and composition laws. | [CoupledTransport](lean/HCP/CoupledTransport.lean), [CoupledGeometry](lean/HCP/CoupledGeometry.lean) |
| CVP and public recovery comparison | Projecting the target onto harmonic space preserves closest vectors in its harmonic lattice. Constructed public-equivalent presentations have different operative targets, giving an exact public-data recovery obstruction. | [Hardness](lean/Hardness.lean), [AxisFamily](lean/HCP/AxisFamily.lean) |
| Arbitrary CVP targets | The basis-span lift preserves every closest vector. The coupled lift uses an input-derived scale for full-rank rational search. For integer parity targets, Lean checks a direct SUBSET SUM reduction and a bounded binary verifier. Paper 1 proves NP-completeness for this supplied-lattice decision problem. | [Rational lift](lean/HCP/CoupledCVPRational.lean), [decision reduction](lean/HCP/CoupledCVPDecision.lean), [certificate](lean/HCP/CoupledCVPCertificate.lean) |
| CVP residual and gap | The coupled objective separates the squared Hodge residual from the Gram-weighted coefficient error. The fresh-sign family has equal minimum costs over compatible keys and an exact squared-cost gap of `d+1` for positive message dimension. | [Residual split](lean/HCP/CoupledCVPResidual.lean), [fresh-sign gap](lean/HCP/CoupledSignResidual.lean) |
| Public disclosure | The most frequent target in each disclosed view gives the exact optimal success on a uniform finite family. On the fresh-sign ciphertext, revealing `r` distinct sign bits gives success `2^r/2^n`. | [Finite recovery](lean/HCP/FiniteRecovery.lean), [native disclosure](lean/HCP/FiniteRecovery/Native.lean) |
| Disclosure in the byte random oracle | The nonce-bearing view with a deterministic `r`-bit disclosure of the sign key has recovery probability at most `2^r/2^n + (Q+2)/256^32`. | [Adaptive disclosure bound](lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle/Disclosure.lean) |
| Geometry of the hidden family | Squared chordal distance between the actual projectors is `4d/(1+d)^2` times key Hamming distance. The shared metric also applies via full Plücker reconstruction. | [Shared metric](lean/Laplacian/Grassmannian/Metric.lean), [fresh-sign formula](lean/HCP/CoupledProjectorMetric.lean), [Plücker adapter](lean/Proximity/Concrete/GrassmannianPlucker/ProjectorMetric.lean) |
| Protocol joins | Canonical manifests retain the exact artifact and full ciphertext through signed intents and checked history. Conditional integrity and adaptive CRS reduction theorems retain their stated primitive hypotheses. | [Protocol guide](lean/Protocol/README.md), [construction crosswalk](papers/paper2/DRAFT.md#7-construction-ownership-and-remaining-protocol-work) |
| Sampled proximity check | The original transfer intent fixes both cochain columns before a uniform challenge. For one draw on a far canonical modular cochain, acceptance is bounded by its fixed pair's MCA bad-challenge fraction. | [SampledMCA](lean/Protocol/Transfer/Certificates/SampledMCA.lean) |
| Private operator and public instance | Canonical nonce-bearing operator openings, V2 witness/program/instance checks and original-context verification. A finite public-instance recovery experiment reduces success above $2^{-n}$ to an explicit operator-commitment distinguishing test. | [OperatorCommitment](lean/Protocol/Storage/OperatorCommitment.lean), [NativeCommitted](lean/Protocol/Transfer/PathSignature/NativeCommitted.lean), [context](lean/Protocol/Transfer/PathSignature/NativeCommittedContext.lean), [reduction](lean/Protocol/Transfer/PathSignature/NativeCommittedPrivacy.lean) |
| One-use random-oracle recovery | With an initially empty oracle cache, independent uniform messages, fresh sign keys and private 32-byte nonces, a decoder making at most `Q` public hash queries recovers the entire message with probability at most `2^-n + (Q+2)/256^32`. At positive scale the bound also covers exact recovery of the entire integer coefficient vector by an extractor that may report failure. | [Exact-byte oracle adapter](lean/Protocol/Storage/OperatorCommitment/RandomOracle.lean), [native experiment and bound](lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle.lean) |
| Byte queries for certain recovery | In the one-use experiment with the public operator commitment, the decoder given the generating basis uses one CVP call and zero byte queries. For $n\ge1$, a public decoder with the same independently fixed CVP solver needs a byte-query budget of at least $(1-2^{-n})2^{256}-2$ to recover with certainty. | [CoupledRecoverySeparation](lean/HCP/CoupledRecoverySeparation.lean), [Paper 1 comparison](papers/paper1/sections/03-cvp-comparison.tex) |

## Reading the construction

| Step | Module | Role |
|---|---|---|
| 1 | [HCPCoupledFamily](lean/Sheaf/HCPCoupledFamily.lean) | The cellular sheaf, integral structure and genuine Hodge operator. |
| 2 | [HCPCoupledEncoding](lean/Sheaf/HCPCoupledEncoding.lean) | The original harmonic message and noisy encrypted cochain. |
| 3 | [CoupledCVP](lean/HCP/CoupledCVP.lean) | The graph lattice, complete intrinsic coverage and known-lattice CVP objective. |
| 4 | [CoupledLattice](lean/HCP/CoupledLattice.lean) | Coefficient charts, basis, rank and lattice topology. |
| 5 | [CoupledGeometry](lean/HCP/CoupledGeometry.lean) | Operator reconstruction and the transport/projection/recovery diagrams. |
| 6 | [CoupledRational](lean/HCP/CoupledRational.lean) | The exact finite recovery and transport algorithms. |
| 7 | [CoupledDecoding](lean/HCP/CoupledDecoding.lean) | Agreement with the original decoder on every rational input. |
| 8 | [CoupledRecovery](lean/Protocol/Storage/CoupledRecovery.lean) | Canonical private-key/ciphertext parsing and direct byte recovery. |

The [runnable example](lean/Protocol/Storage/CoupledRecovery/Demo.lean) executes
these same definitions. Parity rows **H118–H121** record the geometry, lattice,
decoder and byte-recovery correspondence.

## Build and run

[Lean v4.35.0](lean/lean-toolchain) and the
[Mathlib dependency revision](lean/lake-manifest.json) are pinned. From the
repository root, with elan installed:

~~~sh
cd lean
lake exe cache get
lake build HCP.CoupledLattice Protocol.Storage.CoupledRecovery.Demo
lake env lean --run Protocol/Storage/CoupledRecovery/Demo.lean
~~~

The demo encrypts `(2,-1)` to cochain `(3,-2,-5,5)` and recovers the message
through private-key and ciphertext bytes. It checks rejection of nonintegral
message coordinates and truncated encodings. A second run uses the dense
fresh-sign profile to encrypt `(true,false)` to `(3,0,0,-6,0)` and recover
the original bits through the same byte path.

For the full workspace:

~~~sh
lake build
~~~

To run the local chain, use the [ledger walkthrough](lean/Protocol/Storage/PublicStack/LocalChain.md).
The [Rust wallet](runtime/hcp-wallet/) seals a message using fresh sign bits.
The Lean runner checks the same public ciphertext profile at intake and replay.
The recipient can resolve an output to its SHA-256 address, fetch the verified
encrypted bytes by that address and open them with the private wallet key.
For a private read, the recipient downloads the complete pinned history and
selects a ciphertext offline. The storage request contains only the history pin.
The same walkthrough includes delivery through three local processes, with
Ed25519 signatures checked at each handoff. A receiver can replay the delivered
history into its own store and append the next transfer from the verified tip.
From the repository root, `sh scripts/check_local_chain.sh` exercises two transfers and
checks the Rust encoding against Lean. This local profile uses deterministic test
authorization and proof verifiers.

To run [the series validator](runtime/vertra-validator/README.md#checking-one-height-without-a-network)
without a network, use `sh scripts/check_vertra_validator.sh --series`.
Four local stores check two candidate spends and the same detached
decision. The routed station calls the same validator for admission,
commit and recovery. Peer timers and relay selection stay outside it.

For the [Paper 2 validator example](runtime/vertra-validator/README.md), run
`sh scripts/check_vertra_validator.sh` from the repository root. Four keys
form a pinned development committee. Three signers reproduce the seven-unit
transition, hold it at a boundary reading and certify a later valid round.
A replica rechecks the bounded Groth16 owner proof and detached Ed25519 votes
after [loopback delivery over two approved routes](runtime/vertra-network/README.md).
The example uses a local setup and public test witness.

Run `sh scripts/check_vertra_consensus.sh` for the [two-phase fault
test](runtime/vertra-consensus/README.md). Alice authorizes two competing
spends. Four equal-weight validators encounter a missing proposer, a 2–2
partition and an interrupted precommit. Three validators eventually agree
on Carol's spend. Lean [replays the signed votes](lean/Protocol/Consensus/RoundReplay.lean)
and a fresh replica checks both quorums and the full ledger checkpoint.
The test schedules delivery and timeouts at one height.

Run `sh scripts/check_vertra_consensus.sh --live` for **two successive
payments**. Four loopback peers set their own timers and vote on the
transitions each validator checked. Alice pays Carol, then Carol spends
the newly certified output to Bob. A missing cell holds a validator
until another authenticated mirror supplies it. A fresh replica checks
both heights and the wallet opens the recovered cell offline.
[Prefix agreement](lean/Protocol/Consensus/CertifiedPrefix.lean) requires
shared checked histories at each common height. The [implementation
plan](docs/VERTRA_IMPLEMENTATION_PLAN.md) separates this fixed-committee
experiment from progress guarantees, private provisioning and deployment
on separate hosts.

Run `sh scripts/check_vertra_consensus.sh --routed` to put the same
payments through the [source, issuer, two relays and four stations](runtime/vertra-consensus/HOSTS.md).
A separate source signs the reading for both candidates. The issuer signs
four object references per station and disconnects. With the primary relay
offline, the backup delivers the same submissions. A fresh reader recovers
both payments from one remaining mirror and checks the signed readings.
The test uses separate role directories and loopback sockets on one machine.
Lean also proves [when a single buffered round finishes](lean/Protocol/Consensus/RoundProgress.lean).
Under a quiet interval and retained evidence, one of three honest
responders [can justify a proposal within four turns](lean/Protocol/Consensus/RoundOpportunity.lean).
Even after locks change, a [fresh proposer](lean/Protocol/Consensus/RoundProposal.lean)
can use a checked certificate at least as recent as all three locks.
The [signer model](lean/Protocol/Consensus/RoundJournal.lean) explains which
evidence must survive a restart for journal replay.
The [measurement guide](runtime/vertra-consensus/HOSTS.md#compare-the-observations)
explains how to compare the four receipts and identify incomplete timing traces.

Run `sh scripts/check_vertra_consensus.sh --entry --funded` to follow one
payment through a silent proposer, a justified change of vote and the
late validator's return. [Lean bounds the time to decide](lean/Protocol/Consensus/RoundEntry.lean)
when the three responders' timers and deliveries satisfy explicit limits.
With `--catchup --funded`, two turns pass without a proposer. A lagging
peer catches up, changes its lock and restarts after signing. The
[decision bound](lean/Protocol/Consensus/RoundCatchup.lean) assumes
the three reach a common turn. The restart test checks the signed
journal separately. With `--heal --funded`, the three restart in rounds
3, 5 and 5. [Lean derives common entry](lean/Protocol/Consensus/RoundHeal.lean)
when two advanced peers report the same turn in time and no other report
diverts the jump. With [`--stair --funded`](runtime/vertra-consensus/README.md#catching-up-from-three-different-rounds),
the three reopen in rounds 3, 4 and 5. One retained signed report
counts in two successive jumps. The change of vote still requires the
intervening quorum certificate. With [`--shared --funded`](runtime/vertra-consensus/README.md#one-timer-policy)
each peer has the same timeout and gather. Starting the round-5 peer
earlier can exhaust its timer before the first proposal. A [buffered
offer and two renewed timers](lean/Protocol/Consensus/RoundBuffered.lean)
can still let the three decide in round 6. Each launch order uses
its own enrolled roster and restores the payment from genesis.

Run [`sh scripts/check_vertra_consensus.sh --follow`](runtime/vertra-consensus/README.md#following-a-recovered-payment)
to spend that recovered output with the same four validators and guards.
The reader keeps Carol's checkpoint before she prepares the payment.
[Height isolation](lean/Protocol/Consensus/HeightIsolation.lean) explains
why the previous height’s ballots and reports cannot supply a vote or a
catch-up sender at the new height. With the issuer offline, the backup
delivers to all four stations. The reader checks Bob's seven units by
extension and by full replay after both mirrors disconnect.

The [`--rejoin` exercise](runtime/vertra-consensus/README.md#restarting-before-the-first-vote)
stops a funded station after admission and delivers the same signed payment
again. Its guard survives. Three delayed frames on TCP and a repeated
current report leave the signer idle. A second current sender enables
the [first jump](lean/Protocol/Consensus/RoundRejoin.lean). The restarted
validator and two uninterrupted peers agree on the lock and ledger tip.

The [`--resend` exercise](runtime/vertra-consensus/README.md#restarting-after-reserving-a-prevote)
stops a peer after it reserves its first prevote and before it can
broadcast. The replacement must refuse a competing slot and deliver
the original share to both uninterrupted peers.
[Retry and duplicate handling](lean/Protocol/Consensus/RoundResend.lean)

The [`--handoff` exercise](runtime/vertra-consensus/README.md#restarting-after-the-first-delivery)
changes the backup relay certificate between payments. The first copy of
a prevote reaches only one peer. When the signer restarts, that peer must
count it once and the other peer must receive the same share.
[Support after partial delivery](lean/Protocol/Consensus/RoundHandoff.lean)

The [locked precommit exercise](runtime/vertra-consensus/README.md#restarting-under-a-precommit-lock)
uses signed test targets. The restarted voter must recheck its lock
and reproduce the original precommit. A receiver that saw it earlier
still counts that signer once. Run `sh scripts/check_vertra_consensus.sh --precommit`.
The [backup installer](runtime/vertra-consensus/BACKUP_INSTALL.md) can
also resume a stopped public certificate update after controller exit.

Run `sh scripts/check_vertra_consensus.sh --precommit --funded` to
[exercise both restarts](runtime/vertra-consensus/README.md#recovering-both-payments-after-controller-and-voter-exits)
on the same local chain. Validators publish the two decisions, then a
reader starting at genesis and a reader keeping the first checkpoint
check Bob's payment offline.

Run `sh scripts/check_vertra_consensus.sh --history 4 history.json` with a
new output path to [measure full replay](runtime/vertra-consensus/README.md#full-replay-at-successive-heights)
of each prefix of the funded sequence `0 → 2 → 3 → 6 → 7`.
Run `sh scripts/check_vertra_consensus.sh --continuation join.json`
to [compare two ways to recover Bob's payment](runtime/vertra-consensus/README.md#continuing-from-a-checked-prefix).
One reader starts at genesis. The other has already checked Carol's payment
and retains its own record of the checkpoint and voting evidence.
Run `sh scripts/check_vertra_consensus.sh --recovery recovery.json`
to [interrupt publication twice](runtime/vertra-consensus/README.md#recovering-an-interrupted-publication).
The same replica finishes height 2, then confirms height 3 after a lost
reply with the mirrors offline. Run
`sh scripts/check_vertra_consensus.sh --pieces pieces.json` to
[compare three readers](runtime/vertra-consensus/README.md#comparing-three-recovery-paths)
on the same three payments, including an interrupted download and a
direct extension from height 1 to height 3. The [routed reader](runtime/vertra-consensus/README.md#a-fixed-allowance-for-the-routed-reader)
also checks a fixed allowance across a process exit and mirror failure.
It compares the result with full replay after the issuer disconnects.
A separate exit before the first download tests the exact allowance
and refusal one byte below it.

For Paper 3's independent verification entries:

~~~sh
lake build Palomar.PaperThree.Solution Palomar.PaperThree.Application.Solution
~~~

The [Lean guide](lean/README.md) describes the wider module map and proof
assumptions. The completed native core has passed its targeted builds,
external declaration/axiom checks and byte-execution example; the full
`Protocol` aggregate has also built successfully.
The random-oracle proofs use the pinned VCVio hidden-seed simulation library.

## Next mathematical work

| Workstream | Endpoint |
|---|---|
| Encryption privacy | Extend the proved native random-oracle experiment to proof/storage transcripts and key-use policy, and specify the concrete implementation profile. |
| Worst-case reduction to public HCP | The arbitrary-target CVP reduction supplies the lattice to the solver. Extending that reduction to a solver that receives only the public HCP input remains open. |
| Concrete proof construction | Build on the bounded ciphertext range refinement to add credential, salt, nonce, byte and hash constraints, and instantiate a secure CRS primitive with quantitative estimates. |

The [parity register](SEMANTIC-PARITY.md#what-remains-by-paper) and
[construction ownership table](docs/SEMANTIC_OWNERSHIP.md) track these
endpoints and the remaining protocol work.

## Manuscripts and repository layout

Paper 1 owns the encryption mechanism and its mathematical recovery results.
Paper 2 follows a Vertra transfer through authorization, validator certification, replay and delivery.
Paper 3 develops the separate coding and proximity analysis.

| Manuscript | Scope and sources |
|---|---|
| Paper 1: Homotopical Encryption | [PDF](papers/paper1/main.pdf), [TeX](papers/paper1/main.tex), [guide](papers/paper1/README.md). Primitives, HCP, coupled lattice encryption, exact byte recovery, one-use random-oracle recovery and CVP comparison. |
| Paper 2: Proof-Carrying Transactions for Homotopical Encryption | [Protocol PDF](papers/paper2/construction.pdf), [TeX](papers/paper2/construction.tex), [section map](papers/paper2/README.md), [technical inventory](papers/paper2/DRAFT.md). Manifests, owner proofs, validator judgments, weighted consensus safety, network delivery and routing. |
| Paper 3: Capacity-Radius Proximity for Smooth-Domain Reed–Solomon Codes | [PDF](papers/paper3/main.pdf), [TeX](papers/paper3/main.tex), [coding](lean/Palomar/PaperThree/README.md) and [application](lean/Palomar/PaperThree/Application/README.md) verification entries. |

The earlier 36-target comparison and the focused three-theorem residual
entry have separate configurations. [Historical Hodge/CVP entry](lean/Palomar/PaperOne/README.md)
and [squared-distance entry](lean/Palomar/PaperOne/Residual/README.md).

With a full TeX installation, rebuild the canonical PDFs
from the repository root:

~~~sh
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error papers/paper1/main.tex
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error papers/paper2/construction.tex
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error papers/paper3/main.tex
~~~

`lean/` contains the active formalization, `papers/` the manuscripts, `docs/`
the mathematical crosswalks and source ledger, and `scripts/` the verification
package exporters. Canonical PDFs stay beside their manuscript sources;
generated packages and validation artifacts live under ignored `output/`.
See the [output guide](docs/OUTPUTS.md).

Historical prototypes and plans are preserved under `archive/`.

[MIT license](LICENSE).
