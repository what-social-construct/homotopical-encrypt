# Vertra implementation plan

## Development checkpoint · December 23, 2026

Vertra follows one seven-unit resource through authorization, judgment,
agreement, delivery and recovery. The [weighted run](../runtime/vertra-validator/README.md)
checks a boundary hold and a later acceptance. The [scheduled consensus
run](../runtime/vertra-consensus/check.py) audits a lock through an interrupted
precommit. The [live run](../runtime/vertra-consensus/README.md#live-run)
uses a fresh committee and two funded heights. Alice pays Carol and Carol
pays Bob. Each payment consumes the exact output of its predecessor.
The [routed run](../runtime/vertra-consensus/README.md#routed-run)
puts those same checks behind independently initialized validator stations,
an observation source, an issuer, two relays and two mirrors. The local
exercise uses one computer.

```sh
sh scripts/check_vertra_validator.sh
sh scripts/check_vertra_validator.sh --series
sh scripts/check_vertra_consensus.sh
sh scripts/check_vertra_consensus.sh --live
sh scripts/check_vertra_consensus.sh --routed
sh scripts/check_vertra_consensus.sh --entry --funded
sh scripts/check_vertra_consensus.sh --catchup --funded
sh scripts/check_vertra_consensus.sh --heal --funded
sh scripts/check_vertra_consensus.sh --stair --funded
sh scripts/check_vertra_consensus.sh --shared --funded
sh scripts/check_vertra_consensus.sh --follow
sh scripts/check_vertra_consensus.sh --rejoin
sh scripts/check_vertra_consensus.sh --resend
sh scripts/check_vertra_consensus.sh --handoff
sh scripts/check_vertra_consensus.sh --precommit
sh scripts/check_vertra_consensus.sh --precommit --funded
sh scripts/check_vertra_consensus.sh --history 4 history.json
sh scripts/check_vertra_consensus.sh --continuation join.json
sh scripts/check_vertra_consensus.sh --recovery recovery.json
sh scripts/check_vertra_consensus.sh --pieces pieces.json
```

**Completed locally.** Both payments passed with a pinned observation
source, two relay paths, all four validator stations, both voting phases
and offline recovery. The [host procedure](../runtime/vertra-consensus/HOSTS.md)
checks each validator before delivery and compares all four receipts.
The [signer model](../lean/Protocol/Consensus/RoundJournal.lean) derives
replay from retained reservations. A [fresh proposer](../lean/Protocol/Consensus/RoundProposal.lean)
can justify an offer after earlier lock changes when its checked inbox
covers the three current locks. A separate socket test heals a partition
while the earlier proposer is still retransmitting.

**One missed turn and longer histories.** [Paper 2 §5.11](../papers/paper2/sections/validators.tex)
now derives overlap and certificate delivery after one silent proposer.
The [timing exercise](../runtime/vertra-consensus/README.md#after-a-silent-proposer)
starts the clock at the missed turn. The [history run](../runtime/vertra-consensus/history.py)
uses a separate fixed schedule and measures a complete restore into
a new store for each prefix. Give it a new report path. The four
exports grew from 9,074 to 32,783 bytes. [The audit](PROTOCOL_IMPLEMENTATION_AUDIT.md#full-replay-from-funded-genesis)
records the separate restore times and the signing sets.

**Two missed turns and a restart.** [Paper 2 §5.12](../papers/paper2/sections/validators.tex)
bounds the time to decide when three responders reach a common turn
by different paths. The [funded journal comparison](../runtime/vertra-consensus/entry_journal.py)
checks a jump from round 3 to 5, a lock change and an identical precommit
after restart. [Section 6.3](../papers/paper2/sections/replay.tex) describes
how a replica that already verified the first payment can check the next
one after a mirror fails. The default reader still replays from genesis.

**Reopening and publication.** [Paper 2 §5.13](../papers/paper2/sections/validators.tex)
derives common entry when two responders reopen in the same later turn
and their verified reports reach the third in time. The [funded exercise](../runtime/vertra-consensus/README.md#reopening-after-a-partition)
brings three peers back in rounds 3, 5 and 5. [Section 6.4](../papers/paper2/sections/replay.tex)
distinguishes an interrupted publication from a lost reply. The
[reader](../runtime/vertra-consensus/recovery.py) reopens the same store
after each interruption with independently retained pins.

**Two jumps and a single extension.** [Paper 2 §5.14](../papers/paper2/sections/validators.tex)
derives two advances from one saved high report and two statuses from
the middle responder. The [three-reader test](../runtime/vertra-consensus/README.md#comparing-three-recovery-paths)
keeps that committee for two more payments. [Section 6.5](../papers/paper2/sections/replay.tex)
accounts for the bytes a reader must obtain after a restart, including
any replacements for damaged cache entries.

**One timer policy and a fixed allowance.** [Paper 2 §5.15](../papers/paper2/sections/validators.tex)
gives separate tests for a timely common turn and for expiry before
the first offer. The [paired exercise](../runtime/vertra-consensus/README.md#one-timer-policy)
preserves the individual prevote from the failed turn for journal
replay. [Section 6.6](../papers/paper2/sections/replay.tex) includes the
inventory, lost copies and unused reservations in the completion cost.
The [routed reader](../runtime/vertra-consensus/routed_recovery.py)
restarts with the original limit after the issuer and one mirror leave.

**Recovery in the next turn.** [Paper 2 §5.16](../papers/paper2/sections/validators.tex)
bounds the decision after a single prevote. The [funded comparison](../runtime/vertra-consensus/funded_entry.py)
enrolls a separate roster for each launch order, checks the original
signer journals and restores Carol's payment from genesis. The routed
reader also exits after its first reservation, before receiving bytes.
It tests the exact cost of completion and refusal one byte below it.

**Following the recovered payment.** [Paper 2 §5.17](../papers/paper2/sections/validators.tex)
separates ballot support and catch-up reports across heights. In the
[four-station run](../runtime/vertra-consensus/README.md#following-a-recovered-payment),
the same validators and guards follow Carol's round-six output into
Bob's round-one payment. The backup delivers with the issuer offline.
A reader retains the first checkpoint before the next payment is
prepared. Its extension and full replay agree after provider shutdown.

The [TCP regression](../runtime/vertra-consensus/test_stale_transport.py)
also checks one current sender after a peer restart with preapproved
targets. The old frames and a repeated report leave the signer in
round zero. A second current sender enables the jump.

**Restart before voting.** [Paper 2 §5.18](../papers/paper2/sections/validators.tex)
and the [funded restart](../runtime/vertra-consensus/README.md#restarting-before-the-first-vote)
cover an abrupt stop after the second admission. The backup's retry
spends a second attempt. Station 3 retains its guard and waits for
two current senders despite delayed TCP frames. Its votes, lock and
tip agree with uninterrupted stations 1 and 2 on the same inputs.

**A validator on its own.** The [series validator](../runtime/vertra-validator/README.md#checking-one-height-without-a-network)
checks one height from local files. The [station](../runtime/vertra-consensus/station.py)
supplies authenticated inputs to the same admission, commit, resume and
export operations. The station handles the relay and peer lifecycle.
The [weighted example](../runtime/vertra-validator/README.md#one-validator-certified-vertra-transfer)
keeps its own roster, store and certificate rules.

**Restart after reserving a vote.** [Paper 2 §5.19](../papers/paper2/sections/validators.tex)
and [RoundResend](../lean/Protocol/Consensus/RoundResend.lean) cover a
prevote lost before broadcast. The [local exercise](../runtime/vertra-consensus/README.md#restarting-after-reserving-a-prevote)
requires the recovered signer to refuse the other slot. Its first
outgoing frame must carry the original share to both uninterrupted
peers. The archive must contain that share once in the prevote quorum.

**One receipt before restart.** [Paper 2 §5.20](../papers/paper2/sections/validators.tex)
and [RoundHandoff](../lean/Protocol/Consensus/RoundHandoff.lean) track
the distinct signer support at each peer. The [local exercise](../runtime/vertra-consensus/README.md#restarting-after-the-first-delivery)
also replaces the backup relay leaf at a stopped boundary. It checks
both authorizations, the preserved attempt logs, one duplicate delivery
and one first receipt. The original payment remains readable.

**Controller recovery.** The [stopped installer](../runtime/vertra-consensus/BACKUP_INSTALL.md)
checks all seven roles against an independently retained approval
digest. Two controllers exit during the public update. Their successors
check the prior records and complete only the remaining installations.
The replacement key pair must already be staged.

**One precommit before restart.** [Paper 2 §5.21](../papers/paper2/sections/validators.tex)
and [RoundPrecommit](../lean/Protocol/Consensus/RoundPrecommit.lean)
explain the lock and its supporting prevotes. The [signed fixture](../runtime/vertra-consensus/README.md#restarting-under-a-precommit-lock)
checks the precommit and its certificate inside two different frames.
The duplicate adds no voter. The other receiver gains just voter 3.

**Funded recovery after a locked precommit (H201).** The
[combined run](../runtime/vertra-consensus/README.md#recovering-both-payments-after-controller-and-voter-exits)
passed with two installer exits at Carol's verified parent and a
restart of voter 3 after one delivery. All four stores agreed on
the final checkpoint and both certificate pairs. With providers
offline, full replay and checked extension both recovered Bob's
seven units at output 3 and wallet bit 1. The [audit](PROTOCOL_IMPLEMENTATION_AUDIT.md#funded-recovery-after-a-locked-precommit)
records the separate approval, timer settings and independent replay.

**Late retry after both timeouts.** In the [two-height regression](../runtime/vertra-consensus/README.md#late-precommit-after-timeout),
voters 1 and 2 entered round 2 with their round-1 locks intact.
Neither counted voter 3's recovered precommit, even on repeated
delivery. Voter 1 then accepted a fresh round-2 proposal backed by
the retained prevotes. The test uses synthetic targets and real signers.

**Retry between deadlines.** With only voter 1 in round 2, the
[same retry](PROTOCOL_IMPLEMENTATION_AUDIT.md#precommit-retry-between-receiver-deadlines)
added no votes there. Voter 2 counted voter 3 exactly once in round 1.
Both retained their locks and neither decided.

**Round-two agreement.** In the [continuation](PROTOCOL_IMPLEMENTATION_AUDIT.md#round-two-agreement-after-the-staggered-retry),
voter 2 proposed slot 1 using the retained round-1 prevotes. Voter 3
caught up on reports from two distinct voters. All three decided slot 1
and stored identical certificates built entirely from round-2 votes.

**Idle voter recovery.** [Voter 0](PROTOCOL_IMPLEMENTATION_AUDIT.md#idle-voter-verifies-and-reopens-the-decision)
rejected the mixed-round pair on receipt and on disk. It accepted and
reopened the matching round-2 decision without voting or changing its
signer guard. All four voters stored the same certificates.

**Staggered recovery over loopback TCP.** The [process regression](../runtime/vertra-consensus/README.md#staggered-recovery-over-loopback-tcp)
uses ordinary seven-second timers. Voter 1 discarded the recovered
share in round 2 while voter 2 counted it once in round 1. The three
active voters then decided from fresh round-2 votes. Voter 0 verified
the relay. All four stores held identical certificates.

**Offline replay.** The [public evidence](../runtime/vertra-consensus/README.md#offline-replay-of-the-staggered-recovery)
reproduced the report after all peers stopped. The checker verified the
round-1 lock, both decisions and 12 signed frames against a separately
retained roster digest. It checked each receiver's deadline locally.

**Isolated restart.** The [loopback controller](../runtime/vertra-consensus/README.md#isolated-restart-after-the-staggered-decision)
restarted the four peers one at a time with all peer links closed.
Each reopened round 2, slot 1 without voting. The certificate files,
signer states and guards stayed unchanged.

**Mixed rounds on isolated restart.** A [fresh process](../runtime/vertra-consensus/README.md#mixed-rounds-on-isolated-restart)
at voter 3 rejected a decision containing valid round-1 prevotes and
round-2 precommits before recording any startup event. Restoring the
original pair allowed recovery without a new ballot or guard change.

**Wrong phase on isolated restart.** [Voter 2](../runtime/vertra-consensus/README.md#wrong-phase-on-isolated-restart)
rejected round-2 prevotes in the precommit position with the height,
slot and voters unchanged. It reopened the original pair without voting
or changing its guard. Offline replay rejected the substitution too.

**Wrong slot on isolated restart.** [Voter 1](../runtime/vertra-consensus/README.md#wrong-slot-on-isolated-restart)
rejected a temporary decision before its first startup event when only
the saved slot changed from 1 to 2. Both round-2 certificates remained
intact. Restoring the original directory let voter 1 reopen slot 1
without voting or changing its guard.

**Wrong slot at the idle voter.** [Voter 0](PROTOCOL_IMPLEMENTATION_AUDIT.md#idle-voter-rejects-the-wrong-saved-slot)
learned the decision by relay and rejected the same slot change before
any startup event. It reopened the original slot 1 decision. Its signer
stayed idle and unlocked, and its guard stayed unchanged.

**Proposal preference on isolated restart.** [Voter 0](../runtime/vertra-consensus/README.md#proposal-preference-on-isolated-restart)
reopened round 2, slot 1 with both `--slot 1` and `--slot 2`. The saved
marker and certificates stayed intact. The signer remained idle and
unlocked with an unchanged guard.

**Preference matches the wrong marker.** [Voter 0](PROTOCOL_IMPLEMENTATION_AUDIT.md#idle-voter-rejects-a-marker-matching-its-preference)
rejected the copy marked 2 even with `--slot 2`. It reopened the
restored slot 1 decision with the same preference. Both certificates,
the idle signer state and the guard stayed unchanged.

**Next local check.** Repeat the `--slot 2` refusal and recovery on
voter 1, which already precommitted to slot 1. Require it to retain
its round-2 lock, precommit and guard through both starts without
casting another ballot.

**Separate-host exercise.** When distinct test machines are available,
use the same procedure with independently preserved guards. Compare the
approved configuration and pins before delivery. Record the clock error
on each machine, repeat the partition and provider loss, and require
the same successor at all four validators and a successful offline read.
The local test deliberately reports a shared storage device.

| Layer | Implemented boundary | Next test |
|---|---|---|
| Funding and authorization | The [owner profile](../lean/Protocol/Transfer/Owned/BoundedProof.lean) binds the chain, catalog, credentials, verifier key and ordered parent history. An anchored proof survives a ballot change at that parent. | Replace the public witnesses, local setup and teaching key with enrollment, approved setup and private provisioning. |
| Validators | The [registry](../lean/Protocol/Consensus/LocalValidator.lean) checks possession and pins the source for routed admission. The weighted example uses 2, 2, 1, 1. Four unit-weight [stations](../runtime/vertra-consensus/station.py) check the issuer, reading, both spends, height and expiry before voting. | Calibrate a real source and document how its readings are obtained. Compare unavailable and reordered inputs across hosts. |
| Consensus | The [signer](../runtime/hcp-relay-keys/src/round/series.rs) retains its step and lock. [Peers](../runtime/vertra-consensus/peer.py) retain justifications across a switch. Lean checks [prefix agreement](../lean/Protocol/Consensus/CertifiedPrefix.lean), [one missed turn](../lean/Protocol/Consensus/RoundEntry.lean) and [one](../lean/Protocol/Consensus/RoundHeal.lean) or [two](../lean/Protocol/Consensus/RoundStair.lean) jumps under explicit restart schedules. [H201](../lean/Protocol/Transfer/Owned/Precommit.lean) links a checked retry to the funded successor. | Check that voter 1 retains its slot-1 lock through refusal and recovery with `--slot 2`. |
| Delivery and replay | A [signed submission](../runtime/vertra-consensus/dispatch.py) binds the parent, committee, two pinned relay paths, retry limit, recipient, validity interval and four object digests. The [replica](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean) verifies the reading, owner proof, successor and both quorums at each height. A [checked extension](../runtime/vertra-consensus/continuation.py) can reuse local evidence and resolve a lost publication reply. A [piece reader](../runtime/vertra-consensus/pieces.py) resumes a multi-height extension. | Repeat the funded installer and reader checks on separate hosts when available. |

The [fixture chain](../lean/Protocol/Storage/PublicStack/LocalChain.md)
continues to read its V1/V2 histories with deterministic authorization.
All runs share the object store, ordered index and publication lock. The
weighted and scheduled readers each accept one funded spend. The live
reader uses its own policy and committee pin across successive heights.
The [audit](PROTOCOL_IMPLEMENTATION_AUDIT.md) records the earlier baseline.
[Paper 2](../papers/paper2/README.md) follows the same transfer and separates
proofs from development experiments.

## Specify the example

| Decision | Proposed starting point | Deliverable |
|---|---|---|
| What can each observer learn? | The current transfer reveals the signer and resource IDs. The intended profile lets observers trace actions while the actor keeps their credential private. Decide whether amounts and input/output links are public, how repeat spends are recognized, and whether any party can open an identity. | For the example, list the fields visible to a ledger reader, validator, recipient and relay. Include fetched proof and ciphertext bytes, failed requests, sizes and timing. Approve this full public view before selecting the proof system for deployment. [Current release](../lean/Protocol/Transfer/PublicView.lean) · [Privacy objective](SEMANTIC_OWNERSHIP.md) |
| What exactly is spent? | Track the individual input being consumed, the fresh output and the seven units conserved. Two live resources of equal value give a test of whether ownership survives aggregation. | The [firing theorem](../lean/Protocol/Ledger/OwnedFiring.lean) tracks the exact IDs and spent set for every checked successor. In the two-seven example the total stays at fourteen. Alice cannot reuse ID 0 or substitute Bob’s still-live ID 2. The [certificate theorem](../lean/Protocol/Transfer/Owned/CertifiedVotes.lean) attaches authenticated votes to that same computed update under the runtime contract. |
| Who authorizes what? | The owner authorizes the spend. Validators check the transition and attest to the resulting state. Relays authenticate delivery. Use a pinned committee for one development epoch. | Preserve the [signed bytes and trust boundary](../runtime/vertra-consensus/README.md#bytes-and-trust-boundary) when moving peers to separate hosts. Specify how the next committee and independently distributed pins become authoritative. |

### Two compatibility decisions for distributed voting

1. **The local wallet profile now gates ledger admission and replay.** The Rust wallet and Lean ledger require a positive square width, zero exact and information coordinates and parity entries of ±2. New V2 authorizations bind the profile and width and the SHA-256 of the exact encrypted bytes. Old V1 records remain readable, including the original 37-byte zero cochain. The same bytes fail new admission. A history can upgrade once to V2. An address-only fetch checks the canonical ciphertext object against the supplied SHA-256. A history-and-output lookup also establishes membership at the supplied pin. [Ledger commands and wire versions](../lean/Protocol/Storage/PublicStack/LocalChain.md) · [Lean admission gate](../lean/Protocol/Storage/CoupledCiphertext/Profile.lean) · [Direct wallet](../runtime/hcp-wallet/README.md)
2. **The local owner file survives a new ballot round.** The V2 owner message binds an ordered history prefix, chain, ciphertext digest, metadata, transfer and anchored intent. Round and phase may change at the same parent. The archived packet and validator vote encoding carry both coordinates. The V1 owner message remains available for old records. The V1/V2 compatibility runner keeps deterministic authorizations. The separate certified reader checks the anchored proof and independently signed votes on persistent history. The original standalone Groth16 commands keep their round-specific contract. [Stable owner message and equality theorem](../lean/Protocol/Transfer/Signing/StableValue.lean) · [Ledger replay tests](../scripts/check_local_chain.sh) · [Vote target](../lean/Protocol/Consensus/Vote.lean)

## Derive the judgment from primitives

Start the seven-unit example with one primitive check and identify the local observations on which the evidence establishes the claim. Specify the observation contexts, their restriction maps and the rule for combining compatible evidence. The original architecture places the site and stalks among the primitives. For a validator observation, identify the relevant neighborhood in the validator nerve. For a payload observation, identify the cell and restriction in its pinned sheaf snapshot. Any use of one as evidence about the other needs an explicit map. [Original architecture](archive/CATEGORICAL_ARCHITECTURE.md#the-topos-view) · [Cellular restrictions](../lean/Sheaf/Cellular.lean) · [Validator nerve](../lean/Axioms/Grassmannian.lean)

The [two-test site](../lean/Protocol/Oracle/SpectralSupport.lean) fixes one
reading and asks whether it passes admission and whether it qualifies for
review. Admission implies review. The three opens are empty, review alone
and both tests. Evidence restricts to a smaller region and glues over a
union for the same reading. The collapse preserves top, bottom, meet, join
and implication. `collapse_support` identifies it with the executable
[judgment](../lean/Axioms/SpectralV1.lean). The site models these tests only.

One tick represents √2/200. Ticks 100 through 400 pass, 99 and 401 give
a hold, and other natural numbers reject. The [real-valued refinement and
canonical pipeline](../lean/Axioms/OracleModality.lean) now inhabit the three
records. [Regression examples](../lean/Gates/Oracle.lean) exercise mismatches.

| Record | Checked condition |
|---|---|
| `OracleEta1.JudgmentDeterminism` | The answer must equal the versioned classification. An in-bounds reading cannot also verify as a boundary. |
| `OracleEta2.IdentityHashStable` | Equal checked identity commitments give equal reported hashes. A fixed registry pins one commitment per vertex and epoch. A changed commitment rejects the old query. |
| `OraclePipeline.PrivacyExactSequence` | Two independently checked answers agree on commitment, Betti triple and public judgment under the matching hypotheses. The complete answers can identify different vertices. |

The [source](../runtime/vertra-consensus/observation.py) signs the profile,
epoch, height, committee, predecessor, cell digest, both proof digests in
slot order and ticks. The issuer checks the reading before consuming a
queue entry. [Lean](../lean/Protocol/Consensus/Observation.lean) verifies
the original record for both candidates during admission and for the
chosen proof at replay. The packet commits that record. A signed 99 holds
and a signed 98 rejects without any reservation in this profile. Both
leave the same owner proofs usable at 100. The weighted experiment
separately certifies all three judgments. Sensor accuracy, the full
oracle pipeline and the identity registry remain separate obligations.

For Helfer semantics, start with a homological predicate in the existing invariant fragment. Name its observation and allowed equivalence, prove preservation under that equivalence, and check that the executable validator reads the named observation. An authorization or ownership claim still needs its own witness. [Oracle contracts](../lean/Axioms/OracleModality.lean) · [Coupled public semantics](../lean/HCP/CoupledSemantics.lean) · [General closed-formula interface](../lean/Helfer/Invariance.lean)

## First certificate acceptance criteria

1. Pin a canonical committee snapshot with four distinct validator keys and example weights of 2, 2, 1 and 1. Verify proof of key possession and commit the epoch, registry and weights in the committee digest. Isolate the development profile with its own keys.
2. Have each validator replay the transfer from the same pinned parent and derive the public judgment from the profile's checked evidence. Configure cryptographic, domain-separated hashes for the inner state, intent and evidence names. Use the existing canonical vote encoding to sign the complete target, including the computed before and after roots and the derived judgment. Register the selected owner-proof verifier and validate its key independently. Keep fixture-only authorizations identifiable in old test histories. [Vote codec](../lean/Protocol/Evidence/TransferCodec.lean) · [Fixture boundary](PROTOCOL_IMPLEMENTATION_AUDIT.md#1-local-ledger-acceptance-still-uses-fixture-authorization-and-proof-bytes)
3. Give a fresh verifier the pinned committee, parent, transfer evidence and certificate. It must reproduce the successor and accept matching signatures from distinct registered validators with weight 5/6. It must reject 4/6, a repeated signer, a wrong key, a changed parent, epoch or evidence root, and a judgment other than `Valid`. Reuse the local store and replay checks under the certified verifier. Keep the original fixture regression independent. [Quorum](../lean/Protocol/Consensus/Quorum.lean) · [Certified transition](../lean/Protocol/Ledger/Certified.lean)

Repeat the test with weight 5/6 signing `Undetermined` on boundary evidence. The node must hold the transfer and leave resource 0 spendable. A later admissible round with new evidence must derive a fresh `Valid` judgment and gather new signatures before consuming it. A checked `Invalid` outcome rejects the transfer. This extends the existing Lean hold-quorum example to the primitive evaluator, signatures and ledger replay. [Hold-quorum example](../lean/Protocol/Ledger/EvidenceExamples.lean)

The output is a certificate for one checked development transition. Finality requires agreement on the committed block at a height across competing rounds and restarts.

## Consensus after the first certificate

A hold or rejection never advances the ledger. A single-phase acceptance
certificate authorizes the development update. It cannot serve as a
two-phase commit. In the [separate safety model](../lean/Protocol/Consensus/RoundLock.lean),
a block is one complete accepted target at the fixed height. Its original
proposal round, evidence root and judgment remain fixed. A new consensus
round and phase go on the outside of that block.

An honest precommit requires a prevote quorum in the same round and writes
a lock. Silence preserves the lock. A different prevote requires a quorum
for that different block strictly after the lock round and before the
current round. Under the fault bound and a single persistent history per
honest key, `committed_target_eq` proves agreement across rounds. In the
[four-unit example](../lean/Protocol/Consensus/RoundLockExample.lean), one
validator votes for both values, round 1 is silent, and different groups
of three certify the same value in rounds 0 and 2. Neither half of a 2–2
split reaches quorum.

The [signed experiment](../runtime/vertra-consensus/check.py) has a different
schedule. The proposer is the round number modulo four. A missed proposal
closes round 0. The next leader signs two proposals and a 2–2 partition
prevents a quorum. In round 2 only validator 0 receives Bob's prevote quorum.
It persists its precommit lock, fails to publish, restarts and reproduces the
same vote. That vote stays off the network. In round 3 the other validators
prevote Carol. Their quorum allows 0 to change its prevote in round 4, when
0, 2 and 3 certify Carol in both phases.

The [audit](../runtime/vertra-consensus/Audit.lean) checks all 17 shares and
four certificates against the two admitted targets and reconstructs one
consistent history per key. It cannot rule out missing signatures outside
this run or a rollback of signer storage. The replacement replica needs
only the pinned registry, an independently authenticated checkpoint digest
and the exported bucket, checkpoint and two round-4 certificates. It derives
height 1 with ID 0 spent and ID 2 live. The deterministic schedule shows
one recovery after a partition. General progress remains open.

### Two successive payments

The live profile assigns each new resource a fresh ID. At height `h`,
slot 1 creates Bob's ID `2h − 1` and slot 2 creates Carol's ID `2h`.
The sole live input determines the credential needed for the next spend.
The driver supplies the two candidates and a preferred slot. Peers use
local monotonic timers, rotating proposers and signed updates. Each link
allows one send in flight so an unreachable validator cannot block the
others' receive loop.

| Stage | Required observation |
|---|---|
| Height 1 | A 2–2 split cannot decide. Restart peer 3, heal the split and commit ID 2 from ID 0. |
| Height 2 | A missing cell leaves the history, signer and guard unchanged. Fetch a checked copy, repair the corrupt mirror and let validators 1–3 decide without proposer 0. The returning validator verifies the decision. All four stores report ID 3 live and IDs 0 and 2 spent. |
| Recovery | Take all validator stores and one mirror offline. Fetch the complete bundle from the surviving mirror. Disconnect it, restore from genesis or the first checkpoint and open the wallet cell. Reject a shorter history, wrong-height votes, a false state with a matching digest, and damage to earlier evidence. |

[CertifiedPrefix](../lean/Protocol/Consensus/CertifiedPrefix.lean) compares
two lists of certified targets at contiguous heights under one committee
and starting offset. Given a common observation table and checked honest
histories at each shared height, the shorter list is a prefix of the longer.
The proof permits different signer subsets and rounds. Checking the chain
links and reconstructing the archive are separate duties of the replica.
A certificate bundle alone cannot establish that every honest signer
followed one persistent history. The demonstration stores its guard on
the same machine and assumes the two copies cannot roll back together.

### Which proposer can justify a change of lock?

For a checked trace of three honest responders in the four-key committee,
choose a holder of a highest saved lock at round `b`. Its turn falls in
`b, b+1, b+2, b+3` when all four rounds fit the wire format. The choice
is for the proof. No runtime exchange of private journals is needed.
The proposer's own precommit reservation supplies the prevote certificate.
A lower lock can accept that later certificate. Two highest locks at
the same round have the same target by checked quorum intersection.
If all are unlocked, use a jointly accepted fallback.

[`Window.progress`](../lean/Protocol/Consensus/RoundOpportunity.lean)
requires fresh slots at the selected turn, no intervening precommit
by the three responders and retention of verified evidence. The usual
service and authentication assumptions still apply. In the
[signed regression](../runtime/vertra-consensus/test_peer.py),
validator 0 locks slot 1 in round 0 and validator 1 locks slot 2 in
round 1. Starting from round 2, the latter restarts and waits until
round 5. Validator 0 refuses the unsupported switch. All three decide
slot 2 when validator 1 supplies the checked certificate.

The running peer saves each lock's checked prevote quorum separately
from its latest valid quorum. A stop before a reservation can leave an
unused file. Only the signer's authenticated state selects the active
lock. In the same quiet interval, `Window.newer_compatible` also permits
a checked quorum strictly later than the highest lock and earlier than
the selected turn. The [peer tests](../runtime/vertra-consensus/test_peer.py)
cover both recovery of the older proof and use of newer evidence.

### Changing locks and a current proposer

The peer also saves the quorum justifying a conflicting prevote before
asking the signer to reserve it. Replacing the latest cache cannot erase
either kind of evidence. The [journal test](../runtime/vertra-consensus/test_journal.py)
passes four captured journals and 14 signed ballots through Lean. It
rejects missing and replaced switch evidence. In the abstract signer,
staging a file does not change a vote. A reservation can survive a crash
without a release. An exact retry can release only the current ballot.
Recovery of the real signer, key custody and a guard that cannot be rolled
back together with the signer remain external assumptions.

Two results extend rotation in [Paper 2 §5.10](../papers/paper2/sections/validators.tex).
The current proposer can use the newest checked earlier quorum when its
inbox covers all three locks. Delivering each lock's backing before the
choice suffices. The peer can send just its newest checked earlier
certificate, since taking the local maximum preserves coverage. This
permits arbitrarily many earlier changes. Separately,
if the three reserve precommits in at most B distinct rounds in the next
3B + 3 rounds, one of B + 1 disjoint triples is clear. Recompute the
holder at its start. A compatible extension exists at a turn by offset
3B + 3, assuming it fits the wire range. This concerns a checked prefix,
with both journal rows and signature observations cut before the turn.
It never authorizes a rollback or bounds the time to reach that turn.

### One favorable round and its timing assumptions

The live run uses two-second phase timeouts and the routed run uses three.
Both exercise particular recovery schedules. The routed observer measures
healing to decision separately from each peer's local elapsed time. Neither
measurement alone bounds every stage in the model.

Use a round in which three honest validators, including the proposer,
enter within a time span `S`. Assume early messages are buffered and the
proposer already has a candidate and justification acceptable under all
three locks. After connectivity stabilizes, bound one-way delivery by
`D` and each local processing stage by `P`. Include signature checks,
proof checks, queueing and durable writes in the measured stage costs.

From the first entry, allow `S + P` for the proposal, then `D + P` each
for receiving the proposal and sending prevotes, receiving the quorum
and sending precommits, and checking the final quorum. Set the earliest
possible round expiry strictly later than `S + 4P + 3D`, allowing for
clock drift. [`RoundProgress.Run.Favorable.progress`](../lean/Protocol/Consensus/RoundProgress.lean)
derives both checked quorums and a decision by that bound, assuming a
responsive quorum, compatible journals, accepted offers and valid emitted
shares. An example with `S = 2`, `P = 3` and `D = 5` uses all 29 ticks.
Expiry at tick 30 suffices and expiry at tick 29 can prevent a decision.
The [observer](../runtime/vertra-consensus/measure.py) matches the first
attempt and authenticated receipt of an identical signed frame on one
directed link. It accounts for the declared clock errors at both ends.
For the model comparison, delivery starts at emission of the phase
and ends at verified acceptance. Thus verification and outbound queueing
are charged to delivery in this measurement. Local stage time runs from
readiness to emission or decision. Station admission and publication
have separate timers. If a required individual share is missing or late,
the observer leaves the round budget unset. A certificate can still
justify the next action in the runtime.

### Starting the clock at the missed turn

[RoundEntry](../lean/Protocol/Consensus/RoundEntry.lean) starts three
honest responders in fresh slots with initial skew at most `S`. When the
fourth proposer is silent, the three time out without voting or jumping
ahead. Each waits `W` and spends at most `R` more ticks closing the slot
and entering the next turn. All reservations survive. The successor is
fresh, its proposer is one of the three and its entry spread is at most
`J = S + R`.

Retain and recheck the backing for each lock. Allow `A` for preparing
and applying one newest eligible summary and `D` for transmission to
verified receipt. At `G >= J + A + D` the proposer has evidence covering
every lock. The wait starts on its own entry. Earlier arrivals must be
buffered and equal-time ties processed before selection. With the
remaining service assumptions above, a local successor timeout
`T > J + G + 4P + 3D` gives both quorum checks and agreement by
`W + J + G + 4P + 3D` from the first failed entry. This is a sufficient
schedule for one missed turn on a common clock.

The [observer](../runtime/vertra-consensus/entry.py) compares matching
signed frames and the recorded application of each certificate. The
local exercise uses equal timers `W = T`. The proposer waits 1.5 of
the 5 seconds before choosing. The [funded version](../runtime/vertra-consensus/funded_entry.py)
also checks the signed reading and owner proofs, brings back the fourth
validator and restores the agreed checkpoint. [Recorded measurements](PROTOCOL_IMPLEMENTATION_AUDIT.md)
apply only to the tested schedules.

### Several missed turns and catch-up

[RoundCatchup](../lean/Protocol/Consensus/RoundCatchup.lean) lets each
responder take a different path to the same round. The peer retains
one highest authenticated round per sender. Two distinct senders can
advance it to the lower of their two reports. At least one of them
had reached that round or later at emission. A jump closes the skipped
turns and preserves earlier reservations. Changing a lock still needs
the appropriate checked evidence.

Suppose each path contains between `m` and `n` timeouts and at most
`k` jumps. For a jump, both reports are sent by local entry plus `F`,
verified within `D_c` of emission and available by timeout. With the
same advance allowance `R`, the entry interval is bounded below by
`L = mW` and above by `U = S + n(W + R) + k(min(W, F + D_c) + R)`.
Use `J = U − L` in the gathering and timeout tests. With a responsive
proposer the decision bound is `U + G + 4P + 3D`. A further silent
fourth proposer costs another `W + R` in the upper bound and `R`
in the skew. This argument assumes a common tick rate and common
destination round.

The [restart test](../runtime/vertra-consensus/README.md#catching-up-after-two-missed-turns)
checks the signed evidence separately from the timing theorem. The
[recovery test](../runtime/vertra-consensus/README.md#continuing-from-a-checked-prefix)
compares full replay with a strict extension from a checked replica.
The operator retains the committee pin, prior checkpoint pin and token
from a local full replay outside the store. The target pin must also
come independently of the mirror. Both tests use a single epoch.

### Common entry after a partition

[RoundHeal](../lean/Protocol/Consensus/RoundHeal.lean) starts at the first
of three final reopenings and allows skew `S`. Two responders are already
at fresh turn `r`. Each transmits a status within `F` of both ends
reopening, including any remaining link outage. Allow `D_c` to receive
and verify it and `R` to advance. Put `C = S + F + D_c` and `B = C + R`.
Through `C` the lagging peer accepts no intermediate future report.
Through `B` no responder accepts a higher one. Fresh slots stay free
until the jump. With timer error `E` and `B + E < W`, the first
eligible pair takes the lagging peer to `r` before any expiry.

For a responsive proposer use `G ≥ B + A + D + E` and
`T > B + G + 4P + 3D + 2E`. All three decide by
`B + G + E + 4P + 3D` under the same service assumptions. With a silent
fourth proposer and no votes in that turn, use skew `B + 2E + R`
at the next turn. The [observer](../runtime/vertra-consensus/heal.py)
checks one trace. The clock allowances are supplied assumptions.

### Two jumps around a timeout

In [RoundStair](../lean/Protocol/Consensus/RoundStair.lean) peers start
at `b < m < r = m + 1`. The lagging peer hears the leading peer first,
then the middle peer at m, then the middle peer again at r. The high
report survives the first jump. Duplicating the intermediate report
cannot advance a peer already at m. A local timeout brings the middle
peer to r. The early peer's original alarm keeps running.

Use `J = F + D_c + R`, `I = S + J` and `U = S + W + E + R`. W is
the middle peer's short timeout and V is the long timeout at the other
two. The intermediate proposer waits H. Require `I + E < W`,
`U + J + E < H ≤ V` and `U + W + E < V`. The first jump completes
before the short timeout. The second precedes the intermediate offer.
With the prescribed report order, no interfering reservations, timely
summaries and service, require `G ≥ J + A + D + E` and
`W > J + G + 4P + 3D + 2E`. All three decide by
`U + J + G + E + 4P + 3D` from the first reopening. This argument
depends on different timeout allowances.

### The leading peer's original alarm

[RoundShared](../lean/Protocol/Consensus/RoundShared.lean) fixes a common
timeout W and gather G. Start at the middle peer's reopening. Let c
lower-bound the leading peer's reopening, and M lower-bound the first
jump's completion. Use `U₀ = W + E + R` and `Q = J + G + E + 4P + 3D`.
The two advances require `I + E < W` and `U₀ + J + E < M + G`.
For `J + A + D + E ≤ G`, `Q + E < W` and `U₀ + Q + E < c + W`, all
three decide by U₀ + Q under the same evidence and service assumptions.

If the leading peer expires by the offer and the fourth is absent,
two remaining unit votes cannot reach quorum. A sufficient test compares
the latest leading alarm with the earliest possible offer, allowing
error on both timeouts and the gather. The [observer](../runtime/vertra-consensus/shared.py)
leaves a gap between the sufficient tests. The extra loss of peer 1's
late proposal to peer 0 is part of the subsequent round-6 exercise.

### The next proposer after a single prevote

[RoundBuffered](../lean/Protocol/Consensus/RoundBuffered.lean) starts
at peer 2's entry into six. Suppose peers 0 and 1 enter five in
intervals `[a₋,a₊]` and `[b₋,b₊]`. Peer 0 misses peer 1's offer
and times out. Its entry into six lies between `L = a₋ + W − E`
and `H = a₊ + W + E + R`. Its report completes the pair at peer 1,
which jumps by `J = H + F + Dc + R`. Set `K = G + E + 2P` for
each proposer's gather, offer and vote and `U = J + 3P + 2D` for
the last active decision. The observer checks three sets of conditions.

* Both peers enter before the offer, `max(a₊,b₊) + E < G`.
  Both proposers can prevote on their initial timers, `K + E < W`.
* Both copies arrive before peer 0 times out, `K + D < L`. Peer 1
  casts its lone prevote by then, `b₊ + K < L`. It keeps its lock.
* The renewed timers cover the jump and decision,
  `J + 2E < b₋ + G + W` and `U + 2E < G + W`. The two new
  round-six entries have time for both phases, `U + E < L + W`.

The error is counted on both gather and timeout. The longer bound
`W + E + R + U` starts at peer 2's entry into five. These are
sufficient conditions under the stated loss, verified evidence,
report order, service and clock assumptions. A completed payment
can have an unassessed deadline.

### Carrying the decision into height two

[HeightIsolation](../lean/Protocol/Consensus/HeightIsolation.lean) uses
the exact ballot message and the fixed-width height in the peer frame.
Adding the old prevote to the verified observations leaves the next
certificate check unchanged. Even one genuine advanced reporter and
a stale report from a different key cannot enable a jump. The ledger
separately checks that the certified output is the input to the next
spend. The [probe](../runtime/vertra-consensus/stale.py) exercises the
receiver directly with the admitted targets. The [operator report](../runtime/vertra-consensus/follow_report.py)
joins the two live station traces to the retained reader checkpoint.

### Reopening an admitted station

[RoundRejoin](../lean/Protocol/Consensus/RoundRejoin.lean) assumes a
committed guard and an idle signer image at height two. The first
current report from peer 2 names a positive round. Old-height frames,
current heartbeats in zero and repeats from 2 do not supply a second
sender. Before the local alarm, a verified report from peer 1 in round
one completes the pair. Closing zero and reserving a common first
prevote leave the same replay journal as uninterrupted operation.

The [live test](../runtime/vertra-consensus/restart_station.py) compares
the original and repeated admissions. It sends the old frames to the
restarted peer over TCP, checks actual retransmission and matches all
six active ballot shares to the decision. The [observer](../runtime/vertra-consensus/rejoin_report.py)
joins the station receipts, relay attempts, reservations and offline
reader evidence under independent committee and checkpoint pins.

### Interrupted publication

The [reader](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
chooses the recovery path while holding the writer lock. At the pinned
predecessor it rechecks the strict extension. At the target it confirms
by full replay, including the exact prior checkpoint. Any unrelated tip
or failed check stops the request. The [proof](../lean/Protocol/Storage/PublicStack/Recovery.lean)
counts at most one pointer change for one fixed request with atomic
replacement, surviving evidence and no intervening update. The local
exits fall immediately before publication at height 2 and immediately
after publication at height 3. Power-loss ordering remains open.

[Pieces](../lean/Protocol/Storage/PublicStack/Pieces.lean) relates the
two successive history checks to one longer ordered extension. The
[mirror client](../runtime/vertra-consensus/pieces.py) revalidates local
pieces and every complete file. Its cache has no authority to activate
a checkpoint. After an exit between downloads and another just before
the pointer change, the reader must still be at height 1. The retry
must publish height 3 and retain both payments' exact evidence.

### Submission before agreement and recovery afterward

At each height the issuer can go offline after both relays acknowledge
identical references for each station. The primary can then fail.
Each relay charges up to four attempts per recipient and scope before
connecting, including a lost acknowledgment. Only the issuer may renew
an expired window, using the same references and remaining attempts.
The [submission trace](../lean/Protocol/Routing/Submission.lean) derives
the combined bound of eight attempts per station from intact local
counters. The latest-entry check preserves all four digests and orders
renewals, including retries from the other path. The routed test holds a missing cell at height 1,
then checks the second decision with proposer 0 absent. A late proposer
verifies the inputs and both relayed certificates. The reader checks the
complete history after losing the original stores and one provider.
A separate cache and store extend a checked height 1 with a fixed
11 KiB allowance. The [reservation record](../runtime/vertra-consensus/budget.py)
binds the original inventory and limit. Under [the budget model](../lean/Protocol/Storage/PublicStack/PieceBudget.lean)
with an empty initial cache, successful remaining lookups fit exactly
when the inventory, distinct piece lengths, lost copies and unused
reservations fit together. Rollback of local records is excluded.
If the first lookup costs p and exits before installation, the cache
is still empty but p is spent. At the exact limit the remainder
equals all distinct piece lengths. One byte less leaves only x − 1
for a final x-byte piece. The routed check refuses before the last
provider request, repeats the refusal from disk and compares the
original pins, retained prefix evidence and active pointer.

For delivery, the [path theorem](../lean/Protocol/Routing/BucketPath.lean)
uses the exact frame and signing input consumed by the relay. Given honest
unchanged forwarding and matching signatures, two approved routes for the
same endpoints and bucket yield identical bytes and deterministic endpoint
results. The loopback runner switches the middle peer and rejects the first
route's envelope on the second. This does not assume route secrecy.

## Native storage, retrieval and availability

The validator needs the proposed bytes before voting. A later reader
needs the accepted bytes after the owner and validators have gone offline.
These are two uses of the same [object service](../runtime/vertra-network/objects.py).
The caller names the expected bytes by SHA-256. A provider can supply or
withhold them. Only the [ledger reader](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
can establish that those bytes belong to a particular certified history.

| Responsibility | Current check | Requirement for separate hosts |
|---|---|---|
| Fetch | Pin both TLS identities. Bound the request to a digest and the reply to one frame. Recompute the digest before using a response or cached object. | Distribute authenticated provider records and bind the requested operation, epoch and expiry. |
| Retain and replicate | Two local mirrors retain the explicitly published inputs and bundles for the run. Kill one and recover from the other. | Define the retention window for each object class, the number of independent failure domains, monitoring, and the response to loss of a copy. |
| Resolve | The issuer signs the spend references in a pinned context. A recovery inventory is a lookup hint. Replay checks the ordered history, cell, owner, votes and exact successor against independent pins. | Distribute pins independently across hosts and specify their renewal at epoch boundaries. |
| Repair and resume | A client replaces a corrupt copy only with verified bytes and reads it back. A retry reuses complete, rechecked objects in its own scope. | Schedule verification and replacement while a good copy remains reachable. Test restart during publication and interrupted downloads on different hosts. |
| Retrieve privately | An approved relay can deliver the whole bucket for offline selection. A direct mirror sees the requester and digest. | Bind private forwarding to the same expected object. Measure what timing, size, retries and provider choice reveal to each observer. |
| Prune and scale | The live reader needs every accepted archive and both quorums at every height. No history is pruned. | Retire a copy only after checking all outstanding replay and recovery obligations. Specify a versioned manifest for objects larger than one frame and verify reconstruction against the original address. |

The test exercises one lost provider on a shared machine. Availability
over a retention period requires actual storage and repair. A signed
receipt can record a provider's undertaking, but cannot ensure later
delivery. A stored proof, cached result or successful fetch never changes
the spent set. Only a checked commit or verified prefix extension can do so.

## Build from that transfer

| Workstream | Next implementation and completion test |
|---|---|
| Validators | Document the physical origin and calibration of signed measurements. Compare receipts and state roots across hosts with delayed and reordered submissions. |
| Consensus | With `--slot 2`, require voter 1 to reject a temporary marker of 2 and reopen the restored slot 1 decision with its round-2 lock, precommit and guard unchanged. |
| Network | Repeat controller recovery, relay delivery and mirror loss on separate hosts with independent guards. |
| ZK | The [bounded Groth16 owner profile](../runtime/vertra-zk/README.md) binds the 1×1 native V2 witness to the registered credential, operator commitment, ciphertext and exact signing input. The development transfer checks its public zero-opening payload separately. Next, extend to the selected private payload relation, verify setup approval and prove the backend and release-simulation premises for the chosen public view. [Native relation](../lean/Protocol/Transfer/PathSignature/NativeCommitted.lean) · [Release simulation](../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean) |
| Sheaf onion | Each relay authenticates its two adjacent handoffs and checks the edge capability, allowed operation, expiry and epoch. Extend the unchanged-byte path theorem to the transformations of the selected private packet format. Evaluate a reviewed packet construction, authenticated per-hop key establishment and padding against a named observer and collusion model. Keep full routes off the settlement ledger and private Hodge transport tokens at authorized endpoints. Test wrong hop, expiry, retry, route substitution, and the bytes, timing and size visible at each hop. The working signed relay currently receives the route file. [Handoff model](../lean/Protocol/Routing/Handoff.lean) · [Local relay](../lean/Protocol/Routing/LocalRelay.lean) · [Scherer, Weis and Strufe on the adapted Sphinx packet](https://publikationen.bibliothek.kit.edu/en/1000172321) |
| Private recovery and lifecycle | Bind recipient provisioning to the intended artifact, recipient, epoch and profile. Verify delivered ciphertext against a certified history pin before recovery. For presentation changes, keep the intermediate image private and apply the target sampler's coexact refresh before release. Test that the final ciphertext equals direct target encryption and that the intended recipient recovers the original message after disconnecting. Define committee handoff, key rotation, expiry and recovery from lost local state. [Held transport token](../lean/Protocol/Ephemeral/NativeTransport.lean) · [Refresh and migration theorems](../lean/Protocol/Transfer/PathSignature/NativeNoiseRefresh.lean) · [Pinned replay](../lean/Protocol/Storage/PublicStack/LocalChain.md) |
| Proof of Value | Start with one signed duty receipt binding the task, assigned performer, predecessor and checked result. Replay receipts into deterministic scores with specified rounding. Check that duplicate receipts earn no extra credit and measure what splitting one contribution across identities does to the score. Run scores in observation mode. Decide separately whether evidence justifies rewards, proposer selection or voting weight. [Existing score](../lean/Consensus/ProofOfValue.lean) |

### Delivery order and integrated demonstration

1. The local V2 ledger and wallet implement the direct unit-sign profile. Keep the shared-profile and V1 migration regressions on the release path.
2. The local V2 owner file is reusable at a later round at the same parent. Retain this property for general payments beyond the certified example.
3. Keep the repaired oracle contracts and signed spectral evaluator. Connect a measured input and an invariant predicate to a validator.
4. Deliver a checked, wallet-recoverable transfer with authenticated private provisioning. Compare all public proof and packet bytes to the approved observation. The exact recovery bound for the fresh-sign experiment concerns its specified view. A full-transcript privacy claim needs a new argument that also covers proofs, caches, retrieval and retries.
5. Keep the two-height run and four-prefix replay baseline. Keep comparing full replay and checked continuation. Keep the publication interruptions and three-reader comparison. Apply the same checks to a routed history.
6. Repeat the independent peer run across hosts with delayed traffic and separately held guards. Measure the assumptions above and specify how peers reach a favorable round.
7. Add the sheaf onion path to the same transfer. Keep the two-route bucket test and extend it to private packets and resubmission after proposer failure.
8. Exercise multi-epoch membership, secret rotation, operational recovery and the measured disclosure and performance budgets. Evaluate PoV receipts in observation mode before any decision about incentives or authority.

Paper 3 can proceed independently. Have an external algebra system produce certificates for a fixed finite-field chart and let a small checker reconstruct the polynomial identity. Measure certificate generation, size and verification against the same instance and the existing method. Preserve the exact transfer checker as a reference. A sampled proximity rule needs its own statement, challenge distribution and soundness budget before becoming an acceptance rule. [Finite-field chart criterion](../lean/Proximity/MCA/RationalSupportChart.lean) · [Paper 3 application and one-challenge example](../papers/paper3/sections/07-application-interface.tex)

**Demonstration target.** Alice authorizes a single fresh spend, submits it and goes offline. Bob receives the private recovery material separately. A relay authorized to retry delivery retains the signed transfer, its public verification evidence and an unexpired forwarding capability valid for the alternate path. When the first proposer fails, the relay wraps the same authorized bytes for the new path and resubmits them while Alice remains offline. Validators in a later round create one committed ledger effect. A replacement replica starts with an independently authenticated checkpoint and reconstructs the same state. Bob fetches the pinned ciphertext, checks it and recovers the original message. Record the authenticated state root, resource spend count, recovery result and per-observer transcript so each claim can be tested separately.

## Research that informs the decisions

- Use Monero's RingCT to decide which amount and authorization facts a verifier needs and what remains linkable on a repeat spend. Use Dandelion++ to define who observes the origin of a public broadcast. [Ring Confidential Transactions](https://www.getmonero.org/resources/research-lab/pubs/MRL-0005.pdf) · [Dandelion++](https://arxiv.org/abs/1805.11060)
- Use Cardano's EUTXO model to specify which context the spending rule reads. Use Praos to compare leadership, network assumptions and settlement when deciding how Vertra selects its validators. [The Extended UTXO Model](https://jmchapman.io/papers/eutxo.pdf) · [Ouroboros Praos](https://www.iog.io/papers/ouroboros-praos-an-adaptively-secure-semi-synchronous-proof-of-stake-protocol)
- Use Baez and coauthors' individual and collective token semantics for the equal-value resource test. Use Cushing and coauthors' workflow model for the steps between assigning a duty and crediting its verified result. The source ledger also tracks Gabbay on composable histories and the Swan–Kido–dos Santos architectural lineage. [Categories of Nets](https://arxiv.org/abs/2101.04238) · [Cushing et al.](https://doi.org/10.1109/TPS-ISA58951.2023.00036) · [Source ledger](SOURCE_LEDGER.md#protocol-comparisons-and-recovered-net-references)
