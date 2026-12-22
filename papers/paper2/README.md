# Proof-Carrying Transactions for Homotopical Encryption

**Paper 2 follows one Vertra transfer from owner authorization to a verified
recipient read.** Alice spends resource 0, worth seven units, to create
resource 1 for Bob. A validator must reproduce the update. A reader must
check which history contains it. A relay authenticates one handoff.
These claims have different evidence and trust assumptions. Section 5.7
adds a competing payment to Carol. Sections 5.8–7.2 ask how Carol can
spend that output at the next height, when validators can decide and
what they can check if the issuer has already disconnected.

[Read the manuscript](construction.pdf) · [Build entry](construction.tex) ·
[Technical inventory](DRAFT.md) · [Implementation plan](../../docs/VERTRA_IMPLEMENTATION_PLAN.md)

## Reading order and implementation map

| Manuscript | Question | Implementation or proof |
|---|---|---|
| [§1](sections/introduction.tex) · [§2](sections/coupled-construction.tex) | Which encrypted object does the transaction name? | [Two-slot manifest](../../lean/Protocol/Storage/CiphertextManifest.lean) |
| [§3](sections/owned-transfer.tex) · [§4](sections/certificates.tex) | What may be spent, and which proof does the checker consume? | [Executable transition](../../lean/Protocol/Transfer/Owned/Executable.lean) · [Resource firing](../../lean/Protocol/Ledger/OwnedFiring.lean) · [Stable owner message](../../lean/Protocol/Transfer/Signing/StableValue.lean) |
| [§§5.1–5.5](sections/validators.tex) | What does a weighted certificate authorize? | [Observation model](../../lean/Protocol/Oracle/SpectralSupport.lean) · [Registry](../../lean/Protocol/Consensus/ValidatorRegistry.lean) · [Certified update](../../lean/Protocol/Transfer/Owned/CertifiedVotes.lean) · [Vote journal](../../lean/Protocol/Consensus/VoteJournal.lean) |
| [§§5.6–5.8](sections/validators.tex) | When must two sets of precommits agree across rounds and heights? | [Lock rule](../../lean/Protocol/Consensus/RoundLock.lean) · [Checked ballots](../../lean/Protocol/Consensus/RoundBallot.lean) · [Journal replay](../../lean/Protocol/Consensus/RoundReplay.lean) · [Certified prefixes](../../lean/Protocol/Consensus/CertifiedPrefix.lean) |
| [§5.9](sections/validators.tex) | Which proposer can justify a payment, and how long does that round need? | [Highest saved lock and proposer rotation](../../lean/Protocol/Consensus/RoundOpportunity.lean) · [Buffered deliveries and both certificate checks](../../lean/Protocol/Consensus/RoundProgress.lean) |
| [§5.10](sections/validators.tex) | What if the lock changes before that proposer gets a turn? | [Compact signer and evidence](../../lean/Protocol/Consensus/RoundJournal.lean) · [Current proposer's inbox](../../lean/Protocol/Consensus/RoundProposal.lean) · [Compatible extension of a prefix](../../lean/Protocol/Consensus/RoundChange.lean) |
| [§5.11](sections/validators.tex) | How long should the proposer wait after a silent turn? | [Fresh slots, summary delivery and both quorum checks](../../lean/Protocol/Consensus/RoundEntry.lean) · [Timing comparison](../../runtime/vertra-consensus/entry.py) |
| [§5.12](sections/validators.tex) | What can a peer infer from two reports of later turns? | [Different paths to a common turn](../../lean/Protocol/Consensus/RoundCatchup.lean) · [Restart observations](../../runtime/vertra-consensus/catchup.py) |
| [§5.13](sections/validators.tex) | When do staggered restarts lead to a common turn? | [First pair and timing proof](../../lean/Protocol/Consensus/RoundHeal.lean) · [Matched reports](../../runtime/vertra-consensus/heal.py) |
| [§5.14](sections/validators.tex) | Can one retained report help a peer advance twice? | [Two jumps and a timeout](../../lean/Protocol/Consensus/RoundStair.lean) · [Timing observer](../../runtime/vertra-consensus/stair.py) |
| [§5.15](sections/validators.tex) | With shared timers, can the early peer still vote? | [Residual time and failed quorum](../../lean/Protocol/Consensus/RoundShared.lean) · [Paired traces](../../runtime/vertra-consensus/shared.py) |
| [§5.16](sections/validators.tex) | Can the next proposer recover after one isolated prevote? | [Buffered offer and renewed timers](../../lean/Protocol/Consensus/RoundBuffered.lean) · [Funded comparison](../../runtime/vertra-consensus/funded_entry.py) |
| [§5.17](sections/validators.tex) | Can the earlier reports or ballot advance the next payment? | [Height isolation](../../lean/Protocol/Consensus/HeightIsolation.lean) · [Receiver check](../../runtime/vertra-consensus/stale.py) |
| [§5.18](sections/validators.tex) | Which reports let a station advance after it reopens? | [First jump and prevote](../../lean/Protocol/Consensus/RoundRejoin.lean) · [Station restart](../../runtime/vertra-consensus/restart_station.py) |
| [§5.19](sections/validators.tex) | What can the signer release after a prevote reservation but before broadcast? | [Exact retry and support](../../lean/Protocol/Consensus/RoundResend.lean) · [Interruption report](../../runtime/vertra-consensus/resend_report.py) |
| [§5.20](sections/validators.tex) | What does a retry add if one peer already has the vote? | [Partial delivery and quorum checks](../../lean/Protocol/Consensus/RoundHandoff.lean) · [Delivery report](../../runtime/vertra-consensus/handoff_report.py) |
| [§5.21](sections/validators.tex) | What must survive a precommit interruption, and when can all three voters certify the payment? | [Lock and retained certificate](../../lean/Protocol/Consensus/RoundPrecommit.lean) · [Checked successor](../../lean/Protocol/Transfer/Owned/Precommit.lean) · [Precommit report](../../runtime/vertra-consensus/precommit_report.py) |
| [§§6.1–6.2](sections/replay.tex) | Can a reader reproduce the full checkpoint? | [Generic replay](../../lean/Protocol/Storage/PublicStack/History.lean) · [Weighted spend](../../lean/Protocol/Storage/PublicStack/CertifiedChain.lean) · [One height](../../lean/Protocol/Storage/PublicStack/RoundChain.lean) · [Several heights](../../lean/Protocol/Storage/PublicStack/ValidatorChain.lean) · [Full replay measurements](../../runtime/vertra-consensus/history.py) |
| [§6.3](sections/replay.tex) | Which evidence must Carol retain to check only the next payment? | [Ordered prefix](../../lean/Protocol/Storage/PublicStack/HistoryIndex.lean) · [Mirror inventory](../../runtime/vertra-consensus/bundle.py) · [Recovery comparison](../../runtime/vertra-consensus/continuation.py) |
| [§6.4](sections/replay.tex) | Was the checkpoint published before the reply disappeared? | [Publication proof](../../lean/Protocol/Storage/PublicStack/Recovery.lean) · [Process exits](../../runtime/vertra-consensus/CrashSuffix.lean) · [Retry checks](../../runtime/vertra-consensus/recovery.py) |
| [§6.5](sections/replay.tex) | How many bytes must a restarted reader retrieve? | [Verified pieces](../../lean/Protocol/Storage/PublicStack/Pieces.lean) · [Mirror client](../../runtime/vertra-consensus/pieces.py) · [Three readers](../../runtime/vertra-consensus/piece_run.py) |
| [§6.6](sections/replay.tex) | Will a resumed download fit the original allowance? | [Completion criterion](../../lean/Protocol/Storage/PublicStack/PieceBudget.lean) · [Reservations](../../runtime/vertra-consensus/budget.py) · [Routed readers](../../runtime/vertra-consensus/routed_recovery.py) |
| [§7.1](sections/routing.tex) | How do validators catch up and check replacement bytes? | [Timed peers](../../runtime/vertra-consensus/peer.py) · [Funded missed turn](../../runtime/vertra-consensus/funded_entry.py) · [Signer and rollback guard](../../runtime/hcp-relay-keys/src/round/series.rs) · [Storage providers](../../runtime/vertra-network/objects.py) |
| [§7.2](sections/routing.tex) | Can the issuer disconnect and the primary relay fail before admission? | [Reading verifier](../../lean/Protocol/Consensus/Observation.lean) · [Signed submissions](../../runtime/vertra-consensus/dispatch.py) · [Retry and renewal proof](../../lean/Protocol/Routing/Submission.lean) · [Validator station](../../runtime/vertra-consensus/station.py) · [Routed run](../../runtime/vertra-consensus/routed.py) · [Relay certificate change](../../runtime/vertra-consensus/rotation.py) |
| [§§7.3–7.6](sections/routing.tex) | What survives disconnection, redelivery or a change of route? | [Signed handoffs](../../lean/Protocol/Routing/Handoff.lean) · [Path independence](../../lean/Protocol/Routing/BucketPath.lean) · [Loopback transport](../../runtime/vertra-network/README.md) |
| [§8](sections/credentials.tex) · [§9](sections/adaptive-crs.tex) · [§10](sections/approved-execution.tex) | Which security claims apply to which owner proof? | [Bounded implementation](../../runtime/vertra-zk/README.md) · [Conditional release bound](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean) |
| [Conclusion](sections/conclusion.tex) · [Appendix](sections/lean-guide.tex) | Which results are conditional, implemented or still open? | [Audit](../../docs/PROTOCOL_IMPLEMENTATION_AUDIT.md) · [Parity register](../../SEMANTIC-PARITY.md) |

[Paper 1](../paper1/README.md) owns encryption, private recovery and the
one-use experiment. [Paper 3](../paper3/README.md) owns the coding and
proximity bounds. This manuscript uses those results only where the
transaction checks their hypotheses. It includes validator authority,
consensus safety, replication and routing because they affect what Bob
can verify. A general progress proof, committee changes, validator selection,
anonymous routing and private credential provisioning remain open. The [trade resumption
note](TRADE_RESUMPTION.md) explores a separate application.

## Reproduce the development transfer

### Check one height locally

The [series validator](../../runtime/vertra-validator/series.py) runs
[Series.lean](../../runtime/vertra-validator/Series.lean) on local files
without starting a peer or using the network. From `lean/`, use
`python3 ../runtime/vertra-validator/series.py --help` for the argument
order. The commands are `status`, `admit`, `resume`, `commit` and `export`.
Admission checks both candidates. Commitment checks the chosen spend and
both decision certificates. The [station](../../runtime/vertra-consensus/station.py)
uses the same `LocalValidator` through its compatible `validator.py` import
and takes the same local lock. [Run.lean](../../runtime/vertra-validator/Run.lean)
serves the separate weighted profile.

### Exercises

For the [Lean proofs](../../lean/Protocol/Vertra.lean) in §§3–7, run
`lake build Protocol.Vertra` from `lean/`. Run the following experiments
separately from the repository root. Their committee pins and proof inputs
belong to different profiles.

| Command | What to check |
|---|---|
| `sh scripts/check_vertra_validator.sh --series` | Run the [standalone validator](../../runtime/vertra-validator/README.md#checking-one-height-without-a-network) without a network. Check that a missing input leaves the signer idle and that all four stores commit and reopen slot 2 using supplied certificates. |
| `sh scripts/check_vertra_validator.sh` | The [weighted profile](../../runtime/vertra-validator/README.md) uses weights `(2,2,1,1)`. A hold leaves input 0 spendable. Fresh votes on a valid reading can authorize Bob's output 1. |
| `sh scripts/check_vertra_consensus.sh` | In the [scheduled one-height run](../../runtime/vertra-consensus/check.py), four unit-weight validators face a missed proposal, a split vote and an interrupted precommit. The audit checks 17 shares. The expected decision is Carol's output 2 in round 4. |
| `sh scripts/check_vertra_consensus.sh --live` | The [two-height run](../../runtime/vertra-consensus/live.py) starts separate timed peers, two storage providers and a fresh reader. Expect `0 → 2 → 3`, with live set `{3}`, spent set `{0,2}` and the same final history and checkpoint at all four stores. |
| `sh scripts/check_vertra_consensus.sh --routed` | The [routed run](../../runtime/vertra-consensus/routed.py) queues signed references for four stations, takes the issuer offline, then forwards the submissions. Compare full replay with a restarted download under an 11 KiB allowance. Both must open wallet bit 1. |
| `sh scripts/check_vertra_consensus.sh --entry` | Three peers time out of round 3 and the new proposer switches to slot 2 in round 4 using peer 1's earlier quorum. The targets are preapproved. |
| `sh scripts/check_vertra_consensus.sh --entry --funded` | Repeat the schedule with two admitted owner proofs and a signed reading. Peer 3 returns, checks the decision and commits the same payment. A fresh reader must recover live ID 2. |
| `sh scripts/check_vertra_consensus.sh --catchup --funded` | Two proposers miss their turns. Peer 0 catches up, switches to slot 2 in round 5 and repeats its signed precommit on restart. Omit `--funded` to use preapproved targets. |
| `sh scripts/check_vertra_consensus.sh --heal --funded` | Restart three peers in rounds 3, 5 and 5. Delay both reports to the lagging peer. Check the decision bound, signed switch and a fresh restore. Omit `--funded` for preapproved targets. |
| `sh scripts/check_vertra_consensus.sh --stair --funded` | From rounds 3, 4 and 5, peer 0 enters 4 and 5 with one retained report and two from peer 1. Check the unchanged lock before voting. Omit `--funded` to use preapproved targets. |
| `sh scripts/check_vertra_consensus.sh --shared --funded` | Under common timers, replay two independent committees through rounds 5 and 6. Check the lone prevote, both deadlines and Carol's balance. Omit `--funded` for preapproved targets. |
| `sh scripts/check_vertra_consensus.sh --follow` | [Spend the round-six output](../../runtime/vertra-consensus/README.md#following-a-recovered-payment) under the same pin. Check three old frames, two current heartbeats, backup delivery, Bob's round-one decision and both offline readers. |
| `sh scripts/check_vertra_consensus.sh --rejoin` | [Restart an admitted station](../../runtime/vertra-consensus/README.md#restarting-before-the-first-vote). Check two charged attempts, rejection of three old frames over TCP, two distinct current reports and the same lock as both uninterrupted voters. |
| `sh scripts/check_vertra_consensus.sh --resend` | Interrupt peer 3 after the first prevote reservation and before broadcast. Require the same share on retry, refusal of the other slot and matching certificates and checkpoints. |
| `sh scripts/check_vertra_consensus.sh --handoff` | Replace the backup relay's TLS certificate between payments. Interrupt 3 after delivery to 1 alone. Check a duplicate at 1 and first receipt at 2 on retry. |
| `sh scripts/check_vertra_consensus.sh --precommit` | With signed test targets at two heights, interrupt 3 after a precommit reaches 1. Check the retained lock, refusal of the other slot, the repeat at 1 and the first receipt at 2. |
| `sh scripts/check_vertra_consensus.sh --precommit --funded` | Restart the relay installer after Alice pays Carol. Interrupt the precommit on Carol's payment to Bob. Compare both certificate pairs at all four stores and recover wallet bit 1 by both offline paths. |
| `sh scripts/check_vertra_consensus.sh --pieces pieces.json` | Continue the funded two-jump vote for two more heights. Compare a full restore, two successive extensions and a single extension interrupted between pieces. Supply a new report path. |
| `sh scripts/check_vertra_consensus.sh --recovery recovery.json` | Interrupt the last download and both publications on a single reader. Expect one retry to publish height 2 and the other to confirm height 3. Supply a new report path. |
| `sh scripts/check_vertra_consensus.sh --continuation join.json` | Restore the two payments from genesis and from a separately checked first payment. A new process must recover Bob's output 3 and the same checkpoint. Supply a new report path. |
| `sh scripts/check_vertra_consensus.sh --history 4 history.json` | At fixed round 0, certify four payments and fully restore each prefix. Expect `0 → 2 → 3 → 6 → 7`. Supply a new report path. |

The quick forms of `--precommit`, `--entry`, `--catchup`, `--heal`, `--stair`
and `--shared` run without a proof setup. Their `--funded` forms and the
other consensus commands accept a final path to an existing development
setup containing `params.bin` and `vk.bin`. Omitting it creates a temporary
setup. The scripts use local Rust and Lean builds, Python 3 and loopback
sockets. The exercises with mutual TLS use OpenSSL for temporary identities.

At height one the live test splits the peers into pairs, restarts peer 3
and reopens the links. At height two it first withholds a valid copy of
the cell. Admission should hold without changing the signer. After a
verified copy returns, peers 1–3 should decide Carol's payment to Bob
while initial proposer 0 is offline. Peer 0 must verify the decision on
return. The recovery checks include a cold restore, extension from the
first checkpoint, an identical retry and rejection of earlier evidence
that has been damaged or replaced with votes from the wrong height.

In the routed run the source signs a reading for both candidates.
At **height one**, direct admission holds at 99 and rejects at 98 without
reserving a vote. The issuer screens these values before queueing.
At 100 it sends identical submissions on both paths. The test initially
withholds the cell, then takes the
primary relay offline. A retry through the backup must reuse the inbox.
After a verified copy returns, the 2–2 split should still prevent a
decision until the peers reconnect. At height two the backup delays
station 0's submission until peers 1–3 decide. Station 0 must then
verify the decision. A restart after publication must recover a missing
receipt without another vote. The [host guide](../../runtime/vertra-consensus/HOSTS.md)
describes enrollment and how to repeat the two faults. The test runs on
**one machine** with a separate directory and processes for each station.

### Reading the timing observations

The routed run checks each station with [preflight](../../runtime/vertra-consensus/preflight.py)
and runs the peers with `--measure` and `--delay-ms FILE`. These are
peer and station options. Each file contains four test delays in
milliseconds, one per outbound destination. To keep the observations,
set `VERTRA_OBSERVATIONS` to a new absolute directory path before running
the routed command.

A peer measures elapsed time within its own process. The test observer
separately times the active group from reconnection or completion of
the initial deliveries. The [comparison tool](../../runtime/vertra-consensus/measure.py)
matches sent and accepted frames and accounts for declared clock
uncertainty. A complete certificate can arrive before its individual
votes. A missing timing budget then means the logs cannot reconstruct
that schedule. The observations do not certify the clocks, a network
bound or independent hosts.

For the [missed-proposer comparison](../../runtime/vertra-consensus/README.md#after-a-silent-proposer),
record `--entry` or `--entry --funded` in a fresh directory. The three
logs must show both a verified receipt and the application of the newest
summary before the choice. The conditional deadline in `entry.json`
includes the missed turn. The [journal reader](../../runtime/vertra-consensus/Journal.lean)
checks the 14 ballots against the pinned committee and tests the missing
and substituted switch proofs. The funded restore in `funded.json`
checks the ledger independently of those times.

The [two-miss comparison](../../runtime/vertra-consensus/README.md#catching-up-after-two-missed-turns)
keeps each process clock separate. `catchup.json` records two distinct
reports for the jump and seven final voting events. The repeated
precommit must match the original share. The journal checks the
same number of distinct ballots as in the single-miss case.

In the [partition experiment](../../runtime/vertra-consensus/README.md#reopening-after-a-partition)
the timing interval begins with the first of the three final reopenings.
The observer uses both error allowances in `heal.json`. A bound computed
from one trace can be checked against that trace. It gives no deadline
for a different deployment.

The [two-jump exercise](../../runtime/vertra-consensus/README.md#catching-up-from-three-different-rounds)
reports the interval from the first reopening and the shorter interval
from the final proposer's entry. The [three-reader comparison](../../runtime/vertra-consensus/README.md#comparing-three-recovery-paths)
keeps those signers and their guards for the remaining two heights.

The [shared-timer comparison](../../runtime/vertra-consensus/README.md#one-timer-policy)
uses two fresh rosters and the same timer settings. It records each
deadline in `shared.json`. With funding enabled, compare each roster's
`journal.json` and `funded.json` against its own committee pin. The
[routed reader](../../runtime/vertra-consensus/README.md#a-fixed-allowance-for-the-routed-reader)
records inventory and payload bytes separately in `recovery-2.json`.
It keeps the same four enrolled validators for both payments. Compare
the two `reservation_boundary` cases following an exit before the first
download. The reader one byte short must stop before the last lookup.

With `--follow`, the reader has already verified the first payment when
Carol prepares the second. Recompute [`follow.json`](../../runtime/vertra-consensus/follow_report.py)
from the observations and three pins. Match `stale.json` against the
round-five sends and the isolated prevote. The probe uses the admitted
targets directly. Submission and the two live decisions use loopback.
A [separate TCP test](../../runtime/vertra-consensus/test_stale_transport.py)
restarts a peer with synthetic targets and requires two current senders
to advance past the old reports.

Use `--rejoin` to repeat the TCP check on the funded second payment.
The [operator report](../../runtime/vertra-consensus/rejoin_report.py)
compares the original and replacement processes, traces the first jump
and links all six active votes to the certificate pairs in the offline
reader comparison.

In `--resend`, all three active peers enter round one by timeout. Check
the [report](../../runtime/vertra-consensus/resend_report.py) against the
committee pin and the two checkpoint pins in order. The first broadcasts
from the replacement peer must carry the original prevote to 1 and 2.
A later message carrying a quorum alone cannot establish that delivery.

### Checking partial delivery and a relay certificate change

In the [handoff exercise](../../runtime/vertra-consensus/handoff.py),
only peer 1 has received the vote when peer 3 stops.
The [combined report](../../runtime/vertra-consensus/handoff_report.py)
checks that the retry leaves voters 1 and 3 at peer 1. Peer 2 then
receives its first vote from 3. Neither peer has a quorum at that point.
The [relay check](../../runtime/vertra-consensus/rotation_report.py)
compares the operator's certificate pins and signed submissions across
payments. The backup keeps its address and port. The live exercise must
reject both the retired TLS client and a submission signed for the old
relay pair.

Save the run in a fresh `VERTRA_OBSERVATIONS` directory. Set `VERTRA_KEYS`
to the Rust verifier. Save the original public configuration digest
from validator preflight separately. Supply it after the committee,
two checkpoints and SHA-256 fingerprints of the backup's old and new
DER leaf certificates. Both checks run offline
without Lean, private keys or listeners. Compare the results with
`rotation.json` and `handoff.json`. The TLS refusal is a live observation.

```sh
for report in rotation_report handoff_report; do
  python3 -B "runtime/vertra-consensus/$report.py" "$VERTRA_OBSERVATIONS" \
    "$COMMITTEE" "$FIRST_CHECKPOINT" "$SECOND_CHECKPOINT" "$BEFORE_BACKUP" "$AFTER_BACKUP" \
    "$BEFORE_CONFIGURATION"
done
```

The [installer tests](../../runtime/vertra-consensus/test_rotation.py)
also interrupt the [controller](../../runtime/vertra-consensus/backup_install.py).
With all services stopped, the replacement key pair staged and all public
pins still old, `approve` records the operator's pins and the state of the
first payment in `backup-install.json`. Retain its SHA-256 digest outside
the installation directory. A fresh `resume` process needs only that
directory and digest. It checks that already updated roles form a prefix
of the approved order, then updates the remaining roles. This assumes
intact local records and cooperative file locking. The [installation
guide](../../runtime/vertra-consensus/BACKUP_INSTALL.md) lists the
required pins and the order of the seven roles.

### Checking a locked precommit

The [`--precommit` exercise](../../runtime/vertra-consensus/precommit.py)
uses real signing processes and fixed test targets. It does not create
a funded payment. At height two, round one, compare
validator 3's precommit share and its backing prevote certificate across
restart. Once the replaceable cache is removed, a missing or damaged
lock file must prevent release. The original frame includes a separate
prevote that the retry omits. Peer 1 must retain precommits from 1 and 3.
Peer 2 must receive 3's precommit for the first time and have votes
from 2 and 3. Check the later decision separately.

Set `VERTRA_OBSERVATIONS` to a fresh directory for the run. With
`VERTRA_KEYS` pointing to the Rust verifier, check `precommit.json`
against the independently retained SHA-256 digest of the ordered
128-byte roster.

```sh
python3 -B runtime/vertra-consensus/precommit_report.py "$VERTRA_OBSERVATIONS" "$ROSTER_SHA256"
```

### Following the funded payment through both restarts

The [funded exercise](../../runtime/vertra-consensus/funded_precommit.py)
uses the actual sequence `0 → 2 → 3` on one machine. After the first
checkpoint is verified, two controllers exit during installation of the
approved backup leaf. Each replacement must check the original approval
against that same checkpoint. During the second payment, interrupt peer
3 after only peer 1 has received its precommit. Check the same share and
backing certificate on retry. All four stores must publish matching
certificate pairs and the same final checkpoint. With the mirrors offline,
full replay and extension of the retained first checkpoint must both
recover Bob's output 3 and wallet bit 1.

Use a fresh observation directory. Give the [funded report checker](../../runtime/vertra-consensus/funded_precommit_report.py)
the six pins from this run in the order used for `--handoff`, then the
approval digest retained independently **before** installation. Set
`VERTRA_KEYS` to the Rust verifier.

```sh
python3 -B runtime/vertra-consensus/funded_precommit_report.py "$VERTRA_OBSERVATIONS" \
  "$COMMITTEE" "$FIRST_CHECKPOINT" "$SECOND_CHECKPOINT" "$BEFORE_BACKUP" "$AFTER_BACKUP" \
  "$BEFORE_CONFIGURATION" "$APPROVAL_SHA256"
```

Compare the result with `funded-precommit.json`. The installation records
in `backup-install.json` and `installation.json` accompany `rotation.json`.
The checker verifies signed frames and both certificate pairs. It uses
records of the process exits, file identities, admission checks and
wallet reads. It does not repeat those operations.

### Public test inputs

The signed peer messages are public. The storage connections use mutual
TLS and the reader checks the bytes against independently expected digests.
The series uses a distinct credential for each of three owners. All
owner witnesses are public teaching inputs. The routed profile pins
the reading's source before enrollment. The signature authenticates the
supplied ticks without establishing sensor accuracy. The older V1/V2 history tests use a
separate fixture verifier.

## Results and assumptions

An exact-component commitment can remain fixed while the full encrypted
cochain changes. The protocol therefore names both objects in one manifest,
retains its root through authorization and accepted history, and uses a
separate native certificate to connect the selected ciphertext to its
original Hodge observation. Recipient recovery consumes the same contexts,
held transport token and available ciphertext bytes.

| Construction | Proved protocol behavior |
|---|---|
| Checked owned transfer | Acceptance derives the computed update, value preservation, input consumption, output creation and replay rejection. |
| Weighted acceptance quorum | Strictly more than two thirds of registered weight gives honest intersection under the strict one-third fault bound. Two quorums for the same slot agree when honest signatures come from one persistent journal per key. |
| Two-phase agreement | If honest signers preserve locks and require intervening quorums for a conflicting prevote, two precommit quorums at one height agree across rounds. Checked replay derives those rules when a common trace accounts for each honest signature under the fault bound. |
| Certified prefixes | At each shared height a common checked trace and observation table identify the complete target. For one committee and starting offset the shorter target list is a prefix of the longer. Equal lengths imply equal lists. Archive bytes and parent links require separate checks. |
| One favorable round | A responsive quorum including the proposer enters by `S`, accepts a common proposal compatible with its locks and buffers early messages. With valid emitted signatures, processing at most `P` per stage, delivery at most `D` per link and later expiry, every participant checks both quorums and decides by `S + 4P + 3D`. |
| Proposer rotation | Among three honest participants with a common checked trace, a holder of a latest lock gets a turn within four consecutive rounds. Assume no intervening precommits, fresh slots for all three at that turn and continued verification of earlier evidence. The holder's own journal justifies an offer compatible with all three locks. The decision budget starts on entry to that turn. |
| Changing locks | A fresh proposer with checked earlier certificates covering all three current locks can use its newest one. Separately, at most B distinct precommit rounds in the next 3B + 3 rounds give a compatible extension of a checked prefix by that offset, assuming the round numbers fit. Neither result guarantees timely entry. |
| One silent proposer | Three responders wait W and close the unused round with at most R extra ticks each. Initial skew S gives successor skew at most J = S + R. With summary work A, delivery D and local stage work P, gathering for G ≥ J + A + D and allowing a local timeout strictly above J + G + 4P + 3D suffice under the stated authentication and service assumptions. |
| Several failed turns | At most one of two distinct reporting keys is outside the three responders. An honest sender had reached at least the selected round. If the paths end at a common turn, their timeout and jump bounds give a new skew bound. Eventual convergence remains open. |
| Staggered restarts | Two fresh responders in the same higher turn can bring the third into it. Their verified statuses and the local advance must precede expiry. Earlier intermediate reports, higher reports and new reservations can invalidate the argument. |
| Three different rounds | The same signed high report can support two successive jumps when the middle peer times out and reports the next round. The early peer's timer keeps running. Neither jump authorizes a change of lock. |
| One isolated prevote | The first proposer retains its lock. Two reports bring it to the next turn under its renewed timer. The next proposer needs its own renewed timer and a buffered offer at both other peers. This is a sufficient schedule. |
| Crossing heights | A verified ballot on the old message adds no support to a new certificate. A frame with the old height cannot contribute to catch-up. The receiver knows the current height independently. The ledger still checks the link to the parent. |
| Restart after admission | A committed guard reopens the same idle cursor under faithful decoding. One advanced sender cannot close zero. The second current sender in round one enables the first jump before timeout. A common offer gives equal first prevote journals. |
| Retry after reservation | With faithful recovery of the unlocked step and deterministic signing, each retry yields the original share and preserves the journal. Repeated delivery cannot add another voter. Subsequent quorum formation requires separate checks. |
| Partial delivery | After verified retry, the first peer keeps its table and the other gains exactly the missing vote. With the other two verified shares and enough registered weight, both peers can check the same ordered prevote certificate. |
| Locked precommit | Under faithful reopening and retention of the backing file, a reachable precommit cursor determines the lock and checked prevote list. Inserting the verified precommit alone leaves every prevote check unchanged. |
| Calibrated judgment | The admission and review tests on a supplied reading have three possible supports. The executable classifier agrees with their Heyting projection and the real-valued rule. |
| Off-chain handoffs | Adjacent signed advertisements agree on the session, epoch, directed peers and capability. With unchanged forwarding and matching signatures, two approved paths deliver identical bytes to the same endpoint checker. |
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
| Bounded pieces | With exact verified bytes, a restart costs one copy of each distinct missing piece if there is no further loss. The ordered suffix must still pass the pinned ledger checks. |
| Interrupted publication | For a fixed checked request with exclusive access, an atomic pointer and intact evidence, a successful reply implies exactly one publication. Confirming a lost reply replays the active history and checks the original predecessor. |
| Checkpoint continuation | The generic proof-packet reader checks an exact prefix and replays the suffix from the checkpoint. The multi-height validator normally replays every quorum from genesis. A strict extension can reuse a locally checked prefix with a separately retained token binding the committee, checkpoint and detached pairs. It still checks the retained objects and both quorums for every new height. |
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

The multi-height signer uses a separate durable guard to detect an older
node snapshot while the guard is intact. Rolling back both directories
together or copying a signing key remains outside the guarantee.
The local runs do not establish that peers will reach a favorable round.
The next proof step is a private payload relation with approved setup and an argument for
the full released view. Submission expiry applies to the signed references.
Private provisioning and multi-epoch operation remain open.

## Additional examples and Lean entry points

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
