# Protocol implementation audit

Updated December 23, 2026. This audit covers ZK, transport, sheaf onion
routing, consensus, Proof of Value and validators. The December 10
baseline and its original implementation sequence remain below for
comparison. The dated updates describe subsequent work. The
[Vertra implementation plan](VERTRA_IMPLEMENTATION_PLAN.md) tracks
the open work, and [Paper 2](../papers/paper2/README.md) locates the
protocol claims. Archived code supplies migration evidence only.

## Follow-up on December 23, 2026

### Idle voter rejects a marker matching its preference

In two [loopback runs](../runtime/vertra-consensus/README.md#proposal-preference-on-isolated-restart)
with fresh signers and synthetic targets, voter 0 started with `--slot 2`
and a temporary decision marked 2. Both round-2 certificates matched
the originals for slot 1. The isolated peer failed certificate verification
before logging any startup event.

With `--slot 2` unchanged, a fresh process reopened the restored slot 1
decision and logged only `context` and `reopen`. Both runs also passed
the same refusal and recovery checks with `--slot 1`. Voter 0 stayed
idle and unlocked. Its signer state and guard did not change.

### Idle voter reopens with either proposal preference

In two [loopback runs](../runtime/vertra-consensus/README.md#proposal-preference-on-isolated-restart)
with fresh signers and synthetic targets, the controller started isolated
voter 0 twice from the same restored decision. It confirmed `--slot 1`
on the first command and `--slot 2` on the second. Each process logged
only `context` and `reopen` and served an empty connection.

Both preferences reopened height 2, round 2, slot 1. The saved marker,
both certificates, signer state and guard retained their contents,
inodes and modification times. The signer stayed idle with no lock.
The controller checked the two local restart logs separately.

### Idle voter rejects the wrong saved slot

In two further [loopback runs](../runtime/vertra-consensus/README.md#wrong-slot-on-isolated-restart),
voter 0 learned the height-2 decision by relay. With every peer link
closed, it rejected a copy with both certificates intact and only the
slot changed from 1 to 2. It recorded no startup event. Restoring the
original directory produced only `context` and `reopen` for round 2, slot 1.

The signer reported no vote or lock before the attempt, after refusal
and after recovery. Its state and guard files stayed unchanged. In the
same runs, voter 1 rejected the same mismatch with its slot-1 lock intact.

### Wrong slot on isolated restart

In two [loopback runs](../runtime/vertra-consensus/README.md#wrong-slot-on-isolated-restart)
with fresh signers and synthetic targets, the controller changed only
the saved slot from 1 to 2 in a copy of voter 1's height-2 decision.
Both round-2 certificates matched the originals byte for byte. The Rust
checker verified each for candidate 1 and rejected each for candidate 2.

Voter 1 refused the decision before recording any startup event and
reopened round 2, slot 1 after the controller restored the original
directory. All four isolated restarts preserved signer states and guards
and produced no new ballots. Offline replay reproduced the original
report byte for byte. Only the live controller observed the refusal.

### Wrong phase on isolated restart

In two [loopback runs](../runtime/vertra-consensus/README.md#wrong-phase-on-isolated-restart)
with fresh signers, voter 2 received a temporary decision containing the
same prevote certificate in both positions. The Rust checker accepted
the copied file as prevotes for height 2, round 2, slot 1 and rejected it
as precommits with the same roster and target.

The isolated peer failed certificate verification before writing a
startup event. Once the controller restored the original pair, voter 2
reopened the decision without voting. The signer state and guard stayed
unchanged. Offline replay rejected the substituted precommit file and
reproduced the intact report byte for byte.

### Mixed rounds on isolated restart

In two [loopback runs](../runtime/vertra-consensus/README.md#mixed-rounds-on-isolated-restart)
with fresh signers, voter 3 retained its round-2 lock while a new process
read a temporary decision for height 2, slot 1. The Rust checker verified
the round-1 prevotes and round-2 precommits separately. The peer rejected
the pair during certificate validation before emitting a startup event.

The refusal left the signer state, guard and temporary decision unchanged.
After the controller restored the original directory, a fresh process
reopened round 2, slot 1 without voting. This check uses the live controller.
The public replay still covers the original five process logs.

### Isolated restart after the staggered decision

The [loopback exercise](../runtime/vertra-consensus/README.md#isolated-restart-after-the-staggered-decision)
stopped every peer, closed the forwarding gates and blocked each peer
link. The four successful restarts ran one at a time. Each reopened the saved
height-2 decision for round 2, slot 1 and served an empty connection.
The complete restart logs contained only `context` and `reopen`.

The Rust signer still reported voter 0 as idle. Voters 1, 2 and 3 kept
their round-2 precommits and locks. The decision files, signer states
and guards retained their contents, inodes and modification times after
each restart. The original public report still replayed byte for byte.
The restart checks rely on the live controller and local files.

### Offline replay of the staggered recovery

The [offline checker](../runtime/vertra-consensus/README.md#offline-replay-of-the-staggered-recovery)
reproduced the report byte for byte from a separate copy of 23 public
inputs. The roster digest came from the enrollment log. The copy excluded
the saved report and all signer homes. The Rust helper verified both
height decisions, the separate round-1 lock, the recovered precommit
share and the signatures on all 12 forwarded frames. The five logs
matched 21 distinct acceptances to directed sends.

In this run voter 1 discarded the copies 247.1 and 249.5 ms after entering
round 2. Voter 2 added voter 3 once, at least 2766.0 ms before its deadline.
The checker rejected a changed frame, a round-1 lock substituted for the
round-2 prevotes and a support event moved exactly to the conservative
deadline bound. It also rejected a repeated sender in the catch-up record.

These timing checks use local monotonic clocks. The signatures authenticate
the votes and frames. The observer still supplies the timestamps, the
interruption and the number of delivery attempts.

### Staggered recovery over loopback TCP

The [process regression](../runtime/vertra-consensus/README.md#staggered-recovery-over-loopback-tcp)
ran four voters on one machine with synthetic targets and real Rust
signers. Each used a seven-second timer for every phase. The controller
staggered the last prevotes and interrupted voter 3 after voter 1 alone
had applied its precommit. Voter 3 reopened without the replaceable
cache and sent the same signed share and supporting prevotes.

Voter 1 recorded two discards in round 2 with no precommit support.
The controller then forwarded the retry twice to voter 2. Its trace
recorded one change in round-1 support from `{2}` to `{2, 3}`. The
test bounds the deadline from the start of voter 2's precommit
operation, before the peer sets the alarm. It uses each receiver's
own timestamps and waits for the peer to record the outcome.

Three runs with fresh signers passed. The second discard at voter 1
occurred 151.0, 337.3 and 204.6 ms after round-2 entry. Voter 2 added
the share at least 2838.0, 2829.8 and 2861.8 ms before its deadline,
respectively. These are observations from the three runs.

Voter 3 counted the repeated proposal from voter 2 as one report and
caught up on the distinct report from voter 1. All three active voters
decided slot 1 from fresh round-2 votes. Voter 0 verified the relay
without voting. All four stores agreed byte for byte, and the Rust
checker verified all eight certificate files. The two certificates
contained exactly the six round-2 ballots recorded by voters 1, 2 and 3.

The controller selected the order of delivery. This exercise covers
that schedule on loopback. Independent hosts, funded admission under
this schedule and general progress remain open.

## Follow-up on December 22, 2026

### Idle voter verifies and reopens the decision

In the [height-two regression](../runtime/vertra-consensus/README.md#idle-voter-verifies-and-reopens-the-decision),
voter 0 rejected a signed relay combining round-1 prevotes with round-2
precommits for slot 1. Both certificates verified separately. The
rejected relay produced no acceptance event or decision files. Voter 0
then accepted the matching round-2 pair from the same voter and stored
the same decision as the three active voters.

Startup also refused the mixed pair on disk. After the test restored
the original prevotes, voter 0 reopened slot 1 in round 2. A separate
check used two Python processes and left the published files untouched
between them. Both verified the certificates with the Rust checker
and produced byte-identical signed decision frames. The signer stayed
idle and its state and guard files were unchanged. These local checks
used synthetic targets and passed the frames directly to the peer.

### Round-two agreement after the staggered retry

The [continuation](../runtime/vertra-consensus/README.md#round-two-agreement-after-the-staggered-retry)
kept the reopened voter 3 in the exercise. Voter 2 timed out and
proposed slot 1 using the round-1 prevotes. Two copies of that proposal
gave voter 3 one report. Voter 1's round-2 prevote supplied the second
report. Voter 3 then caught up and applied the buffered proposal.

Voters 1, 2 and 3 each signed a fresh prevote and precommit and decided
slot 1 from votes. Each stored a certificate pair identical to the one
the test reconstructed from those six round-2 shares. All retained both
lock certificates. A separate run using elapsed time reproduced the decision,
and the Rust verifier checked all six stored certificate files.
These checks used synthetic height-two targets and signed frames
delivered in memory. They establish the outcome for this schedule only.

### Precommit retry between receiver deadlines

The [staggered test](../runtime/vertra-consensus/README.md#late-precommit-after-timeout)
gave both receivers the same seven-second timer. Voter 1 precommitted
one second earlier and entered round 2 first. Voter 3 reopened without
its cache. Both receivers processed two copies of the same signed retry.
Voter 1 gained no votes. Voter 2 still had time in round 1 and counted
voter 3 once alongside itself. Both retained the lock on slot 1 and
its prevotes. Neither changed its deadline, caught up or decided.

A separate check with elapsed time and signed frames delivered in
memory reproduced the split. Both deliveries finished before voter 2's
deadline. Both receivers' guard, signer state and lock files stayed
byte-identical. The continuation above follows the same voters into round 2.

### Late precommit after timeout

The [peer regression](../runtime/vertra-consensus/README.md#late-precommit-after-timeout)
used synthetic height-two targets and guarded Rust signers. Before
timeout, voter 1 counted precommits from 1 and 3. Voter 2 counted only
its own. Both closed round 1 at their ordinary deadlines, retained the
lock on slot 1 and entered round 2 with empty vote tables.

Voter 3 reopened without its cache and recovered the same signed
precommit and supporting prevotes. Two deliveries to each receiver
left the signer state, guard and lock certificate byte-identical.
Neither receiver gained a vote or a catch-up report, reset its timer
or published a decision. Voter 1 then accepted voter 2's new proposal
and prevote backed by the retained certificate.

The regression controls the clock at the deadline. A separate local
check let both seven-second timers elapse and reopened both receivers
after delivery. Each recovered the lock and empty round-2 vote tables.
Both checks delivered signed frames in memory. They cover individual
precommits. A verified decision carrying both certificates can still
be relayed from an earlier round.

### Funded recovery after a locked precommit

The [combined exercise](../runtime/vertra-consensus/README.md#recovering-both-payments-after-controller-and-voter-exits)
passed on one machine with a fresh development setup. The command
`sh scripts/check_vertra_consensus.sh --precommit --funded` ran 305
prerequisite tests before the two funded payments.

| Check | Observed result |
|---|---|
| Alice pays Carol | Round 6 spent output 0 and gave Carol all seven units at output 2. A reader verified and retained this checkpoint before Carol's spend. Lean replay checked four journals and 15 ballots. |
| Backup relay update | The first two controllers exited after four and five of the seven roles had switched. The third updated only voter 3 and the backup. The fourth wrote nothing. Each used the approval bound to the retained parent. |
| Voter 3 restarts | Only voter 1 had applied the original precommit. The backup charged a second delivery. Readmission preserved the parent, guard and reservation. The signer refused slot 2 and recovered the same 65-byte share and supporting prevotes without the replaceable cache. |
| Carol pays Bob | The retry left voter 1 with support from 1 and 3 and gave voter 2 support from 2 and 3. Neither had a quorum. Four further deliveries let voters 1, 2 and 3 decide in round 1. Voter 0 checked the relayed decision and later rebuilt a missing receipt without voting. |
| Publication and recovery | All four stores agreed on both certificate pairs and the final checkpoint. With writers and mirrors offline, full replay and extension of the retained prefix both found outputs 0 and 2 spent, seven units at Bob's output 3 and wallet bit 1. |

An earlier attempt reached the retry after two voters had already
advanced. Another stopped when a queued TCP connection reset. The
[loopback gates](../runtime/vertra-consensus/precommit_links.py) now
hold the four original directed sends until after the retry. A reset
connection supplies no frame. Each forwarded packet must match its
logged digest and pass the recipient's checks.

The staged second height allowed 30 seconds for entry and prevoting
and 600 seconds after precommit. Readmission took 66.851 seconds in
this run. Ordinary peers retain their configured phase timer. The
deciding processes accounted for nine matched receipts. Three more
used sends from the interrupted process, which also received two
prevotes. The five logs account for all 14 deliveries. The replacement
emitted no prevote, so the single-process round budget remains unset.

The [offline checker](../runtime/vertra-consensus/funded_precommit_report.py)
reproduced the funded report byte for byte from a copy without the
saved answer. The seven inputs came from the separate live log at
enrollment, configuration, each commitment and relay approval. The
[relay report](../runtime/vertra-consensus/rotation_report.py) also
matched byte for byte. Separate checks rejected a changed approval,
either changed checkpoint and a changed precommit timeout in the
interrupted process's log. The funded report's SHA-256 digest was
`27891c24ee7106215b3163ca21c05531728899b481276d8e0e1ebed608fa9196`.

[H201](../lean/Protocol/Transfer/Owned/Precommit.lean) certifies the
common successor under its checked-parent, delivery and runtime
assumptions. Process exits, disk continuity and wallet openings are
observations from this run. The stations shared one storage device.
General progress and recovery across independent hosts remain open.

## Follow-up on December 21, 2026

### A locked precommit and two installer exits

[Paper 2 §5.21](../papers/paper2/sections/validators.tex) and
[RoundPrecommit](../lean/Protocol/Consensus/RoundPrecommit.lean)
start from a reachable precommit reservation. Given faithful reopening
under the same guard and retention of the file for that reservation,
the recovered lock has the same checked list of prevotes. Exact retry
also assumes deterministic signing. A release leaves the journal and
lock unchanged. Inserting the verified precommit adds no prevote.

The [signed two-height exercise](../runtime/vertra-consensus/README.md#restarting-under-a-precommit-lock)
uses synthetic targets. After the first decision in round six the
signers advanced under both certificates. In the next height, voters
1, 2 and 3 precommitted slot 1 in round one. A local controller passed
3's precommit to 1 and waited for application before killing 3.
Readmission under the same guard preserved the reservation. The signer
refused slot 2. With the replaceable cache removed, separate launches
with missing and damaged lock evidence both failed before release.

The original frame occupied 581 bytes. The replacement sent 512 bytes.
The difference is the separate 65-byte prevote and its four-byte record
header. Both frames carried the same prevote certificate and identical
65-byte precommit. Peer 1 retained support from 1 and 3. Peer 2 went
from its own vote to support from 2 and 3. Each still needed the third
precommit. After the remaining deliveries all three active peers
decided. Voter 0 accepted a relayed decision. All four stores agreed on
both certificate pairs.

The [offline verifier](../runtime/vertra-consensus/precommit_report.py)
reproduced the report from the independently recorded roster digest
and public files after the temporary signers were gone. It checked
both certificate pairs, eight distinct signed frames and 14 directed
receipts across five local logs. The process exits, file continuity
and forwarding order are local observations. This exercise uses no
new owner proofs, payment publication or wallet replay.

The [backup installation test](../runtime/vertra-consensus/test_rotation.py)
extends the earlier installation check below. With the key pair staged
and services stopped, the operator kept the digest of a bounded
[approval](../runtime/vertra-consensus/BACKUP_INSTALL.md) outside the
installation directory. The first controller exited after updating
the issuer, primary and validators 0 and 1. The four-way preflight
refused that split. Another process resumed and exited after validator
2. A third updated only validator 3 and the backup. A further retry
replaced no leaf.

The test checked rejection before any additional write for a wrong
approval, a non-prefix installation, changed key or route, changed
receipt or history, altered guard or signer state, damaged attempt
record and a busy station. The connections and signed submissions were
real. Ledger records in this test were opaque fixtures. Recovery assumes
cooperative stopped services, an independently retained digest and
intact local storage. It does not cover a crash during key staging or
coordinated rollback of all stores.

### One delivery before restart and a new backup certificate

[Paper 2 §5.20](../papers/paper2/sections/validators.tex) and
[RoundHandoff](../lean/Protocol/Consensus/RoundHandoff.lean) compare
two receivers of the same verified prevote. At peer 1, further copies
leave the verified table unchanged. At peer 2, first receipt adds only
voter 3's support for this target. The concrete three-signature
comparison requires both peers to have already checked the other two
signatures. The isolated receivers in this run lack those signatures.

The [funded handoff](../runtime/vertra-consensus/README.md#restarting-after-the-first-delivery)
retained the committee, guards and first checkpoint across a stopped
change of the backup relay's key and certificate. At the same endpoint,
the original client and route worked before the change. Afterwards the
station refused the old signed path over the new connection and refused
the retired client with the new authorization. The new pair worked.
The probes left the payment queues untouched. The issuer then authorized
the second payment.

A [separate installation test](../runtime/vertra-consensus/test_rotation.py)
stopped the public file updates after the issuer, primary relay and two
validators had switched. The four-way preflight rejected the split.
With the same approval, installation resumed at the three remaining
roles. A third pin, an unrelated change or a busy validator blocked
repair before any further write. The controller stayed available and
the new backup key pair was already installed.

In the funded run the controller waited for voter 1 to accept the
signed frame before interrupting voter 3. Voter 2 was isolated.
Readmission took 110.514 seconds. The backup charged a second
delivery and the signer refused the other slot. The replacement sent
the original frame to 1, which still held votes from just 1 and 3.
Voter 2 received the frame before hearing the proposal. Only then did
1 and 2 exchange messages. The three active voters decided in round
one. Voter 0 learned the decision by relay. Each of the four stores
contained the same quorum certificates with exactly one copy of the
reserved share in the second prevote certificate.

The second-height latency summary matched 13 receipts. It
excluded the 3-to-1 frame because both processes sent identical bytes.
The [five-log check](../runtime/vertra-consensus/resend_trace.py)
matched 15 first receipts including the interrupted process's
incoming proposal, then paired the duplicate separately. It used local
event order and the controlled link openings without comparing clocks.
Readmission time is one local measurement.

Station 0 restored a missing receipt without voting. With the writers
and providers offline, the resumed and cold readers verified the same
history and both certificate pairs. Bob held seven units at output 3.
Both readers opened bit 1. The interrupted download required 11,362
bytes of allowance. With one byte less the reader stopped before the
final request.

The [relay](../runtime/vertra-consensus/rotation_report.py)
and [combined](../runtime/vertra-consensus/handoff_report.py) checks
reproduced the saved reports byte for byte using the independent
committee, checkpoints, old and new leaf pins and original configuration
digest. That digest binds the issuer and observation keys. The live TLS
results, guard state and prior file identities remain operator observations.

On copies of the public evidence, the combined check rejected a changed
original configuration pin, swapped leaf approvals, a missing duplicate
receipt, a missing backup charge and an altered first reading. The full
run used `sh scripts/check_vertra_consensus.sh --handoff` with a
development setup. On macOS, the download subprocess must be able to
reopen its main script. A preliminary run launched from standard input
stopped at that step. The results above come from the complete rerun.

### Standalone validation and retry of a reserved prevote

The [series validator](../runtime/vertra-validator/README.md#checking-one-height-without-a-network)
and the [station](../runtime/vertra-consensus/station.py) share one local
interface and one exclusive lock. The validator accepts files and a
supplied interval. The station authenticates the submission, collects
the objects and runs the peer. In the local `--series` exercise a missing
cell left all four signers uninitialized. With both candidates admitted,
all four stores checked the supplied certificate pair, published slot 2
and reopened it. [ValidatorChain](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
checks the requested height under the store lock before publishing.
Export checks both the height and the predecessor before creating its
destination.

[Paper 2 §5.19](../papers/paper2/sections/validators.tex) and
[RoundResend](../lean/Protocol/Consensus/RoundResend.lean) cover a lost
prevote under faithful recovery and deterministic signing. An exact
retry preserves the reservation. A competing target is refused and
a repeated share adds no second voter. Delivery is a separate check.

In the [funded exercise](../runtime/vertra-consensus/README.md#restarting-after-reserving-a-prevote),
the committee committed the first payment in round six. At height two
the controller stopped peer 3 after signing and before broadcast.
The backup charged a second delivery of the same submission. Under
the original guard, station 3 took 63.664 seconds to readmit the
payment and refused a prevote for slot 2. The replacement's first
signed frame to both 1 and 2 contained its original slot-1 share.
The [trace checker](../runtime/vertra-consensus/resend_trace.py)
matched 14 receipts to directed sends across five peer logs using
local event order. The four final logs alone account for 13. Voters
1, 2 and 3 decided in round one. Peer 0 learned the decision by relay.
The same 65-byte share occurred once in each store's copy of the
prevote certificate.

The [report checker](../runtime/vertra-consensus/resend_report.py)
reproduced the complete report from the public observations, the
enrolled committee pin and both independently hashed exports.
Station 0 recovered a missing receipt without voting again. With
writers and mirrors offline, the cold and resumed readers verified
both certificate pairs and the same history. Bob held seven units
at output 3. Both readers opened bit 1. A budget of 11,362 bytes
covered the interrupted download. With one byte less the reader
stopped before requesting the final piece.

A separate run with another proof workload in progress missed the
round-one condition. Readmission took 122.450 seconds. Both uninterrupted
voters timed out of round one. All four stores verified the same
round-two decision for slot 1. The test rejected that run as evidence
for the round-one retry. The driver now saves the interrupted log and
second-height summary before checking the requested round.

A second preliminary run passed the vote check but stopped during
export when the worker path changed mid-run. The complete run above
used a fresh committee and the same code throughout. The 120-second
alarm is a local test setting. All guards shared one device.

### Restart between admission and the first vote

[Paper 2 §5.18](../papers/paper2/sections/validators.tex) and
[RoundRejoin](../lean/Protocol/Consensus/RoundRejoin.lean) describe the
first jump after an idle signer reopens. The proof assumes faithful
recovery under the committed guard, authenticated current reports and
no intervening local action or alarm. It identifies the first qualifying
pair and the resulting prevote reservation.

In the [funded restart](../runtime/vertra-consensus/README.md#restarting-before-the-first-vote)
four validators committed the first payment in round six. The journal
check covered 15 ballots. A reader restored Carol's seven units before
she spent output 2. At height two the controller killed station 3 after
admission and before launching its peer. Its replacement used the same
inbox, signer image, guard and parent history. The roster and candidate
bytes matched after readmission. With the issuer and primary offline,
the backup charged its second attempt for the same submission.

Peer 3 received a current round-one report from 2. It discarded three
old frames over loopback TCP, including the voted frame, and recorded
eight exact repeats from 2. A round-zero heartbeat from 1 still left
the signer idle. The first round-one report from 1 completed the pair
11.928 seconds after local entry, inside the receiver's 25-second
alarm. The [observer](../runtime/vertra-consensus/rejoin_report.py)
matched all 24 accepted height-two frames to directed sends. The three
active signers retained the round-one lock on slot 1. Their six shares
matched the two certificates. Uninterrupted stations 1 and 2 provide
the comparison on this same payment. Station 0 learned the decision
by relay and recovered a lost receipt.

All four stores agreed. After shutdown both offline readers recovered
the same two certificate pairs, history, state and wallet bytes. Only
Bob's output 3 was live with seven units. Both readers opened bit 1.
The extension completed at 11,362 bytes and stopped before the final
lookup with one byte less.

This run used two stages. The first observer stopped at the first
checkpoint on twelve repeated reports. After adding checks that each
repeat matched the recorded sender, round and frame, the controller
rechecked the original logs and rebound the same loopback addresses.
No log or signer state was reset. The final driver limits retry sampling
to the restarted peer and isolates the late proposer until decision.
The elapsed times describe this one development machine. All guards
shared a device and the test used development keys.

### Spending the recovered output under one committee

[Paper 2 §5.17](../papers/paper2/sections/validators.tex) and
[HeightIsolation](../lean/Protocol/Consensus/HeightIsolation.lean)
start with a locally determined height and a fixed committee.
`check_unchanged` uses the exact verified ballot message. The old
observation cannot supply a new vote. `catchup_iff` uses the eight
height bytes in the signed frame prefix. The old report changes
neither the enabled jump nor the ranked sender pair. `one_sender`
allows one current advanced sender. `buffered_successor` supplies the
first precommit certificate and leaves the second to be checked
independently. The ledger checks the parent link and the spend.

In a [funded run](../runtime/vertra-consensus/follow.py) on one computer,
the same four stations, signing keys and guard directories served both
heights. A missing cell first held station 0. After repair the active
peers reached round six with one isolated prevote from round five.
The replay of four journals checked 15 ballots and rejected missing
or replaced switch evidence. All three active peers had decided by
10.342 s after peer 2 entered six and 19.410 s after it entered five.
The respective bounds were 10.673 s and 19.755 s rounded up, with
1 ms of clock error and 2 ms of timer drift. Station 3 checked the
relayed decision. The reader independently restored Carol's output 2
before she prepared the successor.

Both relays had the same signed submissions. At the second height the
backup delivered to all four stations with the issuer and primary offline.
After admission and before peer launch the [probe](../runtime/vertra-consensus/stale.py)
matched the two old report frames and the voted frame to their original
digests and verified the old signatures. A temporary receiver at
station 0 rejected all three and a newly signed envelope carrying the
old vote. It accepted two current heartbeats, stayed in round zero
and left all four node and guard snapshots unchanged. These calls
exercise `Peer.receive` directly. Live peer delivery and timers are
separate tests.

Peers 1, 2 and 3 decided in round one. The controller observed the
three decisions 3.846 s after release. This includes startup and the
missed turn. Their individual round-one times were 546–582 ms rounded
outward. Station 0 started its peer afterwards and verified the decision
by relay. Reopening its decision restored a missing receipt without
another vote. The [report checker](../runtime/vertra-consensus/follow_report.py)
matched all eight receipts and both delivery records. The traces matched
20 and 28 accepted frames to sends, with no unmatched acceptance.

After provider shutdown, the retained-prefix reader and a new reader
at genesis agreed on both checkpoints, both detached certificate pairs,
the final history, state and wallet bytes. Only Bob's output 3 was live
with seven units. Both readers opened bit 1. The exact-limit extension
completed at 11,362 bytes and the 11,361-byte reader stopped before the
last lookup. The guard directories share a physical device. The
[funded restart](#restart-between-admission-and-the-first-vote) above
extends this check to the live peer socket.

The [peer restart regression](../runtime/vertra-consensus/test_stale_transport.py)
covers the TCP part with synthetic admitted targets and the real signer.
Peer 3 restarted at height two. After peer 0 reported round four, both
old reports, the old vote frame and an exact retry of the current report
left its cursor and guard unchanged. A current heartbeat confirmed
delivery through the queue. Peer 1's current round-two report enabled
the jump to two. The recorded pair matched the current signed frames
and the next process reopened round two without casting a ballot.

### Recovery after a lone prevote

[Paper 2 §5.16](../papers/paper2/sections/validators.tex) and
[RoundBuffered](../lean/Protocol/Consensus/RoundBuffered.lean) start
the recovery clock when peer 2 enters round 6. Peer 0 misses the late
round-5 offer. Peer 1's only prevote in that round renews its timer
without changing the round-2 lock. Peers 0 and 1 buffer the same
authenticated proposal and prevote from peer 2. Peer 0 times out.
Its report and the one already retained from peer 2 bring peer 1 to
round 6. Two deliveries and three local stages then suffice, subject
to the stated timing, lock, service and report assumptions.

The [observer](../runtime/vertra-consensus/shared.py) budgets 1 ms of
absolute wall-clock error at each event and 2 ms independently for
each duration and timer. It bounds a reset from the preceding offer
because voting can reset a timer before the vote event is recorded.
Separating the duration and timer errors changes the earlier synthetic
round-5 bound from 14.131 to 14.135 s. The earlier round-6 observation
also fits the new test, with 10.285–10.290 s from entry against a
10.604 s upper bound.

The [funded command](../runtime/vertra-consensus/funded_entry.py)
enrolls a fresh committee for each order. The same 9 s timeout and
3.5 s gather apply in both. Each validator must admit both competing
spends, commit the selected one and retain its original guard. The
guard authenticates its canonical directory, so the replay process
gets a separate copy of the public registry. The harness checks the
authenticated signer status, roster, targets, state and guard files
before journal replay and after restoring the exported payment.
The fourth signer has closed the preceding round and contributes no
final ballot.

| First peer and final round | From final proposer's entry | From first entry |
|---|---|---|
| 1 in round 4, decision at 5 | 4.081–4.086 s within 5.105 s | 13.184–13.189 s within 14.223 s |
| 2 in round 5, decision at 6 | 10.221–10.226 s within 10.495 s | 19.275–19.280 s within 19.564 s |

Intervals enclose the last active decision. Upper bounds are rounded
up to milliseconds. The first order matched 21 frame deliveries.
The second matched 20. In the second order the initial alarm at peer 2
was due by 9.002 s and the earliest possible offer by peer 1 was at
least 13.047 s after the first entry. Even peer 1's unrenewed alarm
would have expired before peer 0 entered six. The renewed margins
were at least 3.061 s for peer 1 and 2.001 s for peer 2.

[Journal replay](../runtime/vertra-consensus/Journal.lean) verified
14 and 15 distinct ballots under the respective enrolled pins. Removing
or replacing the round-2 switch evidence failed in each case. The extra
ballot was exactly peer 1's round-5 prevote on slot 2. Both 8,879-byte
exports restored the same state root and Carol's seven units at output 2
with input 0 spent. The histories and checkpoints differed.

A preliminary run with several other proof and ledger jobs active
also decided in round 5, after 13.513–13.518 s. Reanalysis left
the sufficient margin on the leading peer's alarm negative by
65.3 ms. This is an unassessed timing result. The observer did
not issue a deadline for that decision. The two runs illustrate
why a checked transfer and a satisfied timing hypothesis must be
reported separately.

### A first lookup interrupted before download

The [routed reader](../runtime/vertra-consensus/routed_recovery.py)
keeps the damaged-cache test and adds two fresh transfer directories.
After the first mirror stops, the verified copy needed for the new
trials is republished on the surviving mirror. Both trials use the
same authenticated reader identity, inventory, prefix evidence and
pinned target. The downloader exits in a child process at the first
provider call, after the durable reservation and before opening a socket.
No piece has been installed.

The inventory was 1,287 bytes. The eleven distinct pieces totalled
9,051 bytes. The unused reservation was 1,024 bytes. The final piece
contained the detached certificate pair and required 649 bytes.

| Allowance | Left after exit | Verified payload | Left at stop | Result |
|---|---|---|---|---|
| 11,362 B | 9,051 B | 9,051 B | 0 B | All eleven pieces, exact suffix |
| 11,361 B | 9,050 B | 8,402 B | 648 B | Ten pieces, no final request |

The first charge remains spent. A new process on the short path stops
before asking for the last piece. Another retry makes zero provider
calls, changes no account field and leaves the destination absent.
The original checkpoint, target pin, active pointer, retained objects
and detached certificate pair remain intact. The exact-limit suffix
matches every file of the repaired download. The mirrors then stop.
A full restore and a checked extension agree on both payments and both
certificate pairs, leave only output 3 live with 0 and 2 spent, and
recover wallet bit 1.

The [proof](../lean/Protocol/Storage/PublicStack/PieceBudget.lean)
assumes an intact inventory and counter. It counts application bytes.
The test covers process exit on one host. TLS traffic, rejected replies,
power loss, storage rollback and continued provider availability remain
outside this accounting.

The station logs matched 32 and 25 deliveries, with no unmatched
accepts. At height 1 four required individual deliveries were absent
from the timed reconstruction and four transitions were early relative
to its all-sender rule. The timing observer left that budget unset.
At height 2 the three active stations supplied full coverage. Station 0
later recovered its missing receipt without voting again. The relay
logs were compared with all eight signed submissions and inboxes.

### Local verification

The aggregate Lean build passed. The new recovery and allowance
results use only the standard axioms reported by Lean. The local
suites passed 196 consensus tests and 20 network tests. The separate
preapproved and funded commands exercise distinct journal modes.
These checks use development keys on one computer. The measured
service bounds are specific to these traces.

## Follow-up on December 20–21, 2026

### The original alarm under a shared timer policy

[Paper 2 §5.15](../papers/paper2/sections/validators.tex) and
[RoundShared](../lean/Protocol/Consensus/RoundShared.lean) use the same
timeout and gather at every responder. A late start at the leading
peer can leave enough time to vote. If that peer's alarm expires by
the first offer, the remaining two unit votes cannot form a quorum.
This failure test assumes three possible voters, fresh slots and no
prior certificate for that turn. Failing the sufficient progress test
alone leaves the outcome open.

The [local comparison](../runtime/vertra-consensus/test_cluster.py)
used a 9 s timeout and a 3.5 s gather. Each run used independent
signing keys and preapproved targets under the same synthetic label.
Peers 0, 1 and 2 began in fresh rounds 3, 4 and 5. Peer 0 was locked
on slot 1 from round 0, peer 1 on slot 2 from round 2. Peer 2 started
unlocked with a verified copy of the round-2 certificate. Peer 0
retained its lock through both advances.

| First peer | Timing evidence from this run | Outcome |
|---|---|---|
| 1 in round 4 | At least 6.261 s remained on peer 2's alarm at the proposer's entry into round 5. The three vote decisions took 13.075–13.080 s from the first reopening, within the calculated 14.131 s bound. | Round 5, slot 2. |
| 2 in round 5 | From its reopening, the latest alarm was 9.002 s and the earliest proposal 13.079 s. The recorded timeout preceded the actual proposal by 4.136–4.141 s. | Only peer 1 prevoted in round 5. All three decided slot 2 in round 6. |

The [observer](../runtime/vertra-consensus/shared.py) matched 21 and
20 delivered frames. It uses 1 ms absolute wall error per event and
2 ms duration and timer error. All bounds are conditional on the logs,
clock allowances and service hypotheses. In the second run the harness
also withheld the late offer from peer 0. Peers 0 and 1 buffered peer
2's next offer. Peer 0 timed out and supplied the second high report
to peer 1. The decision after 19.337–19.342 s is a separate observation.
The initial analysis gave no deadline for recovery in round 6.
The December 21 follow-up above rechecks these same traces.

[Journal replay](../runtime/vertra-consensus/Journal.lean) checked
four histories for each run, with 14 and 15 distinct signed ballots.
An exact retry while the reservation was still current recovered
the lone prevote's bytes. They matched its emission digest. The
journal required this row and excluded a round-5 precommit. Removing
or substituting the switch evidence failed in both runs. Peer 3
verified the decision by relay without contributing a final vote.

### Routed recovery under one allowance

The [routed exercise](../runtime/vertra-consensus/routed.py) enrolled
four stations under one committee for both payments. Station 0 held on
the missing cell before signing. The four decided in round 1 after
the 2–2 partition healed. At height 2 the backup withheld station 0's
submission until the other three decided in round 1. On receiving the
submission, station 0 checked the relay. Reopening after the receipt
was removed reconstructed it without changing the signer, guard or tip.
The four stores all ended with Bob's output 3 and spent IDs 0 and 2.
The checkpoint was
`ac33e27f3e2e7e1199224619189c16db8a3897f479cd0debcba9a6b0524cb068`.

The observer matched 36 and 28 deliveries with no unmatched accepts.
The first round lacked the individual records needed for a timing
bound. Delivery logs and decision evidence remain separate checks.

The [recovery test](../runtime/vertra-consensus/routed_recovery.py)
withdrew both relays, the issuer, source and all four stations.
One reader checked the first payment and retained its own token.
Before requesting a piece it fixed an 11,264-byte allowance. It
exited after four distinct pieces, holding 2,310 bytes. The first
mirror stopped. The surviving mirror lacked the 1,024-byte checkpoint
slice. The restart kept that slice, replaced the damaged 100-byte tail
and rejected increasing the allowance by a single byte.

| Local download | Verified payload (bytes) | Inventory (bytes) | Sum (bytes) |
|---|---:|---:|---:|
| First payment from genesis | 8,879 | 253 | 9,132 |
| Interrupted extension from height 1 | 9,151 | 1,287 | 10,438 |
| Both payments from genesis | 16,587 | 333 | 16,920 |

The final balance was 826 bytes. Starting with a verified prefix
saved 6,482 bytes compared with a full download. Obtaining that prefix
separately and then extending it cost 19,570 bytes, or 2,650 more than
one full download. After the surviving mirror stopped, two separate
stores checked the same roots and station 0's exact detached pairs.
Both wallets recovered bit 1 from the same cell.

The [allowance](../runtime/vertra-consensus/budget.py) charges one
canonical inventory and the expected length of each missing piece before
trying the mirrors. One reservation covers the ordered set of mirrors.
A failed lookup or an exit before cache installation can forfeit it.
[Paper 2 §6.6](../papers/paper2/sections/replay.tex) and
[PieceBudget](../lean/Protocol/Storage/PublicStack/PieceBudget.lean)
derive the exact cost of completing an initially empty cache with no
more failures or losses. Local accounts must survive without rollback.
The counts exclude invalid responses, TLS and framing. Separate tests
cover concurrent fetches, an interrupted GET and exhaustion before
the next request. None of these tests establishes host independence
or power-loss durability.

## Follow-up on December 20, 2026

### Two jumps from three different turns

[Paper 2 §5.14](../papers/paper2/sections/validators.tex) and
[RoundStair](../lean/Protocol/Consensus/RoundStair.lean) give conditions
for three responders to meet after two advances. In the [funded
exercise](../runtime/vertra-consensus/test_cluster.py) peers 0, 1 and 2
reopened in rounds 3, 4 and 5. Peer 0 first heard from 2, then lost
that link. Peer 1's round-4 report completed the first pair. Its
round-5 report after timeout completed the second pair with the
retained report from 2. The [observer](../runtime/vertra-consensus/stair.py)
matched 23 frames in this execution.

Peer 0 learned the round-2 certificate for slot 2 in round 4. After
both jumps its guarded signer was closed through round 4, still locked
on slot 1 from round 0. There was no intermediate proposal, ballot or
switch file. The later round-5 prevote used the round-2 certificate.
Peer 3 verified the relay after the other three decided. The
[journal check](../runtime/vertra-consensus/entry_journal.py) replayed
14 distinct ballots across four signers. Removing or replacing the
switch certificate failed replay.

| Start of measured interval | Last of three vote decisions | Computed upper bound |
|---|---:|---:|
| First fresh reopening | 9.406–9.411 s | 10.762 s |
| Proposer 1 entering round 5 | 3.214–3.219 s | 4.482 s |

The fixture gave peer 1 a 6 s timeout and 2.5 s gather. Peers 0 and 2
each had a 15 s timeout and a 9 s gather. The bounds use observed
maxima, 1 ms absolute clock error per event and 2 ms local duration
and timer error. They exclude the earlier isolation and the later relay.
The argument depends on the order of distinct reports, the available
time and the certificate and service hypotheses. The [shared timer
comparison](#the-original-alarm-under-a-shared-timer-policy) above uses
the remaining interval on the leading peer's original alarm.

### Three readers of one funded history

The [comparison](../runtime/vertra-consensus/piece_run.py) continued
with the same four guarded signers. The last two payments used round 0
and four shares per phase. All four stores agreed on the sequence
`0 → 2 → 3 → 6`, leaving Carol seven units and outputs 0, 2 and 3 spent.
The height-3 checkpoint was
`003acbb7323befd5f113cecb2621d36abd4e4575e1d99ee7d1407a49aed743b7`.
The local run overlapped certification, prefix replay and export checks
in separate processes. Each reader had its own empty download cache.

| Reader | Verified payload (bytes) | Inventory (bytes) | Sum (bytes) |
|---|---:|---:|---:|
| From genesis | 24,685 | 413 | 25,098 |
| Two single-height extensions | 18,563 | 764 | 19,327 |
| One interrupted two-height extension | 17,320 | 1,935 | 19,255 |

[Paper 2 §6.5](../papers/paper2/sections/replay.tex) and
[Pieces](../lean/Protocol/Storage/PublicStack/Pieces.lean) account for
verified cache entries and losses. The first downloader exited with
code 73 after four pieces. The first mirror stopped. The second lacked
a 1,024-byte piece still in the cache. The [fresh process](../runtime/vertra-consensus/pieces.py)
rechecked that piece and replaced a different damaged entry of 106 bytes.
This made the 17,214-byte extension cost 17,320 payload bytes. Including
the serialized inventories reduced the saving over two extensions to
72 bytes. Counts exclude earlier prefix verification, failed replies,
framing and TLS. The first certificate pair here has three shares per
phase, explaining the 195-byte difference from the full height-3 export
in the earlier four-share run.

Both mirrors were offline during ledger verification. After staging
both new checkpoints the checker exited with code 81 before publication.
The active pointer still named height 1. A fresh checker verified the
same pinned request and published height 3 directly. All three readers
matched all three history roots, checkpoints and detached pairs. This
tests process interruption on one machine. Durability through power
loss and recovery on independent hosts remain untested.

### Common entry after a partition

[Paper 2 §5.13](../papers/paper2/sections/validators.tex) and
[RoundHeal](../lean/Protocol/Consensus/RoundHeal.lean) start the clock
at the first of three fresh reopenings. Two peers reopen in the same
higher turn. Both send a verified status to the lagging peer. Let
`B = S + F + D_c + R` cover restart skew, the wait after both endpoints
are up, delivery through verification and the local advance. The wait
includes the remaining time with a closed link. Through report delivery
the third peer accepts no intervening future round. Through B nobody
accepts a higher round. With fresh slots, no new reservations and
`B + E < W`, the first pair of distinct senders selects the higher
turn before expiry, including when several reports tie.

With a responsive proposer, the previous evidence and stage conditions,
`G ≥ B + A + D + E` and `T > B + G + 4P + 3D + 2E`, all three decide
by `B + G + E + 4P + 3D`. If the fourth proposer is silent for one
unused turn, the successor skew is at most `B + 2E + R`. These conditions
do not guarantee convergence from arbitrary starting rounds.

The [local exercise](../runtime/vertra-consensus/test_cluster.py)
stopped peer 0 in round 3 while peers 1 and 2 advanced to round 5.
The harness stopped both before any vote there. The three reopened
in order, still isolated. The harness delayed reports to peer 0 by
110 and 120 ms and enabled the second link only after the first report
was logged. Only the pair enabled a jump. The round-2 certificate for
slot 2 justified the switch from peer 0's older lock. Peer 3 came
back after the three vote decisions and accepted the relay.

| Loopback sample | Timeout | Upper bound on entry | Three decisions from first reopening | Computed deadline |
|---|---:|---:|---:|---:|
| Funded | 7 s | 1.175 s | 3.188–3.193 s | 4.556 s |
| Funded repeat with a new committee | 7 s | 1.231 s | 3.264–3.269 s | 4.482 s |
| Preapproved targets, current harness | 10 s | 1.177 s | 3.583–3.588 s | 4.801 s |

The [observer](../runtime/vertra-consensus/heal.py) reproduced these
reports from the saved events with 1 ms absolute clock error per event,
2 ms local duration and timer error, and a 2.5 s gather. Bounds are
rounded outward. The inputs are observed maxima from each execution.
They exclude the prior outage and the later receipt by peer 3. Clock
accuracy, log completeness and future service times are assumptions.

The [peer](../runtime/vertra-consensus/peer.py) now brackets a wall
reading with monotonic ticks and uses the same sample for the entry
record and its timer. A regression under load exposed a gap between
the two clock reads. A separate preapproved run decided by 3.908 s,
but its measured local work required more than 7.010 s of timeout.
The observer correctly returned `unassessed`. The current fixture gives
10 s for that check and retains the strict expiry test. Neither change
alters the protocol's voting rule or a deployed timeout.

The funded runs checked both owner proofs, the signed observation,
four journals and 14 distinct ballots. Both missing and substituted
switch evidence failed. All four stores committed Carol's output 2.
The [fresh reader](../runtime/vertra-consensus/funded_entry.py) verifies
the same checkpoint from genesis with Alice's output 0 spent.

### Interrupted downloads and publication

[Paper 2 §6.4](../papers/paper2/sections/replay.tex) separates publication
from acknowledgement. [Recovery](../lean/Protocol/Storage/PublicStack/Recovery.lean)
counts pointer changes for a fixed pair of independent pins. With
atomic replacement, intact evidence and no unrelated intervening
write, any number of retries yields at most one change. A successful
reply implies exactly one. [ValidatorChain](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
chooses the path under the writer lock and verifies its evidence before
returning. A failed check cannot select the other path.

Four local writers certified `0 → 2 → 3 → 6` in a separate fixed
committee. The reader verified height 1 and matched all three exports
to the writers' receipts. A primary probe preceded failover to the
second mirror over loopback mutual TLS. The two extensions contained
9,246 and 9,317 bytes respectively, counting the checkpoint, complete
index, new bucket and one detached pair each. The second download
stopped before the last pair. On retry the reader reused its checked
checkpoint after its mirror copy disappeared, replaced a damaged
cached index and fetched the missing pair. Both providers stopped
before the reader attempted publication.

Two independent processes issued the same request against a copy of
the first store. One published and the other confirmed the same height-2
checkpoint. The [process exits](../runtime/vertra-consensus/CrashSuffix.lean)
and [recovery checks](../runtime/vertra-consensus/recovery.py) used
the same certified extensions on the original reader.

| Interruption | Active height after exit | Result of a fresh checker |
|---|---:|---|
| Exit 81 after staging and just before publication | 1 | Rechecked the prefix and suffix, published height 2 and issued a new local anchor. |
| Exit 82 after publication and before a reply | 3 | With the download absent, replayed from genesis, confirmed the pinned predecessor and returned `already-active`. |

The old anchor failed both at the predecessor and at the target.
A delayed request for height 2 failed at height 3. Confirmation
preserved the active pointer and retained evidence. The final reader
matched all three certified checkpoints and certificate pairs.
Carol held seven units at output 6, with 0, 2 and 3 spent.

The local verification ran the funded writers, export checks and
recovery in stages. The two concurrent requests ran on a copy of the
same verified height 1. The `--recovery` command includes both checks.
The process exits bypass normal unwinding. They cannot simulate a
power failure or certify filesystem durability.

The full `Protocol`, `Protocol.Consensus`, `Protocol.Vertra` and
`Protocol.Storage.PublicStack.ValidatorChain` build passed. The 15
timing and eight recovery declarations checked with `#print axioms`
used only `propext`, `Classical.choice` and `Quot.sound` where required.
All 145 consensus tests and 20 network tests passed on loopback.

### Two missed turns and a restart

[Paper 2 §5.12](../papers/paper2/sections/validators.tex) and
[RoundCatchup](../lean/Protocol/Consensus/RoundCatchup.lean) allow
different starting rounds, numbers of timeouts and authenticated jumps
on the three paths. The second highest report from distinct senders
has an honest witness at that round or later when the report was sent.
A jump preserves the earlier journal. Legal operations in a failed
round can change which lock is active while its previous backing
remains available.

If all three paths reach a common turn, bounds on their timeouts,
report delivery and local work give an interval for entry. Its width
replaces the one-miss skew in the gathering and expiry tests below.
The result assumes a common clock, retained verification and one
checked trace in the same epoch. It does not imply that the peers
must converge or that service remains bounded during a restart.

In the [funded loopback exercise](../runtime/vertra-consensus/README.md#catching-up-after-two-missed-turns)
the four validators admitted Alice's two proposed spends under a
signed reading of 100. Peer 0, locked on slot 1, stopped in round 3.
Peers 1 and 2 timed out twice, with proposers 3 and 0 absent. On
reopening, peer 0 stayed in round 3 after hearing from peer 1 alone.
Peer 2's status enabled a jump to 5. Proposer 1 supplied the
round-2 prevote quorum for slot 2. That quorum justified the switch.

The harness dropped outbound traffic from peer 0 until the precommit,
stopped it, removed its replaceable certificate cache and restored
its links. The guard, lock and switch evidence stayed in place. The
[observer](../runtime/vertra-consensus/catchup.py) matched 17 frames
across six process starts and recorded seven final voting events.
The restarted signer released the identical precommit. All three
decided from votes. The harness closed through round 4 at signer 3
before bringing it back to verify both relayed certificates without
voting. The trace records no deadline.

[Journal replay](../runtime/vertra-consensus/Journal.lean) checked eight
preparatory shares and six distinct final ballots under the enrolled
keys. It rejected both an absent switch proof and substitution of the
later round-5 certificate. Four stores committed Carol's output 2.
A fresh reader restored the 8,879-byte export from genesis in 29.281 s,
with seven units at ID 2 and ID 0 spent. The committee and scope
agreed across the trace, journal and restored payment reports.

### Recovery from a checked first payment

The [comparison](../runtime/vertra-consensus/continuation.py) used
a separate committee and four shares per phase in round 0. The two
source-signed payments were `0 → 2 → 3`. One replica checked both
from genesis. A second restored height 1 and fully checked that local
history again with `anchor`. Its operator retained a 32-byte digest of
the committee, checkpoint and ordered detached certificate pairs
outside the replica. The digest is public and reproducible. Its value
for recovery comes from retaining the result of a trusted replay.

After a successful probe of the first mirror the harness stopped it.
The second served the [four files](../runtime/vertra-consensus/bundle.py)
over pinned mutual TLS on loopback into an empty cache. They matched
the sender's export byte for byte. Both mirrors were offline when
the reader checked the local archive, token and exact ordered prefix,
then verified the new observation, payment, parent and both quorums
before publication.

| Height-two recovery | Bucket | Index outside bucket | Checkpoint | Certificate pairs | Total bytes | Restore (s) |
|---|---:|---:|---:|---:|---:|---:|
| Full replay | 14,165 | 0 | 1,124 | 1,688 | 16,977 | 63.912 |
| From height 1 | 7,116 | 162 | 1,124 | 844 | 9,246 | 35.530 |

The second export saved 7,731 bytes of file contents. Transport
overhead is excluded. The initial height-one restore took 38.573 s
and the separate full check to obtain the token took 35.572 s.
The cold fetch took 20.665 ms. These steps are outside the two restore
intervals. Each restore includes verification and publication. These
are single samples under concurrent load. Adding the token check from
scratch can cost more than simply replaying both heights.

A fresh process ran ordinary `status` in 63.338 s after the sender store
and downloads were moved out of reach at their original paths. It
reproduced the exact history, checkpoint and state. Bob held seven
units at ID 3, with 0 and 2 spent. All ten refusals preserved the old
active pointer and detached evidence. They covered a different active
predecessor, wrong token, changed old certificate, damaged old archive,
wrong target pin, damaged index, equal history, reordered roots with
matching new digests, damaged suffix object and wrong-height votes.

The [checkpoint size regression](../runtime/vertra-consensus/CheckpointLimits.lean)
checked reader and writer agreement for canonical records of 8,182,
8,192 and 8,202 bytes. Both accepted the first two. The mirror export
limit accepted 1,048,575 bytes and refused one more. Admission checks
both candidates before signer advancement. Publication checks every
new checkpoint and export checks the bucket and separate index before
creating the destination. Local restores retain the original 1 MiB
bucket limit. No history was pruned.

The aggregate Lean build, 128 consensus tests, 20 network tests and the
separate signed-journal replay passed locally. The exercises use one
host, one epoch per committee and development credentials.

### From a missed turn to a checked decision

The [entry result](../lean/Protocol/Consensus/RoundEntry.lean) in
[Paper 2 §5.11](../papers/paper2/sections/validators.tex) begins with
three honest signers and one checked trace. Closing a fresh unused
slot changes no reservation. With initial skew S, a wait W and at
most R ticks of extra work before the next entry, successor skew is
at most J = S + R. Rotation gives the new turn to a responder. Each
nonempty local pool contributes one newest checked earlier certificate.
If summary work is at most A, delivery at most D and the proposer
gathers for G ≥ J + A + D, the received summaries cover every lock.
The proof allows early buffering and charges the wait once.

With retained verification, authentication, common admission and
local stages of at most P, a timeout T > J + G + 4P + 3D from each
successor entry gives both quorum checks and a decision by
W + J + G + 4P + 3D. This concerns one silent proposer with no local
votes or catch-up jumps during the missed turn. It assumes a common
tick rate. It provides no bound on reaching such a schedule.

In the [loopback run](../runtime/vertra-consensus/README.md#after-a-silent-proposer)
with preapproved targets, the three enter round 3 with different
locks. They time out of proposer 3's turn. Peer 0 enters round 4
preferring slot 1 with a round-0 lock. It applies peer 1's round-2
prevote certificate after 794.107 ms. Peer 2 is unlocked. The same
certificate backs peer 0's proposal and its saved switch to slot 2.
The [observer](../runtime/vertra-consensus/entry.py) matched 20 frames.
All three peers verified the two quorums from individual votes.

| Quantity in ms | Preapproved targets | Funded payment |
|---|---:|---:|
| Missed turn W and successor timeout T | 5,000 each | 5,000 each |
| Initial skew S, upper estimate | 530.491 | 213.882 |
| Greatest overrun R | 75.385 | 47.925 |
| Bound J on successor skew | 605.876 | 261.807 |
| Observed successor skew | 499.199–503.199 | 202.289–206.289 |
| Summary preparation and application A | 425.259 | 421.665 |
| Longest delivery D through authenticated receipt | 140.035 | 104.021 |
| Longest local stage P after readiness | 64.754 | 48.863 |
| Required gather interval and configured G | 1,171.170 and 1,500 | 787.493 and 1,500 |
| Conditional deadline from first failed entry | 7,784.997 | 7,269.322 |
| Observed last decision from first failed entry | 7,110.015–7,114.015 | 6,926.124–6,930.124 |

The comparison uses an assumed absolute clock error of 1 ms per peer.
The displayed values are rounded after computation in nanoseconds.
The logs are unsigned. A certificate can arrive before its separate
shares. One earlier run observed that case and correctly left the
deadline unset. A busy link now keeps only the latest pending update
and sends it when the current send finishes. A complete timing record
is still conditional on the delivered messages.

The [funded run](../runtime/vertra-consensus/funded_entry.py) used a
fresh committee, two owner proofs on Alice's input 0 and a source-signed
reading of 100. All four admitted both candidates. The observer matched
19 frames and recorded peer 1's certificate as usable 607.069 ms after
proposer 0 entered round 4. The measured interval excludes admission,
the fourth validator's return and local publication.

Two failure cases clarified the setup. Relocating both the signer
and guard after admission failed the guard's canonical path check.
The harness now provisions both in place. A signer that reopens its
missed turn can still propose before receiving the decision. After
the three peers decide, the harness explicitly closes round 3 at
signer 3 before reopening its peer in round 4. It then checks both
certificates without casting a new vote. This step is scheduled by
the harness. The three responders advance on their own timers.

The [funded journal reader](../runtime/vertra-consensus/Journal.lean)
checked four journals and all 14 observed ballots against the pinned
registry. Eight preparatory signatures came from the guarded signers
and six from the final decision. The reader checked the lock readings,
the intervening round-2 certificate and both final quorums. Removing
the switch certificate or replacing it with the real round-4 prevote
quorum caused replay to fail. The audit cannot rule out unreported
signatures or coordinated rollback.

All four stores committed the same round-4 decision. After the writers
exited, a new process restored Carol's seven units at ID 2 with ID 0
spent. That export used three votes per phase. It carried 649 bytes
of detached evidence, a 1,118-byte checkpoint and a 7,112-byte bucket.
The 8,879-byte total differs from the four-share first prefix below.
The fresh restore command took 31.343 seconds under local load.

### Full replay from funded genesis

The [scheduled history run](../runtime/vertra-consensus/history.py)
uses one pinned committee, one signed reading of 100 and two fresh
owner proofs per height. Each decision uses all four shares in both
phases of round 0. The signers retain distinct guards on one machine.
Each export matched the four committed summaries.

The four live IDs were 2, 3, 6 and 7, carrying seven units in turn
for Carol, Bob, Carol and Bob. The last spent set was 0, 2, 3 and 6.
The increase of 7,903 bytes per step comprised 7,053 in the bucket,
6 in the checkpoint and 844 for the new detached certificate pair.
Sizes count file contents and depend on this particular encoding
and choice of signing set.

| Height | Live ID | Bucket bytes | Checkpoint bytes | Certificate bytes | Total bytes | Full restore (s) |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 7,112 | 1,118 | 844 | 9,074 | 35.562 |
| 2 | 3 | 14,165 | 1,124 | 1,688 | 16,977 | 59.357 |
| 3 | 6 | 21,218 | 1,130 | 2,532 | 24,880 | 90.566 |
| 4 | 7 | 28,271 | 1,136 | 3,376 | 32,783 | 129.904 |

After the four writers exited, a single warm Lean reader restored
each prefix into a separate genesis store. Each published history
pointer and the full summary matched the originals. The measured
command includes verification and publication. It excludes setup,
proving, exporting, network transfer, launching the reader and
initializing the receiving store. These are individual elapsed times
under concurrent local load. They give no throughput or worst-case
guarantee. The signed peer run and this fixed schedule used separate
committees in the same development profile.

The four-prefix measurement preceded a refactor that put each signer
and guard in its final peer home before admission. Afterward the
one-height `--history` command reproduced the first 9,074-byte export
size with a new committee and restored it in 33.021 seconds. The funded
peer run above used that same directory layout. The local verification
also passed 115 consensus tests, 20 transport tests and the aggregate
Lean build. The measurements use development keys and one epoch.

### Signed readings, changing locks and two submission paths

The [routed profile](../runtime/vertra-consensus/HOSTS.md) uses one
committee for Alice's payment to Carol and Carol's payment to Bob.
The source and issuer have different keys. The committee description
includes the observation key before the four proofs of possession.
Changing that key changed the pin. The [source record](../lean/Protocol/Consensus/Observation.lean)
names the calibration, epoch, height, committee, prior checkpoint,
encrypted cell, both ordered candidate proofs and exact reading.
The issuer screens the reading before queueing. A station passes the
intact record to Lean. Replay checks it against the winning slot and
the verified prefix without fetching the losing proof.

With the same owner proofs, direct admission held at 99 and rejected
at 98. Both left the genesis history, signer and guard unchanged.
The publication test also checked the upper hold at 401. At 100 the
issuer could queue the submissions. Once queued, references are fixed.
Unsigned or altered readings, a substituted source key, a wrong next
height and an expired window all failed before signing. These checks
establish who supplied a reading. Calibration and physical accuracy
remain the operator's responsibility.

The [compact signer model](../lean/Protocol/Consensus/RoundJournal.lean)
separates staged files, reservations and releases. Reachability gives
the checked journal, the active lock, retained precommit and switch
evidence, and the reservation for each authentic release. A trace
requires the fault bound and one such execution per honest key.
The [captured journal test](../runtime/vertra-consensus/test_journal.py)
used four signers and 14 Ed25519 ballots on preapproved targets. Lean
accepted the journals after interrupted operations and rejected a
missing or replaced switch justification. This exercises the interface.
Correct decoding, the signature backend, exclusive key custody and
durable recovery of the signer and guard remain assumptions.

In the [four-peer socket test](../runtime/vertra-consensus/test_cluster.py),
two retransmissions of validator 0's earlier slot-1 precommit left
validator 1's newer slot-2 lock intact. Validator 0 caught up, checked
the round-1 prevotes from 1, 2 and 3, and precommitted slot 2 without
its own prevote that round. All four checked the decision backed by
precommitters 0, 1 and 3. This test isolates consensus from admission.

[Paper 2 §5.10](../papers/paper2/sections/validators.tex) separates
two results. In the actual fresh round, [the current proposer](../lean/Protocol/Consensus/RoundProposal.lean)
can use its newest checked earlier quorum when its inbox covers each
current lock. Sending only each peer's newest qualifying certificate
preserves coverage if those summaries arrive before the choice.
Independently, [the prefix result](../lean/Protocol/Consensus/RoundChange.lean)
allows at most B distinct responder precommit rounds in the next
3B + 3 rounds. There is a compatible extension of a checked prefix
by that offset, subject to the wire bound. Neither proof gives a time
to reach a fresh round or permits rolling back a signer.

### Dual-relay observations on one machine

Each station received a single issuer-signed envelope per height.
Both relay queues and the station inbox matched the issuer byte for
byte for all eight envelopes. The backup delivered with the primary
offline. A repeated delivery to validator 1 reused the same inbox file.
The operator reports check the recorded scope, count and envelope
digest for every attempted forward against the actual queued bytes.
Separate transport tests covered a lost acknowledgment, failed
connections, concurrent attempts, unauthorized senders and renewal
without restoring the four-attempt allowance.

In the [submission model](../lean/Protocol/Routing/Submission.lean), fix
the authenticated scope and one recipient. The two intact logs have at
most eight reservations between them. The station compares a new record
only to the latest one. By induction, every accepted record retains the
original four references. A different validity window must follow all
earlier windows. Delivery can be delayed, repeated or absent. The bound
counts relay reservations, independently of how many frames arrive.

| Height | Live and spent IDs | Primary attempts by destination 0–3 | Backup attempts by destination 0–3 | Matched peer frames |
|---|---|---|---|---:|
| 1 | Live 2, spent 0 | 1, 1, 0, 0 | 1, 2, 1, 1 | 30 |
| 2 | Live 3, spent 0 and 2 | 0, 1, 0, 0 | 1, 2, 1, 1 | 26 |

The first station waited for a verified cell. The 2–2 partition
prevented a decision. The observer saw all decisions 573 ms after
starting to heal the split. At the second height, validators 1–3
decided before delivery to proposer 0. Their 78.302 s interval includes
payment admission. After its own admission, proposer 0 checked a
relayed decision 47 ms after starting its peer. The four receipts
agreed on history, state, checkpoint and spent set at each height.
The second parent matched the first checkpoint.

Restarting station 0 recovered its missing receipt without changing the
published history, signer or guard. With the source, issuer, both relays,
validators and one mirror offline, a fresh reader recovered the bundle
from the remaining mirror. After disconnecting that mirror too, it
checked both signed readings, both winning owner proofs and both quorum
pairs from genesis. The four bundle files totaled 16,587 bytes. The
restored cell matched Bob's original cell byte for byte and the wallet
opened it to bit 1.

The [observer](../runtime/vertra-consensus/measure.py) reproduced both
summaries and rejected a wrong checkpoint and a requirement for
independent machines at both heights. The test used 10–40 ms of
asymmetric link delay and declared 1 ms of clock error per endpoint.
Every accepted frame had a matching send. The first height lacks two
individual arrivals and two steps preceded some direct arrivals. At
the second height only validator 3 assembled its decision from votes.
Both round budgets therefore remain unset. These are local observations
with colocated guards and intact counters. They cannot establish a
production delivery bound, route privacy or independent failure domains.

The separate weighted example collected weight 5 of 6 at 99, 98 and
100. Only the last judgment spent the input. Both the fixture history
and the weighted certified history passed the two-route delivery tests.
Each recipient kept one publication after rerouting and retry. The
weighted replica recovered the wallet bit and rejected a substituted
certificate and a damaged stored object.

The full `Protocol` build, the two-height test, direct signed boundary checks, captured journal
replay, 92 consensus tests, 20 network tests and 17 signer and wallet
tests passed locally. The new journal, rotation, proposal and submission
results checked by `#print axioms` depend only on subsets of `propext`,
`Classical.choice` and `Quot.sound`. See the [Lean guide](../lean/Protocol/README.md)
for the entry points. The [operator guide](../runtime/vertra-consensus/README.md#operator-reports)
describes the per-height reports and their limits.

### Rotating proposers and retained evidence

[Proposition 10](../papers/paper2/sections/validators.tex) and
[`RoundOpportunity.Window.progress`](../lean/Protocol/Consensus/RoundOpportunity.lean)
connect the deadline below to a particular proposer. In a four-key unit
committee, consider three honest validators under a common checked trace.
Starting at round `b`, a holder of a highest saved lock has a turn by
`b+3`, provided the four round numbers fit. With no intervening
precommit from the three, fresh slots and retained signature evidence,
that validator's own reservation justifies a proposal compatible with
all three locks. Tied locks agree by checked quorum intersection. With
no locks, the proposer can use a jointly accepted fallback.
`Window.newer_compatible` also permits another target backed by a
verified prevote quorum later than every saved lock and earlier than
the selected turn. The clock bound starts with entry to that turn.
The rotation, compatibility and progress declarations depend only on
`propext`, `Classical.choice` and `Quot.sound`.

The [peer](../runtime/vertra-consensus/peer.py) retains the checked
prevote certificate before requesting a precommit. The signer selects
the active height, round and slot. Seeing a newer certificate leaves
the earlier file in place. The [signed tests](../runtime/vertra-consensus/test_peer.py)
cover a stop before reservation, rejection of damaged retained bytes,
a later justified switch and recovery of the highest lock holder for
the fourth turn. A separate [socket test](../runtime/vertra-consensus/test_cluster.py)
interrupts a precommit after reservation, restarts that peer and checks
its decision after replies arrive in reverse order. These examples use
synthetic admitted targets. The signer result above explains how a
history of modeled reservations supplies the Lean replay premises.

### Reading the operator reports

The [local check](../runtime/vertra-consensus/preflight.py) checks the
approved registry through Lean, verifies local signing and TLS identities
and checks the stopped signer against its guard. The [observer](../runtime/vertra-consensus/measure.py)
checks four compatible preflight files before delivery. After voting,
it also compares the receipt and event scope derived from the committee,
roster, height and both targets. Matching requires the same sender,
recipient and digest of the signed frame. A frame repeated across process
restarts cannot support a unique transmission interval.

Absolute clock errors add across a link. The observer rejects a reversed
interval outside that uncertainty or a wall-clock shift inconsistent
with the local monotonic elapsed time. It records the first attempt to
verified acceptance separately from phase emission to acceptance.
Only a complete set of individual arrivals that precede the corresponding
actions yields a round budget. A peer that advances on a certificate
can decide without supplying this particular timing evidence. The
reports are operator observations. Independent checkpoint pins and
replay remain the basis for accepting a payment.

### Earlier single-relay measurements

The [routed exercise](../runtime/vertra-consensus/README.md#routed-run)
completed two payments on one loopback host. The four signers and their
guards shared a device. We added 10–40 ms per directed peer link and
assumed 1 ms of clock error per endpoint. The observer rejected a wrong
checkpoint and rejected this placement under the separate-host policy
at both heights. The second parent matched the first checkpoint.

| Height | Observation | Matched frames | Round 1 entry skew |
|---|---|---:|---:|
| 1 | No vote with the cell missing. The 2–2 split prevented a decision. The observer recorded 631 ms from starting to heal the split to seeing all four decisions. | 32 | 640.622–644.622 ms across IDs 0–3 |
| 2 | IDs 1–3 decided before the initial proposer received the submission. ID 0 checked a relayed decision 196 ms after its peer started. | 28 | 858.560–862.560 ms across IDs 1–3 |

The second observer interval was 69.579 s from the first three completed
deliveries to their decisions, including payment admission. The 196 ms
catch-up interval starts after ID 0's own admission. A heartbeat took
about 46 s from its first attempt to acceptance while ID 0 was absent.
This includes retries. All accepted frames had matching sends. Twelve
first attempts at height one and twenty at height two had no matched
acceptance.

Neither trace establishes the full round budget. At height one, two
required individual arrivals were missing and two transitions preceded
some direct arrivals. At height two, only ID 3 assembled the decision
from votes. The other peers checked relayed certificates. A separate
[scheduled test](../runtime/vertra-consensus/test_peer.py) with real
signatures and synthetic targets exercises a complete timing trace.

All four validators agreed on live ID 3 and spent IDs 0 and 2. Restart
restored a missing receipt without a new vote. A fresh reader fetched
the bundle from the surviving mirror, then verified both payments and
both quorum pairs offline. The wallet recovered bit 1. The targeted Lean
build and all 64 consensus and 17 network tests passed.

### Progress in one round

[RoundProgress](../lean/Protocol/Consensus/RoundProgress.lean) proves
that a responsive quorum including the proposer can decide the same
original target by `S + 4P + 3D`. All enter by `S` with fresh journal
slots. Each validates the same offer and accepts its justification
under the saved lock. The model buffers early arrivals, allows up to
`P` per local stage and `D` per directed delivery, verifies emitted
signatures and requires every expiry to be strictly later than the
bound. It derives both ballot checks at each receiver. The proof
does not assume that either certificate already exists.

The targeted Lean build passed. The kernel dependencies of
`Run.Favorable.progress` and `three_of_four` are `propext`,
`Classical.choice` and `Quot.sound`. A synthetic example with validators
1–3 consumes 29 ticks. Expiry at 30 permits a decision, while expiry
at 29 can block it. The [peer loop](../runtime/vertra-consensus/peer.py)
retains verified records one round ahead, at most one per sender and
record type. It applies them on entry and drops them if it skips that
round. Larger gaps and restarts still depend on retransmission.
Establishing delivery within the model's bounds and showing that peers
reach such a round remain open.

### Original single-relay path and shared recovery checks

| Stage | Implemented check | Boundary |
|---|---|---|
| [Provisioning](../runtime/vertra-consensus/provision.py) | Each role creates its TLS identity locally. The issuer and validators also generate local signing keys. Installation checks role-specific public files, endpoint assignments and matching local identities. A second installation can add the four possession proofs without replacing existing files. | The operator authenticates the public exchange. Lean enrollment, possession verification and comparison with an independent committee pin are separate duties. |
| [Submission](../runtime/vertra-consensus/dispatch.py) | The issuer signs the operation, committee, epoch, next height, parent checkpoint, destination, ordered TLS path fingerprint, issue and expiry times and four digests for the cell, ticks and two candidate proofs. Each [mutual TLS hop](../runtime/vertra-network/submission.py) acknowledges its own accepted frame. | A queue receipt establishes neither an owner authorization nor a quorum. The relay sees the references. The issuer may disconnect after queuing the four submissions. |
| Retry and renewal | The queue separates issuer key, path, recipient and ledger context. An identical in-window retry keeps the record. A replacement needs a fresh signature, unchanged references and a new interval beginning at or after the previous expiry. | Wall-clock accuracy is assumed. A new payment cannot replace a pending one by changing its object addresses. |
| [Station admission](../runtime/vertra-consensus/station.py) | The station verifies the envelope and fetches each object by digest. Missing evidence holds admission. In [ValidatorChain](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean), `admit-at` checks the expected next height and tests `issued ≤ now < expires` after checking both proposals and acquiring the writer lock, before initializing or advancing the signer. | Ingress supplies the signed window. Expiry at this check requires a signed renewal. It does not revoke an earlier decision. The direct local `admit` path does not implement routed ingress. |
| Crash after publication | With a local decision present, `resume` checks the active history. If the successor is already published, it replays from genesis, reconstructs the pinned parent, compares the slot and exact local vote pair and verifies the computed checkpoint. The station can recover its receipt and relay the decision without committing again. | If only the previous height is active, `pending` sends the station through normal admission and pin checks. An inconsistent published successor fails. This path gives no protection against coordinated rollback of the signer and guard. |
| [Reader recovery](../runtime/vertra-consensus/bundle.py) | An inventory locates the checkpoint, history bucket and one detached certificate pair per height. The reader checks the expected digest of each object, then replays the certified history independently. | Storage cannot supply trust in its own committee or checkpoint. The operator provides those pins independently. |

### Earlier December 20 baseline

Before the delay and evidence-retention extensions, the routed command
passed the original 52 component tests and the two-payment exercise.
The [routed test](../runtime/vertra-consensus/routed.py) uses
separate role directories and processes on one loopback host. At
height one the station held on a missing cell, then a 2–2 split
prevented a decision until reconnection. At height two validators
1–3 decided before the initial proposer received its submission.
All four stores agreed. With the validators and one mirror offline,
the reader fetched the complete bundle from the surviving mirror.
After disconnection, Lean replayed both payments and both certificate
pairs from genesis. The wallet recovered bit 1. The separate
`sh scripts/check_vertra_network.sh` regression also passed. Switching
between two approved history paths preserved one spend and allowed
offline recovery.

Separate wrong-height and expired admission tests left the history,
signer and guard unchanged. Removing a receipt after publication and
restarting the station recovered the same decision with unchanged
history pointer, signer journal and guard. Recovery rejected both an
unrelated parent pin and a changed slot.

The following are individual loopback observations from December 20.
The [isolated peer test](../runtime/vertra-consensus/test_cluster.py)
uses synthetic admitted targets with real keys. The routed test includes
the owner proofs and the ledger. Other checks were running concurrently.

| Exercise | Interval on the observer's clock | Elapsed |
|---|---|---|
| Isolated peers | Start healing the split to observing decisions by peers 0–2 | 283.7 ms |
| Isolated peers | Start peer 3 again to observing its relayed decision | 301.8 ms |
| Routed first payment | Start healing the split to observing all four decisions | 564 ms |
| Routed second payment | Initial deliveries acknowledged to observing decisions by peers 1–3 | 67,209 ms |

In validator ID order, the first payment's local round durations were
1,050, 551, 1,202 and 1,084 ms. Each starts at that peer's own round
entry, which can precede reconnection. The observer polls decision events
before ledger publication. The routed second payment starts its observer
interval when the three initial deliveries are acknowledged, so that
interval also includes outstanding proof and admission work. Peers 1–3
spent 616, 1,007 and 574 ms respectively in the deciding round. Peer 0
later learned the decision 121 ms after peer startup and never entered
that round. This last interval excludes its station's input checks.
These observations supply no separate-host latency bound. The run does
not establish independent failure domains, general liveness, anonymous
routing or a verified relation between the I/O and the Lean schedule.

## Follow-up on December 19, 2026

The findings below describe the December 10 baseline. The
[implementation plan](VERTRA_IMPLEMENTATION_PLAN.md) tracks subsequent
work. Three changes affect the first milestones.

- The [registry and validator](../lean/Protocol/Consensus/LocalValidator.lean)
  use Ed25519 possession checks and whole-target signatures. The
  [journal model](../lean/Protocol/Consensus/VoteJournal.lean) derives
  agreement within a single slot given honest signature provenance,
  intact journals and the strict fault bound. The [two-phase test](../runtime/vertra-consensus/README.md) now
  exercises competing spends, interrupted publication and restart with a
  live lock. [Checked replay](../lean/Protocol/Consensus/RoundReplay.lean)
  derives conditional agreement across rounds. The [checkpoint reader](../lean/Protocol/Storage/PublicStack/RoundChain.lean)
  recomputes one committed successor and checks both quorums.
  [CertifiedPrefix](../lean/Protocol/Consensus/CertifiedPrefix.lean) extends
  agreement to shared heights given a common checked trace at each one.
  The live run uses independent clocks and a fixed committee. General
  progress and membership changes remain open.
- The [certified reader](../lean/Protocol/Storage/PublicStack/CertifiedChain.lean)
  verifies the bounded wallet spend and rechecks archived evidence under
  independent committee and history pins. The [multi-height
  checker](../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
  follows a second owner from a certified parent and replays both heights
  before releasing a cell. The signer detects rollback of one of its two
  stores provided the other remains intact. The general local V1/V2 runner
  retains the fixture authorization described in finding 1.
- The [loopback transport](../runtime/vertra-network/README.md) bounds
  incoming frames and binds adjacent TLS credentials to signed capabilities.
  Delivery via a second approved relay triggers verification again. The peer still knows
  the route and full bucket. The [object service](../runtime/vertra-network/objects.py)
  supports direct fetch and repair from pinned mirrors. [Consensus
  updates](../runtime/vertra-consensus/peer.py) are signed public messages.
  A private multi-hop construction remains open.

The [reproduction guide](../runtime/vertra-validator/README.md) distinguishes
operator-supplied pins, public development witnesses, and runtime checks.

### December 19 verification

In the [two-height experiment](../runtime/vertra-consensus/README.md#live-run),
both halves of a 2–2 partition stalled. After a restart and reconnection
the validators committed Alice's payment to Carol. At height two, the
remaining three validators decided without the initial proposer. All four
stores reached the same checkpoint with Bob's ID 3 live and IDs 0 and 2
spent. A replacement reader recovered the wallet bit from the surviving
mirror's bundle and refused a read after damage to the first certificate.

Separate checks covered an old owner's proof, a delayed timeout after
height advancement, interruption during signer persistence and resuming
retrieval after a mirror went offline. Two valid quorum pairs for the same target in
rounds 25 and 26 gave the same checkpoint. On retry the existing replica
reported its retained round. A fresh replica reported the supplied round.
The [prefix theorems](../lean/Protocol/Consensus/CertifiedPrefix.lean)
depend only on `propext`, `Classical.choice` and `Quot.sound`. The tested
processes and filesystem operations remain outside that proof.

## December 10 capabilities and missing connections

| Area | Existing result or implementation | Next required connection |
|---|---|---|
| ZK | The [V2 native relation](../lean/Protocol/Transfer/PathSignature/NativeCommitted.lean) checks canonical bounded witnesses and private operator openings. [CRS](../lean/Protocol/Transfer/PathSignature/CRS.lean) supplies algorithm-indexed completeness and conditional adaptive security reductions. [NativeCircuit](../lean/Protocol/Transfer/PathSignature/NativeCircuit.lean) and [NativeCircuitRanges](../lean/Protocol/Transfer/PathSignature/NativeCircuitRanges.lean) connect bounded field equations to integer ciphertext arithmetic. | The [bounded runtime profile](../runtime/vertra-zk/README.md) now proves the 1×1 owner relation on the complete signing input. General private payload proofs, approved setup, backend security bounds and release simulation remain open. |
| Network | [LocalRelay](../lean/Protocol/Routing/LocalRelay.lean) checks Ed25519 advertisements and signs the route digest, edge index, and full bucket digest. [LocalChain](../lean/Protocol/Storage/PublicStack/LocalChain.lean) checks history against an independently supplied pin. | Replace pipe delivery with bounded remote messages, authenticated peer/address binding, restart and retry state, and explicit replay handling while retaining the same checked bytes. |
| Sheaf onion | [Handoff](../lean/Protocol/Routing/Handoff.lean) proves adjacent signed advertisements agree on peer identities, session, epoch, and capability along a supplied path. The [archived Python construction](../archive/runtime/src/geometry/fiber_bundle.py) supplies geometric wrapping experiments. | Construct per-hop confidential, authenticated envelopes and key establishment; specify each observer's view and prove the selected route-privacy property. Connect local compatibility to the actual packet transformation. |
| Consensus | [Committee](../lean/Protocol/Consensus/Committee.lean) uses positive integral weights and strict weighted quorums. [Quorum](../lean/Protocol/Consensus/Quorum.lean) proves honest intersection and target equality under a no-double-vote premise. [Certified](../lean/Protocol/Ledger/Certified.lean) binds a quorum to the same candidate transition. | Implement vote collection and durable voting rules, then rounds, locks, phase changes, and finality. Derive the relevant no-conflict premise from the state machine. |
| Proof of Value | [ProofOfValue](../lean/Consensus/ProofOfValue.lean) proves the gated product of harmonic contribution, proximity quality, and reliability is in `[0,1]` and each multiplier only discounts. [Reliability](../lean/Consensus/Reliability.lean) proves a smoothed score is bounded. | Authenticate score inputs and duty records; construct a deterministic executable score and specify how it affects rewards, proposer selection, and/or voting weights. |
| Validators | The Lean committee and [profile authentication](../lean/Protocol/Transfer/Certificates/ProfileAuthentication.lean) consume registered weights and a supplied validator-to-key function. The [relay key helper](../runtime/hcp-relay-keys/src/main.rs) provides actual Ed25519 file operations. | Construct an epoch-bound registry with key possession, admission, evidence-backed eligibility, exits, revocation, and canonical committee snapshots. Relay identity and validator authority need explicit separate registrations. |

## Findings that determine implementation order

The following findings, proposed sequence and original validation
record describe the December 10 baseline. See the December 19 and
20 updates above for the subsequent validator, network and replay work.

### 1. Local ledger acceptance still uses fixture authorization and proof bytes

[LocalFixture](../lean/Protocol/Storage/PublicStack/LocalFixture.lean) constructs
packets with `Demo.signature` and `Demo.proofBytes`.
[LocalChain](../lean/Protocol/Storage/PublicStack/LocalChain.lean) imports that
configuration. Real Ed25519 relay handoffs authenticate delivery of those
packets; they do not instantiate the owner proof backend or a validator quorum.
The local history runner is a single-writer execution reference.
Outer archive addresses use SHA-256, while its inherited
[`Demo.hashes`](../lean/Protocol/Transfer/Owned/DemoFixture.lean) still use
fixture functions for inner state, intent, and evidence names, including a
byte-sum `fixtureDigest`.

The first integration milestone should replace the relevant supplied
verifiers and inner hash suite through explicit configuration and preserve
the original packet, intent, ciphertext, and successor-state checks.

### 2. Arithmetic constraints do not yet implement the complete ZK relation

The arithmetic core enforces the coupled ciphertext equations; range gates
provide bounded integer lifts under the stated prime/modulus hypotheses.
The [bounded circuit](../runtime/vertra-zk/src/circuit.rs) implements the
1×1, magnitude-one profile with canonical credential and operator preimages,
an exhaustive bounded ciphertext table and a witness-dependent tag for the
complete signing input. Its [owned-transfer runner](../lean/Protocol/Transfer/Owned/BoundedProof.lean)
uses a local development setup and checks a public zero opening independently.
The general circuit and private payload backend remain open.

The [honest evidence producer](../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/HonestEvidence.lean)
invokes supplied owner and payload provers. The
[release recovery theorem](../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean)
also needs simulation of the joint prefix, including the live oracle cache.
Backend completeness alone does not discharge that privacy premise. The
[CRS contract](../lean/Protocol/Transfer/PathSignature/CRS.lean) requires the
complete key/message input to participate in its tagged extraction property;
the geometry relation alone is message-independent.

### 3. Current relay authentication does not hide the route or stop packet replay

`LocalRelay.hop` reads its complete input with `readBinToEnd`, verifies the
predecessor signature, and forwards the payload under a fresh signature.
Every process receives the approved route file. Its signature input has no
packet sequence number or replay record. The same signed packet remains
valid on the same route and edge. Add byte/allocation limits before accepting
untrusted remote streams, and define whether retry means idempotent delivery
or rejection of a previously consumed message.

Whole-history download permits local cell selection, as exercised by the
current runner. The route, session, payload digest, size, and timing remain
separate observable data. A cell-selector property does not establish
sender/recipient association privacy.

The [archived libp2p transport](../archive/runtime/rust/node/src/network/transport.rs)
already contains peer/gossip machinery that can be evaluated for reuse.
`P2PTransport.new` generates a fresh peer key, `build_swarm` ignores its port
argument, and the background task listens on `/ip4/0.0.0.0/tcp/0`. It has no
active adapter to the new route, relay identity, or pinned-history interfaces.
Reusing it requires an explicit peer-key/address binding and conformance to
the selected wire and resource limits.

### 4. The archived onion implementation needs a new packet/security specification

[Python routing](../archive/runtime/src/network/routing.py),
`_derive_relay_key`, converts public fingerprint bytes to floating-point
values. This is not a constructed secret-key establishment protocol. In
`create_onion_route`, each content layer is an orthogonal floating-point
transform; the packet stores all layers and encrypted hints, and peeling
indexes the next stored layer. There is no authenticated nested byte-envelope
refinement of the active packet interface.

The [Rust bridge](../archive/runtime/rust/node/src/network/onion.rs) instead
serializes plain `path_hints`, calls a Python service, and exposes a
`passthrough` constructor that puts the original bytes in base64. Its packet
schema differs from Python's `encrypted_hints` schema. These paths cannot
serve as evidence that the new relay profile provides onion privacy.

`adjacent_handoff` is a useful local compatibility theorem on a supplied
linear path. A sheaf construction over a discovered network, its restriction
maps, and a privacy result for equivalent executions remain to be defined.
Paper 1's one-use ciphertext theorem does not supply that network result.

### 5. Quorum intersection still needs operational consensus rules

The active quorum kernel assumes registered faulty weight below one third
and support strictly above two thirds. `target_eq_of_nonfaulty_noDoubleVote`
takes the no-double-vote condition as a premise. A complete target includes
round and phase, so equality of entire targets is not the correct finality
statement for certificates from different rounds. Define finality as
agreement on the committed block/transition at a height, and derive it from
the locking and phase rules. State the timing and delivery assumptions for
liveness separately.

The [archived worker verifier](../archive/runtime/rust/node/src/consensus/pov.rs),
`verify_worker_consensus`, counts signature entries and derives its threshold
from the submitted list length. It does not deduplicate worker IDs or use
the registered committee weight. Three copies of one valid trusted worker
signature therefore satisfy that function's count. With four entries its
floored threshold is two. Neither behavior implements the current Lean quorum.
The same file's optional ZK call path skips proof parsing errors through
`if let Ok(zkp)` and can return success without checking the malformed proof.

### 6. PoV scores, validator admission, and committee weights are disconnected

`ProofOfValueInput` receives bounded real inputs and proposition-shaped gates;
its score is noncomputable. `ReliabilityScore.SupportedByEvidence` is an
unindexed proposition field, not a checked relationship between an evidence
record and the score. `Protocol.Consensus.Committee.votingWeight` is supplied
independently. There is no current evidence-to-score-to-committee constructor.
The score bounds establish neither economic value nor Sybil resistance.

In the [archived validator set](../archive/runtime/rust/node/src/consensus/validator_set.rs),
`compute_weights` includes all active entries without calling `is_eligible`,
and `select_producer` uses those weights. The update checks `x < 0 || x > 1`
also permit `NaN`; an explicit finite-number check is missing. The
[archived slot verifier](../archive/runtime/rust/node/src/consensus/vrf.rs)
checks identity, epoch, registration, and nonzero output/proof bytes, but
does not cryptographically verify the VRF proof or eligibility threshold.
`from_fingerprint` derives its key from public fingerprint bytes and is used
in the archived node. These are migration blockers for authenticated selection.

## Implementation sequence and completion criteria

| Step | Concrete deliverable | Evidence required to complete it |
|---|---|---|
| 1. Validator authority and votes | Add `Protocol.Consensus.ValidatorRegistry` and a runtime adapter for canonical epoch snapshots, possession-checked signing keys, eligible positive integer weights, complete vote bytes, and duplicate-free quorum collection. Reuse the existing target codec and signature-verifier interface; configure a domain-separated cryptographic hash suite for the canonical semantic names. Initially configure weights explicitly. | Reject unknown/revoked keys, wrong committee/epoch, altered target fields, duplicate signers, and support at exactly two thirds. Produce a real signed certificate bound to one checked transition. Registry digest must commit the exact canonical snapshot used for checking. |
| 2. Durable consensus state | Add a validator vote journal and a Lean phase/round/lock transition model. Persist safety state before signing; bind restarts to the committee and epoch. Specify committee-change rules before enabling changes. | Repeated requests are idempotent or rejected; conflicting votes in a slot are rejected after restart. Prove finality agreement across rounds for the chosen rules and fault model. Exercise competing proposals, delayed votes, equivocation, and crash recovery. |
| 3. Remote authenticated delivery | Add a bounded remote transport adapter for the existing route and bucket bytes. Bind advertised addresses to registered relay keys; include protocol version, session, epoch, message ID, edge, expiration, and payload digest in the selected wire profile. | Three independent remote processes deliver bytes that pass the same pinned-history checker. Reject substituted routes/peers, oversized/truncated frames, expired sessions, and altered payloads. Demonstrate the specified retry/replay behavior and bounded buffering. |
| 4. Complete ZK backend | Freeze a small V2 profile, specify public/private fields and resource budgets, then compile the canonical relation and instantiate owner and payload proof paths with approved program/key/CRS bytes. Measure candidate backends against that profile before selecting one. | Match the Lean relation on valid and adversarial byte inputs, including range boundaries, wrong domains, trailing bytes, changed intent/message, operator opening, and ciphertext hashes. Supply the backend correctness/security premises and quantitative release-simulation estimate. Record proof size, verification time, prover memory, and setup requirements. |
| 5. Sheaf onion packets | Specify a single versioned per-hop envelope and key-establishment protocol. Connect signed handoff capabilities to authenticated peel/forward operations, with explicit packet padding and lifecycle rules. Define the observer, corruption model, and permitted leakage. | Exact-byte wrap/peel/forward refinement, tamper and wrong-hop rejection, lifecycle/replay tests, and a privacy argument for the declared view. A privacy-required operation must fail if its selected privacy mechanism is unavailable. |
| 6. Evidence-backed PoV | Add authenticated duty/evidence records and executable rational or integer score arithmetic with fixed rounding. Prove refinement to the existing bounds. Specify separately how scores govern rewards, proposer selection, and voting weight. Freeze each epoch's committee before it votes. | Missing/invalid eligibility evidence yields zero eligibility; discounts cannot increase value; all runtimes produce identical scores and committee bytes. Define zero-score behavior, admission cost/identity policy, evidence disputes, slashing/exit timing, and the source of proposer randomness before claiming secure selection. |

The first implementation slice is step 1: real validator authority and a
signed acceptance certificate for the existing checked transition. It gives
the consensus, ZK-profile approval, and network layers one concrete authority
boundary to consume. ZK circuit work and the remote transport adapter can be
developed independently once their canonical inputs are fixed; PoV-derived
weights should follow the authenticated evidence and registry construction.

## Monero, Cardano, and the original net references

The [source ledger](SOURCE_LEDGER.md#protocol-comparisons-and-recovered-net-references)
records primary links, review depth and stable BibTeX keys. The net/workflow
references already appear in [Paper 2's bibliography](../papers/paper2/references.bib)
and its [archived review](../archive/documentation/paper2/README.md).

| Reference | Role in the next implementation work |
|---|---|
| Monero: [RingCT](https://www.getmonero.org/resources/research-lab/pubs/MRL-0005.pdf) and [CLSAG](https://eprint.iacr.org/2019/654) | Specify public verification, confidential value/ranges, spend authorization, signer ambiguity and repeat-spend linking as separate obligations. The present transfer release exposes signer/resource IDs and catalogue values. Keep message privacy and transaction privacy separately defined. |
| Network privacy: [Dandelion++](https://arxiv.org/html/1805.11060v1) | Use its transaction-origin observer and propagation questions when specifying relay privacy and retry/embargo behavior. Monero's [2020 integration announcement](https://www.getmonero.org/2020/04/18/dandelion-implemented.html) supplies the deployment connection. This is a dissemination comparison, separate from our per-hop onion envelope. |
| Cardano ledger semantics: [The Extended UTXO Model](https://jmchapman.io/papers/eutxo.pdf) | Map resources and predecessor state to consumed/created outputs, and map intent/evidence to datum, redeemer and transaction context where appropriate. Document that an EUTXO spending “validator” is a script; the validator registry in step 1 concerns consensus voters. |
| Cardano consensus: [Ouroboros Praos](https://www.iog.io/papers/ouroboros-praos-an-adaptively-secure-semi-synchronous-proof-of-stake-protocol) | Compare private leader selection, verifiable randomness, adaptive corruption and delivery assumptions before selecting a consensus design. Its stake/chain assumptions differ from the current quorum kernel. Importing its vocabulary does not supply a PoV selection theorem. |
| Baez–Genovese–Master–Shulman: [Categories of Nets](https://arxiv.org/html/2101.04238v2) | Select individual versus collective token semantics. Our `Resource →₀ ℕ` marking counts inventory, while resource IDs and nullifiers retain identity. Define the actual net and map each accepted transition to a firing with the same consumed/produced resources. |
| Cushing et al.: [Petri-net workflow modeling and incentivization](https://doi.org/10.1109/TPS-ISA58951.2023.00036) | Model proof production, relay handoffs, duty assignment and evidence acceptance as on-chain/off-chain workflow transitions. A receipt must bind the task, performer, predecessor and result before it affects reliability or rewards. |
| Swan–Kido–dos Santos: [Higher Categorical Cryptoeconomics](https://doi.org/10.13140/RG.2.2.32477.73445), and Gabbay: [Algebras of UTxO Blockchains](https://doi.org/10.1017/S0960129521000438) | Retain the architectural lineage and compare composable typed histories. Any categorical execution or computad construction needs an explicit adapter to the existing checked transition system. |

The resulting modeling task is a net of authorized ledger/evidence transitions
whose resource flow refines
[`ValueFlow`](../lean/Protocol/Ledger/ValueFlow.lean) and
[`OwnedResource`](../lean/Protocol/Ledger/OwnedResource.lean). Keep the cellular
sheaf used for encrypted payloads and relay restrictions explicitly connected
to that net through maps; the resource marking, sheaf stalk and validator
weight have different types and roles. Net execution organizes the protocol;
the proof backend, network privacy and consensus still need their own laws.

## Validation recorded for this audit

- The [bounded owner-proof regression](../scripts/check_bounded_zk.sh) exercises
  a local Groth16 setup, a seven-unit transition and a second eligible recipient
  with identical geometry. The fresh verifier accepts the first signing input
  and rejects reusing its proof for the second. The owned-resource checker
  rejects replay against the computed successor and an altered payload opening.
  The circuit tests cover signed boundary values and changes to all five public
  digests. [Profile and trust assumptions](../runtime/vertra-zk/README.md)

- Paper 1's Palomar mechanism abstract now names the unrestricted-integer
  subset-sum/parity-target decision reduction in a separate sentence.
  Packaging/static verification passed for 16 selected theorems, 10 main
  results, and the 100-module closure. This did not run protected preflight
  or update a hosted registry.
- `lake build Consensus.ProofOfValue Consensus.Reliability
  Protocol.Consensus.Quorum Protocol.Routing.Examples
  Protocol.Routing.LocalRelay` passed.
- `cargo test --locked --offline --manifest-path
  runtime/hcp-relay-keys/Cargo.toml` passed both existing tests, including
  message/key substitution, fixed widths, and existing-file rejection.
- `CARGO_NET_OFFLINE=true sh scripts/check_local_chain.sh` passed: exact
  Rust/Lean wallet agreement, two transfers, signed process handoffs, offline
  cell selection, route/payload substitution rejection, checked history sync,
  replay/fork/damage rejection, and receiver continuation to height 3.
- All nine protocol reference records rendered with BibTeX. The source index
  contains 47 unique keys, all present in the paper bibliographies. Local
  links in the audit, source ledger and Paper 2 README pass.
- The archived findings above are source-level findings. The archived node
  and onion service were not built or run for this audit.
