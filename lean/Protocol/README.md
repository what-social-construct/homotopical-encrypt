# Protocol core

## Vertra development path

[Paper 2's section map](../../papers/paper2/README.md) follows the transfer
from authorization to delivery. The [weighted example](../../runtime/vertra-validator/README.md)
and the [four-validator runs](../../runtime/vertra-consensus/README.md)
use separate committee profiles. The [host guide](../../runtime/vertra-consensus/HOSTS.md)
lists the public exchange, key roles and independent pins.

| Step | Lean entry point | Evidence or limit |
|---|---|---|
| Owner value | [StableValue](Transfer/Signing/StableValue.lean) and [BoundedProof](Transfer/Owned/BoundedProof.lean) | An anchored intent survives a round change at the same parent. The backend checks one public development witness profile. |
| Observation | [Observation](Consensus/Observation.lean), [LocalValidator](Consensus/LocalValidator.lean) | The signed series profile binds a separate source key into the committee pin. `Observation.verify` checks the source signature, profile, committee, epoch, height, parent checkpoint, cell and selected proof against the 283-byte record. Admission checks both proof slots. Measurement accuracy is external. |
| Vote | [SpectralV1](../Axioms/SpectralV1.lean), [SpectralSupport](Oracle/SpectralSupport.lean), [ValidatorRegistry](Consensus/ValidatorRegistry.lean) | Lean classifies the supplied ticks. An Undetermined reading holds admission and an Invalid reading rejects it. Both leave the input unspent. Registered signers authenticate the complete recomputed target. |
| Accepted update | [OwnedFiring](Ledger/OwnedFiring.lean) and [CertifiedVotes](Transfer/Owned/CertifiedVotes.lean) | An authenticated acceptance quorum certifies the checked successor and its resource changes under the runtime contract. |
| Agreement | [VoteJournal](Consensus/VoteJournal.lean) | Same-slot agreement assumes honest signatures come from a single persistent execution. The [two-phase model](Consensus/RoundLock.lean) proves cross-round agreement given honest lock histories. [Four validators](Consensus/RoundLockExample.lean) illustrate the fault threshold. |
| Signed rounds | [RoundBallot](Consensus/RoundBallot.lean), [RoundReplay](Consensus/RoundReplay.lean), [RoundNode](Consensus/RoundNode.lean) | The outer ballot determines the original target, round and phase. Checked histories and honest vote origins give the lock rules for the same observed signatures. |
| Compact signer | [RoundJournal](Consensus/RoundJournal.lean) | `Reachable.replay` derives a checked journal from signer steps. `Reachable.lock_eq`, `retained` and `switched` connect the current lock and changes to saved prevote certificates. Constructing a common `trace` still requires authenticated origins and the fault bound. |
| Round progress | [RoundProgress](Consensus/RoundProgress.lean) | `Run.Favorable.progress` gives both checked quorums and a decision by `S + 4P + 3D` from first entry into a suitable buffered round. The premises include a proposer in the quorum, fresh slots, an acceptable offer, authenticated shares, bounded entry, work and delivery, and strictly later expiry. |
| Rotating proposer | [RoundOpportunity](Consensus/RoundOpportunity.lean) | One of three honest validators with a highest saved lock has a turn within three round advances. If the three make no intervening precommit, have fresh slots and retain verified evidence, that proposer's own reservation supplies a compatible justification. The timing bound starts at that turn. |
| Bounded changes | [RoundChange](Consensus/RoundChange.lean) | Given at most `B` distinct responder precommit rounds in `[b,b+3B+3)` and room in the wire format, `opportunity_spec` finds a turn by `b+3B+3`. The checked prefix can start a new run under `progress`. Cutting the trace gives no permission to rewind a signer. |
| Current proposer | [RoundProposal](Consensus/RoundProposal.lean) | At a fresh round, a responsive proposer uses the latest checked earlier prevote certificate in its own inbox, or the fallback if none qualifies. If each lock is covered by evidence at least as recent, `compatible` and `progress` apply with retained verification and service. `Disseminated.ready` suffices when the reachable signers match the journals, their cursors are fresh and the proposer receives every active backing certificate. By `Covers.of_summaries`, each peer can instead send its newest eligible certificate when the combined local evidence covers all locks. |
| One missed turn | [RoundEntry](Consensus/RoundEntry.lean) | Three fresh responders close a silent proposer’s round without voting or jumping ahead. `reservations` preserves every prior choice. `timeout_skew` bounds the next entry spread. `ready_after_timeout` derives fresh slots and lock coverage from delivery of each nonempty pool’s newest certificate. `progress_after_timeout` adds the remaining service assumptions and proves both quorum checks and a decision at every responder. |
| Timeouts and jumps | [RoundCatchup](Consensus/RoundCatchup.lean) | `Second.unique` fixes the destination and `Exit.witness` gives an honest sender at or above it. `Path.reached` and `Path.backing` preserve signer reachability and historical evidence across lock changes. Once the paths meet, `Routes.ready` derives coverage. `Routes.progress` and `Routes.progress_after_outsider` add the conditions for a checked decision. |
| Staggered restart | [RoundHeal](Consensus/RoundHeal.lean) | `Healing.overlap` derives common entry from two timely authenticated reports under the stated restrictions on competing rounds. `reservations` preserves previous votes. `ready` and `progress` add the gathering and voting conditions with explicit timer error. |
| Three restart rounds (H190) | [RoundStair](Consensus/RoundStair.lean) | `Scenario.convergence` derives two threshold crossings, one timeout and fresh overlapping slots with retained locks and files. `retained_required` identifies why an earlier report matters. `progress` adds timely evidence, bounded service and the remaining timer checks. |
| Shared timers (H192) | [RoundShared](Consensus/RoundShared.lean) | `Window.convergence` and `Window.progress` use the time remaining on the leading responder's original alarm. In a separate three-emitter case, `expired_before_offer` and `no_decision` rule out a decision in the missed round. |
| Recovery after one prevote (H194) | [RoundBuffered](Consensus/RoundBuffered.lean) | `Window.progress` derives checked decisions at six given the controlled loss at five, a retained certificate, two buffered copies of the same proposal, authenticated status delivery, renewed timers and bounded service. |
| Delayed messages at a new height (H196) | [HeightIsolation](Consensus/HeightIsolation.lean) | `check_unchanged` preserves the result of every quorum check at a different height. `feed_unchanged` and `one_sender` exclude an old status from the two-sender catch-up rule. `buffered_successor` connects the recovered payment to a fresh certificate requirement at height two. |
| Restart before voting (H197) | [RoundRejoin](Consensus/RoundRejoin.lean) | `unchanged` excludes any jump on a prefix with only one advanced sender. `jump_one` derives the first destination from the second current report. `same_prevote` compares the reopened signer’s journal with an uninterrupted first reservation. |
| Restart after reserving a prevote (H198) | [RoundResend](Consensus/RoundResend.lean) | `exact_retry` recovers the original share and refuses a conflicting target. `support_iff` identifies the only vote a delivery can add. `observed_once` and `duplicate_rejected` cover repeated observations and duplicate certificate entries. |
| Restart after one delivery (H199) | [RoundHandoff](Consensus/RoundHandoff.lean) | `partial_delivery` preserves the first receiver’s observations and adds only the missing vote to the second. `quorum_iff` compares registered support. `certificate_iff` identifies the remaining requirements for the ordered three-share certificate. |
| Restart with a locked precommit (H200) | [RoundPrecommit](Consensus/RoundPrecommit.lean) | `recovered_lock` identifies the retained prevote certificate. `exact_retry` preserves the lock and reissues the same share. `partial_delivery` compares the two receivers after checking the attached prevotes. |
| Certify a payment after retry (H201) | [Owned.Precommit](Transfer/Owned/Precommit.lean) | `checked_exchange` checks both certificates in all three active views. `certified_exchange` certifies the checked successor. `extends_parent` derives its links to the supplied parent and a certified two-target prefix. |
| Committed checkpoint | [RoundCertificate](Consensus/RoundCertificate.lean), [RoundChain](Storage/PublicStack/RoundChain.lean) | A replacement replica independently verifies the archived proof, complete successor and both quorums for one funded height. |
| Certified prefix | [CertifiedPrefix](Consensus/CertifiedPrefix.lean) | For contiguous certified targets under the same committee and height offset, a shared checked trace per common height gives equality on the shorter prefix. Signer subsets and rounds may differ. |
| Successive payments | [ValidatorChain](Storage/PublicStack/ValidatorChain.lean) | Beginning at the funded state, derive the live input, verify its owner's proof and both quorums at each height, then check the exact checkpoint before publication or readout. |
| Checked continuation | [ValidatorChain](Storage/PublicStack/ValidatorChain.lean) and [HistoryIndex](Storage/PublicStack/HistoryIndex.lean) | `anchor` records the result of full local replay. With the prior pin and independently retained token, `restore-suffix` checks the local prefix, the target pin, strict extension in order and every new transition before publication. |
| Interrupted publication | [Recovery](Storage/PublicStack/Recovery.lean) and [ValidatorChain](Storage/PublicStack/ValidatorChain.lean) | `choose` selects verification of a strict extension or confirmation of the active target. `Attempts.at_most_once` counts pointer changes for one request. `Attempts.acknowledged` relates successful replies to a single activation. |
| Resumable suffix (H191) | [Pieces](Storage/PublicStack/Pieces.lean) | `Fetch.complete` and `Fetch.remaining` count verified payload across cache losses and restarts. `join` composes ordered extensions. `never_intermediate` excludes a third active tip during a single atomic publication request. |
| Persistent delivery budget (H193) | [PieceBudget](Storage/PublicStack/PieceBudget.lean) | `Run.account` and `Run.complete` include the inventory and forfeited reservations. `Run.can_finish` gives the exact allowance needed for a failure-free continuation. `Run.insufficient` rules out completion after a shortfall if losses and forfeitures cannot decrease. |
| Interrupted first request (H195) | [PieceBudget](Storage/PublicStack/PieceBudget.lean) | `Run.interrupted` records one forfeiture and an empty cache. `Run.exact_after_exit` gives a completion at zero balance. `Run.short_after_exit` and `Run.refuse_last` explain the one-byte shortfall. |
| Submission | [Submission](Routing/Submission.lean) | One station checks its latest entry after either relay delivers. Exact retries and successive renewals preserve the four digests. Two intact logs allow four reservations per relay and recipient in the fixed scope. |
| Delivery | [Handoff](Routing/Handoff.lean), [BucketPath](Routing/BucketPath.lean), [LocalRelay](Routing/LocalRelay.lean), [CertifiedChain](Storage/PublicStack/CertifiedChain.lean) | A supplied route and an independently pinned single-step history have different checks. Both the archive and detached votes must verify. |

### Checks

From `lean/`, build the [focused proof entry](Vertra.lean) and the
[executable series reader](Storage/PublicStack/ValidatorChain.lean) separately
from the broad aggregate.

```sh
lake build Protocol.Vertra Protocol.Storage.PublicStack.ValidatorChain
```

Run the [checks](../../scripts/check_vertra_consensus.sh) from the repository root.

| Command | What it checks |
|---|---|
| `sh scripts/check_vertra_validator.sh` | Weighted acceptance, a pinned single-step history and loopback replay. |
| `sh scripts/check_vertra_consensus.sh` | Two competing owner proofs at one height, a scheduled split and restart, the 17-share audit and recovery of a certified checkpoint. |
| `sh scripts/check_vertra_consensus.sh --live` | Two successive owners, timed peers and verified mirror retrieval with the development profile that takes unsigned ticks. |
| `sh scripts/check_vertra_consensus.sh --routed` | A source-bound committee, signed observations, two approved submission queues, late-proposer recovery and a [budgeted extension compared with full replay](../../runtime/vertra-consensus/routed_recovery.py). This run includes the separate [14-ballot journal comparison](../../runtime/vertra-consensus/test_journal.py) against a [Lean reader](../../runtime/vertra-consensus/Journal.lean). |
| `sh scripts/check_vertra_consensus.sh --entry` | The [three-peer fixture](../../runtime/vertra-consensus/test_cluster.py) exercises the timeout of proposer 3 and the choice by proposer 0 in round 4. The [trace comparison](../../runtime/vertra-consensus/entry.py) checks the gathered evidence and the timing conditions. |
| `sh scripts/check_vertra_consensus.sh --entry --funded` | The [funded exercise](../../runtime/vertra-consensus/funded_entry.py) repeats that schedule on two admitted spends, brings back the fourth validator and checks all four commits against a fresh restore. |
| `sh scripts/check_vertra_consensus.sh --catchup` | The [peer exercise](../../runtime/vertra-consensus/test_cluster.py) and [observer](../../runtime/vertra-consensus/catchup.py) check two timeouts, a jump based on two reports and an interrupted precommit in round 5. |
| `sh scripts/check_vertra_consensus.sh --catchup --funded` | The [funded version](../../runtime/vertra-consensus/funded_entry.py) adds admission, signed journal replay and an independent restore. A development setup directory may follow `--funded`. |
| `sh scripts/check_vertra_consensus.sh --heal` | Three isolated peers restart at rounds 3, 5 and 5. The [observer](../../runtime/vertra-consensus/heal.py) matches both delayed reports to signed frame records and checks the jump, gathered evidence, votes, decisions and late relay. |
| `sh scripts/check_vertra_consensus.sh --heal --funded [setup]` | The [funded fixture](../../runtime/vertra-consensus/funded_entry.py) adds admission, four journal checks, publication at all four stores and a fresh restore. The optional argument names an existing development setup directory. |
| `sh scripts/check_vertra_consensus.sh --stair [--funded [SETUP]]` | Three responders reopen at rounds 3, 4 and 5. The [observer](../../runtime/vertra-consensus/stair.py) checks both jumps, the retained signed report, the intervening timeout and two timing intervals. Funding adds admission, a journal audit and independent replay. |
| `sh scripts/check_vertra_consensus.sh --shared` | The [observer](../../runtime/vertra-consensus/shared.py) compares two launch orders with the same timers. It checks the feasible window at round 5 and a separate expiry case followed by a round-6 decision. Both runs use preapproved targets. [Journal replay](../../runtime/vertra-consensus/Journal.lean) checks 14 and 15 distinct ballots respectively. |
| `sh scripts/check_vertra_consensus.sh --shared --funded [SETUP]` | The [funded comparison](../../runtime/vertra-consensus/funded_entry.py) uses a separate enrollment and guarded signers for each launch order. Each case admits two spends, audits its own journals and independently restores the decision. Check the same payment state under distinct committee, history and checkpoint pins. |
| `sh scripts/check_vertra_consensus.sh --follow` | The [two-payment exercise](../../runtime/vertra-consensus/follow.py) keeps one registered roster and its guards through both routed payments. The [delayed-message probe](../../runtime/vertra-consensus/stale.py) runs after height-two admission and before voting. |
| `sh scripts/check_vertra_consensus.sh --rejoin` | The [restart exercise](../../runtime/vertra-consensus/rejoin.py) reopens station 3 after the second admission. The [trace checker](../../runtime/vertra-consensus/rejoin_trace.py) checks the current reports and the first jump against local event order and directed sends. |
| `sh scripts/check_vertra_consensus.sh --resend` | The [interruption exercise](../../runtime/vertra-consensus/resend.py) stops station 3 after the first prevote reservation and before broadcast. The [report checker](../../runtime/vertra-consensus/resend_report.py) compares the recovered share and the eventual certificates with the uninterrupted participants. |
| `sh scripts/check_vertra_consensus.sh --handoff` | The [partial delivery exercise](../../runtime/vertra-consensus/handoff.py) interrupts peer 3 after only peer 1 has received its prevote. The [report checker](../../runtime/vertra-consensus/handoff_report.py) distinguishes the repeat at 1 from the first receipt at 2. |
| `sh scripts/check_vertra_consensus.sh --precommit` | A [signed two-height fixture](../../runtime/vertra-consensus/precommit.py) uses synthetic targets. The [report checker](../../runtime/vertra-consensus/precommit_report.py) follows peer 3’s locked precommit across restart, a repeat at 1 and a first delivery at 2. |
| `sh scripts/check_vertra_consensus.sh --precommit --funded` | The [funded exercise](../../runtime/vertra-consensus/funded_precommit.py) interrupts relay pin installation and a locked station during the same two-payment history. It checks publication and an offline read separately. |
| `sh scripts/check_vertra_consensus.sh --history 4 NEW_REPORT.json` | The [history benchmark](../../runtime/vertra-consensus/history.py) certifies four successive payments on a fixed local schedule and restores every prefix from genesis. Use a new report path in an existing directory. A development setup directory can follow the report path. |
| `sh scripts/check_vertra_consensus.sh --continuation NEW_REPORT.json [setup]` | The [continuation comparison](../../runtime/vertra-consensus/continuation.py) extends a height-one store to height two, compares it with full restore and reopens the result with a fresh reader. Supply a new report path and optionally an existing development setup directory. |
| `sh scripts/check_vertra_consensus.sh --recovery NEW_REPORT.json [setup]` | The [recovery exercise](../../runtime/vertra-consensus/recovery.py) interrupts publication before activation at height two and after activation at height three. Use a new report path in an existing directory. The setup directory is optional. |
| `sh scripts/check_vertra_consensus.sh --pieces REPORT.json [SETUP]` | The [piece comparison](../../runtime/vertra-consensus/piece_run.py) uses one committee for the funded three-round restart at height one and two round-zero payments. It compares a resumed suffix transfer from height one to three with successive extensions and full replay. Use a new report path in an existing directory. |

The [issuer](../../runtime/vertra-consensus/dispatch.py) screens the signed
reading before V2 publication. Only ticks 100 through 400 pass. Ticks 99 and
401 give a hold. Other readings are rejected. The source can issue a new
reading for the same proof pair before the first submission. Each relay reserves at most four forwarding
attempts per recipient for the payment, assuming intact local records.
Retries through either relay share one station inbox. The validator checks
both owner proofs, the reading, next height and expiry before opening
the signer. A series owner binds the ordered history root, while the
observation source binds the parent checkpoint. Replay derives both from
the same verified prefix and checks the original source signature against
the chosen proof. After publication, `resume` checks the parent, archive,
checkpoint and local decision before rebuilding a receipt.

The tests use separate processes on one machine. The signed peer frames
are public. The [operator timing reports](../../runtime/vertra-consensus/measure.py)
do not establish independent clocks, fault domains or future delivery.

### How to read the entry and replay checks

The quick entry fixture uses real signer reservations on preapproved
targets. The funded version admits two owner proofs and a signed reading
before starting the same schedule. Validator 0 has a round-0 lock on slot 1. Validator 1
holds a round-2 certificate for slot 2. Validator 3 stays offline in
round 3. After timeout, the test checks that validator 0 applies the
newer evidence before choosing slot 2 in round 4. The comparison matches
the certificate digest across transmission, receipt, use and proposal.
It keeps local durations separate from intervals across clocks, which
depend on declared error bounds. Incomplete phase evidence leaves the
decision deadline unset, even if summary delivery can be assessed.

In the catch-up fixture, peers 1 and 2 time out in rounds 3 and 4.
Peer 0 restarts in round 3 and advances to round 5 only after two
distinct signed reports. A second interruption occurs after it reserves
a precommit but before the other peers receive it. The test removes
the replaceable certificate cache, preserves the backing and switch
files and checks that the resumed ballot is unchanged. Peer 3 learns
the decision later. The observer compares local event order and frame
digests across restarts. It gives no common-clock decision deadline.

In the healed partition fixture, all three responders restart before
the final turn. Peer 0 reopens round 3 with its earlier lock. Peers 1
and 2 reopen round 5. The harness releases the two delayed links in
sequence. Peer 0 needs both reports to jump. Proposer 1 has the round-2
certificate for slot 2. All three must assemble a decision from votes.
Peer 3 rejoins by relay. Set `VERTRA_OBSERVATIONS` to a new directory
to retain the event files and `heal.json`. The measured interval runs
from the first fresh entry after restart to the third vote decision.
The setup timeouts and the later relay fall outside that interval.

In the three-round restart fixture, validators 0, 1 and 2 reopen at
rounds 3, 4 and 5 respectively. Validator 0 hears 2 first and then 1,
so it advances to round 4. When validator 1 times out and advertises
round 5, validator 0 can use the same signed report from 2 to advance
again before proposing. A late copy of 1's round-4 report cannot trigger
that jump. The observer compares the third vote decision with both the
first responsive reopen and proposer 1's entry into round 5. Validator 2
keeps its original timer. The later relay to validator 3 falls outside
both intervals.

For the funded schedules, the [journal check](../../runtime/vertra-consensus/entry_journal.py)
loads the actual pinned committee in [Journal.lean](../../runtime/vertra-consensus/Journal.lean).
It checks the eight ballots in the preparatory rounds and the six
ballots in the final certificates against four reconstructed journals.
The shared-timer expiry case also includes a lone round-five prevote.
A missing switch proof or a substitution from the deciding round must
fail even after the new lock is established.

In Lean, `S` bounds initial entry skew, `W` is the missed turn’s timeout
and `R` bounds local overrun. Let `J = S + R`. With `A` for preparing
and processing a summary and `D` for one-way delivery, choose a gather
period `G ≥ J + A + D`. Early messages are buffered. Verification at
the cutoff precedes selection. Given the other service assumptions and
local work at most `P` per voting stage, a successor timeout
`T > J + G + 4P + 3D` suffices for a decision by
`W + J + G + 4P + 3D` from first entry into the missed turn. The proof
uses a common clock. The local fixture uses equal timers, `W = T`.

For finite paths, suppose each responder times out between `m` and `n`
times and jumps at most `k` times. Two distinct authenticated reports
support each jump. Both were sent by local entry plus `F` and reached
verified receipt within `D_jump`. They trigger the jump by local timeout.
Advancing takes at most `R` additional ticks. With initial entries by `S`, `Routes.interval` bounds entry to
the common turn by `L = mW` and `U = S + n(W+R) + k(min(W,F+D_jump)+R)`.
Use `J = U−L` for gathering and voting. With the same final service
conditions, the decision is due by `L + J + G + 4P + 3D`. If the common
turn has a silent fourth proposer, add `W` to `L` and `R` to `J` before
applying those conditions to the successor. Reaching a common turn and
authenticating the reports are assumptions.

For staggered restarts, two responders must reopen at the same fresh
turn and the third at an earlier turn. Let `S` bound reopening, `F`
the wait to send after both endpoints reopen, `Dc` delivery through
verification and `R` the work to advance. Put `B = S + F + Dc + R`.
No higher report may be accepted through `B`. The lagging peer must
see no intervening future round through `S + F + Dc`. With timer error
`E` and `B + E < W`, the first qualifying pair brings the lagging peer
to the shared turn before any initial alarm. The gathering and expiry
conditions are `G ≥ B + A + D + E` and `T > B + G + E + 4P + 3D + E`.
They allow the actual gather to differ from `G` by up to `E` and expiry
to occur up to `E` early. Under the remaining signer, proposer and
service hypotheses the decision bound is `B + G + E + 4P + 3D`.
The observer assumes independent absolute wall-clock error bounds and
bounded local duration error. Its margins describe only that sample.

For three different restart rounds `b < m < m+1`, use `J = F + Dc + R`
and `U = S + W + E + R`. Here `W` is the middle responder's short timeout,
`V` is the long timeout of the other two and `H` is the intermediate
proposer's gather period. `Bounds.Fits` requires `S + J + E < W`,
`U + J + E < H ≤ V` and `U + W + E < V`. The schedule restricts which
authenticated reports can arrive before each jump and excludes higher
rounds through `U + J`. The final gather and expiry conditions above
use `J` in place of `B` and `W` in place of `T`. With fresh matching
journals, timely summaries, retained observations and the stated voting
service, the bound from the first reopen is `U + J + G + E + 4P + 3D`.

### One timeout and gather setting for all three responders

`RoundShared` keeps the report order and signer conditions of the two
jumps. It starts the clock at the middle responder's reopen. All three
configure timeout `W` and gather period `G`. Let `c` lower-bound the
leading responder's reopen and `m` the lagging responder's entry into
the intermediate round. Here `m` is a time. Put `U = W + E + R` and
`Q = J + G + E + 4P + 3D`. In addition to the initial jump and final
gather bounds, require

- `U + J + E < m + G` so the second jump precedes the intermediate offer,
- `Q + E < W` for the newly armed timers, and
- `U + Q + E < c + W` for the leading responder's original alarm.

Under the remaining timing and service hypotheses, all three decide by
`U + Q`. The failure case needs separate evidence. If the leading
responder expires at or before the offer, it cannot prevote. The other
two votes cannot form a quorum in the four-unit committee. This conclusion
concerns one round with three emitters, no earlier proposal and no imported
certificate for that round. The local test also checks the next round
under a different delivery schedule. It gives no general retry deadline.

### Decide from a buffered proposal after a lone prevote

`RoundBuffered` starts its clock when validator 2 enters six. Validator 0
misses validator 1's offer at five. Validator 1 casts the only prevote
at five, renewing its timer while keeping its lock. Both validators
buffer 2's proposal and prevote for six while still at five. Validator 0
times out. Its next report and 2's retained report let 1 jump to six.
The proposal uses the checked round-two certificate for slot 2.

Let `aₗ, aᵤ` and `bₗ, bᵤ` bound the round-five entries of validators 0 and
1 relative to that clock. Validator 0 enters six between `L = aₗ + W − E`
and `H = aᵤ + W + E + R`. The last entry is due by `J = H + F + Dc + R`.
Put `K = G + E + 2P` for gathering, proposing and casting a prevote and
`U = J + 3P + 2D` for the decision deadline. The timing conditions are

- `max(aᵤ, bᵤ) + E < G`, `K + D < L`, `bᵤ + K < L` and `K + E < W`
  for entry, the buffered messages and the initial votes,
- `J + 2E < bₗ + G + W` and `U + 2E < G + W` for the renewed timers,
- `U + E < L + W` for the fresh timers.

With the stated reachable journals, retained evidence, authenticated
reports, controlled delivery and bounded processing, the bound from 2's
entry into five is `W + E + R + U`. The fourth peer rejoins later.

### Keep delayed votes and reports out of the next height

[HeightIsolation](Consensus/HeightIsolation.lean) separates two checks.
For a ballot, the verifier records the signer, exact message and signature.
`votes_iff` and `check_unchanged` show that adding an observation from
another height changes neither the supporting voters nor a certificate
check. A reused signature in a successful check would need an independent
observation on the new message (`recheck_required`). After validator 1's
lone prevote at five and the decision at six, `buffered_successor` reduces
certification of the two-target list to a height-two precommit certificate.
The ledger reader still checks the parent and the owner transition.

For a peer report, the signed scope carries the height explicitly as
eight big-endian bytes. `stale_frame` proves that a different encodable
height fails the [peer's first receive check](../../runtime/vertra-consensus/peer.py)
even under the same committee and roster. No inequality between target
digests is needed. `catchup_iff` preserves both the two-sender threshold
and the ranking of reports.

In `--follow`, the probe reconstructs two height-one reports and the frame
carrying the lone prevote, authenticates them and matches their digests to
logged sends. It calls the idle height-two peer directly. It must reject
all three frames and the same vote inside a newly signed envelope, keep
its round and signer files unchanged, and accept current heartbeats from
the two senders. The [offline tests](../../runtime/vertra-consensus/test_stale.py)
also reject damaged originals, altered log records and a receiver that
drops every frame. These checks exercise the local verifier separately
from the proof about exact messages.

The reader retains its checked first checkpoint and token before the
successor. The backup relay delivers the signed references with the
issuer offline. Validators 1, 2 and 3 must decide in round one of
height two before validator 0 starts its peer and learns the decision.
Once both mirrors stop, the [recovery comparison](../../runtime/vertra-consensus/routed_recovery.py)
checks the extension against a full restore, including both pairs of
certificates and the recipient’s wallet output.

### Reopen an admitted signer before the first vote

[RoundRejoin](Consensus/RoundRejoin.lean) starts peer 3 in round zero at
height two with an empty list of received reports. On every prefix made
up of height-one frames, round-zero heartbeats and reports from 2,
`no_pair` excludes a catch-up pair and `unchanged` preserves the signer.
This holds even if the second sender never arrives. Given a verified
report from 2 at any round above zero, followed by 1 at round one before
the alarm, `first_pair` and `jump_one` force a jump to one. The steps
cover receipt alone, with no competing timeout, decision or local vote.

`mismatch` rejects a decoded token different from the committed guard.
Given two reachable signer states loaded from the same authenticated
image and guard, `Reopen.idle_again` recovers the original idle cursor.
`rejoin` closes an empty round zero and leaves a replayable journal
without a lock. For a common admitted target, `same_prevote` gives equal
journals after the first reservation, with no precommit. The decoding,
signature checks and storage assumptions are explicit. The result does
not cover a pending guard update or coordinated rollback.

In `--rejoin`, station 3 restarts before launching its peer. Peer 2
reports round one. Delayed height-one traffic and a repeat from 2 must
leave 3 at zero. Peer 1's heartbeat at zero marks the ordering before
its report at one completes the pair. The local TCP exercise checks the
subsequent votes and the decision relayed to 0 separately.

### Retry the reserved prevote before broadcast

[RoundResend](Consensus/RoundResend.lean) treats an interruption after
validator 3 reserves its unlocked round-one prevote at height two.
`retry_after_timeout` starts with an idle signer closing zero, as in
`--resend`. The separate `retry_after_rejoin` corollary uses H197's
two-sender jump. Both paths lead to `exact_retry`.

With the committed snapshot and guard intact, the recovered cursor
identifies the reserved target. The model assumes faithful lock recovery,
a reachable history and a fixed signing key whose deterministic signature
on the canonical message is 64 bytes and verifies. After any number of
retries, the same request returns the same 65 bytes including the signer
ID. Only the proof's list of releases grows. A different admitted target
leaves the entire state unchanged and produces no share. `released_only`
also rules out an earlier conflicting release in that step.

`support_iff` adds just that vote to the observations upon verified
receipt. Recording it again leaves the table unchanged. The actual ballot
checker rejects a certificate that lists a signer twice, even with two
different signatures. These results leave delivery, later quorum formation
and comparison of ledger tips to the funded exercise.

### Retry after one receiver has the share

[RoundHandoff](Consensus/RoundHandoff.lean) uses the same height-two
reservation. Receiver 1 retains the exact verified triple. Receiver 2
has no prevote from 3 for this target in round one. Their tables can
otherwise differ. Any number of verified retries leaves the first
table unchanged. After one or more copies at 2, `inserted_iff` identifies
the only new triple and `partial_delivery` identifies the only new vote.

In the isolated interval of `--handoff`, the supporting IDs are
`{1, 3}` at peer 1 and `{3}` at peer 2 after its first receipt.
`no_quorum` covers either view whenever the combined weight of 1
and 3 is at most two thirds of the committee weight.

If the receivers already agree on support for this prevote at every
other registered ID, `quorum_iff` gives the same quorum judgment after
delivery. Both judgments can still be negative. For the ordered list
`[1, 2, 3]`, `certificate_catchup` assumes strict registered quorum weight
and the same verified 64-byte signatures at 1 and 2 in both views.
Only the first receiver could check that certificate before delivery.
Both can check it afterward. These comparisons assume the specified
receipts and leave later voting and decision to the live exercise.

### Recover a locked precommit

[RoundPrecommit](Consensus/RoundPrecommit.lean) starts with a reachable
round-one precommit reservation at height two. Reading the same committed
image under the original guard restores the cursor. Both signer histories
must be reachable, and the peer must retain the original lock file at
that reservation key. `unique_file` follows from the rule for staging
evidence. `recovered_lock` derives the common lock and the same checked
list of prevotes in both journal rows.

Under deterministic signing and verification, `exact_retry` returns
the same 65-byte precommit share. The recovered lock, evidence and replay
journal survive every retry. A different target, a missing proof or a
failed prevote check yields no share and leaves the state unchanged.

The original frame can carry a standalone prevote that the retry omits.
Compare the precommit share and its backing certificate. Starting from
the observations after the carried prevotes have been verified,
`partial_delivery` preserves peer 1's table and adds only the missing
precommit from 3 at peer 2. `prevote_check_unchanged` covers every
prevote check, including prior failures. Transport and any subsequent
decision are separate from these claims.

In the signed synthetic fixture, peer 1 still has precommitters
`{1, 3}` and peer 2 now has `{2, 3}`. By `no_quorum`, neither can
obtain a precommit quorum from repeated deliveries of this share.
Both still need another signer under the four equal weights.

### Certify the payment after the remaining deliveries

[Owned.Precommit](Transfer/Owned/Precommit.lean) takes the same recovery
and a checked list of backing prevotes. The two other signers have
observed their own precommits. Given successful verification and quorum
weight for the three IDs, model the remaining deliveries from 1 and 2
to 3, from 1 to 2 and from 2 to 1. `checked_exchange` derives both
ordered certificate checks at each of the three active peers.

`outer_iff` restores the round-one precommit domain and header before
looking up the verified signature on the complete vote target.
`certified_exchange` takes the same checked packet, parent state,
proposal and spectral judgment at all three peers. Under the runtime
contract, each view certifies that target and the same computed successor,
with the individual resource firing and spent input. Given a checked
first-height precommit and the checkpoint's tip and state root,
`extends_parent` derives the block and state links and a certified
two-target prefix. The proof assumes the specified deliveries. Installing
relay pins, validating a local checkpoint, publishing and reading stored
bytes remain separate runtime checks.

### Full replay and checked continuation

The history command takes a positive height count. The benchmark uses four. All four
guarded signers vote in round zero at each height. The first four spends
follow `0 → 2 → 3 → 6 → 7`. After the writers exit, one persistent Lean
worker restores each prefix into a fresh genesis store. The report separates
bucket, checkpoint and certificate bytes. Its `restore_ns` interval covers
verification and publication. Setup, proving, worker startup and store
initialization are outside the interval. This exercise uses no peer election
or network transport.

Full replay remains the default. To reuse a nonempty local prefix, run
`anchor` under the independent committee and prior checkpoint pins.
It replays the prefix from genesis and returns a 32-byte token binding
the committee, checkpoint and ordered pairs of detached certificates.
Retain this token separately from the store and the mirror. A checkpoint
pin alone does not authenticate the certificate pairs.

The sender’s `export-suffix` provides the target checkpoint, full ordered
index, a bucket of only the new stacks and their certificate pairs.
[bundle.py](../../runtime/vertra-consensus/bundle.py) selects this inventory
only when `index` or `fetch` receives `--after-height` with a positive
height strictly below the target. The reader checks the active history,
local archive objects and retained evidence against its prior pin and
token. It verifies the extension under a separate target pin and replays
each new packet, observation and both quorums. The comparison fetches
from the surviving loopback mirror, takes both mirrors offline and tests
that damaged inputs leave the previous active history unchanged.

### Recover an interrupted extension

After an uncertain reply to `restore-suffix`, use the same arguments with
`recover-suffix`. From `lean/` the command form is

```sh
lake env lean --run ../runtime/vertra-consensus/Vertra.lean recover-suffix \
  REGISTRY COMMITTEE STORE PRIOR_CHECKPOINT TOKEN BUNDLE TARGET_CHECKPOINT
```

Under the writer lock, the reader checks the pinned checkpoints and
the locally retained token. At the predecessor it verifies the downloaded
strict extension and returns `recovery=published` after activation. At the
target it replays the full local history, checks the strict prefix and
exact prior checkpoint and returns `recovery=already-active` without
opening the download or replacing the tip. Equal history roots, an
unrelated active tip or failed evidence checks stop the operation.
Obtain a fresh `anchor` for the next extension.

The [download exercise](../../runtime/vertra-consensus/continuation.py)
withholds the last certificate pair at height three. On retry it checks
a cached checkpoint after its mirror copy disappears and repairs a
damaged cached index. It compares both downloaded suffixes with their
exports after stopping the mirrors. The [test child](../../runtime/vertra-consensus/CrashSuffix.lean)
then exits on either side of the pointer change in successive extensions.
The model assumes atomic replacement, intact retained objects and no
intervening tip change. Process exit gives no power-loss guarantee.

### Resume a multi-height download

The [piece client](../../runtime/vertra-consensus/pieces.py) splits each
public suffix file into bounded pieces. The reader rechecks surviving
cache entries after interruption and uses pinned mutual TLS for missing
pieces. It verifies every whole-file digest and the ordinary suffix index
before exposing the complete download. The [operator procedure](../../runtime/vertra-consensus/HOSTS.md#resume-a-suffix-by-piece)
keeps the prefix token local and the checkpoint pin independent.

In `Pieces.Fetch`, the cache begins empty and holds exact verified byte
strings. Completion costs one copy of each distinct required piece plus
the bytes discarded before completion. With no further losses, a restart
saves the full length of every retained piece. Assembly still includes
repeated pieces in order. The count excludes metadata, framing, failed
responses and interrupted writes. Hash binding, verification of actual
files and mirror availability are separate obligations.

The comparison uses the same three certified heights for a full replay,
two extensions `1 → 2 → 3` and one `1 → 3` extension after interrupted
retrieval. The test child exits after caching four distinct pieces.
The harness stops one mirror, removes a retained piece from the other
and damages a different cached piece. A fresh client must reuse the
first and replace the second. Both mirrors go offline before replay.
`Pieces.join` concerns the ordered roots. The reader must still
check each new packet, observation and certificate pair. Only the single
request has the two-endpoint publication guarantee under `Recovery`.

### Account for a fixed delivery allowance

`PieceBudget.Run` fixes one request and starts with an empty cache.
At every recovery boundary the total charge equals the canonical inventory
length plus distinct retained bytes, discarded bytes and forfeited
reservations. For bounded nonempty pieces, completing the request without
further losses or failed attempts is possible exactly when the unspent
allowance covers all missing distinct bytes. This is an existence result.
The model supplies no mirror availability guarantee.

The [routed recovery exercise](../../runtime/vertra-consensus/routed_recovery.py)
sets an 11 KiB limit for the extension from height one to two. The
[counter](../../runtime/vertra-consensus/budget.py) pins the inventory,
heights, checkpoint and allowance before any GET. One reservation covers
the ordered mirrors for a missing piece. A crash before installation can
forfeit it. The exercise stops after four verified pieces, removes one
mirror, damages one cached piece and refuses a changed limit. The reader
must reuse a different piece absent from the surviving mirror.

Two further cases keep that checked prefix, restore the public mirror
copy and start with separate empty caches. Each child exits after its
first reservation and before any connection. Write `M` for the inventory
length, `s(N)` for the size of the distinct required pieces and `F` for
the forfeited length. At `M + s(N) + F`, a failure-free continuation
spends the last byte. With one byte less the final missing piece costs
one byte more than the remaining allowance. The reader must refuse it
before calling a provider. Repeating the attempt must leave the budget
and prefix unchanged and expose no destination.

The [report](../../runtime/vertra-consensus/HOSTS.md#read-the-routed-allowance-comparison)
separates both cases from the damaged cache. The exact-limit download
must match the repaired files byte for byte. Lean checks that download
offline and the fixture compares the restored ledger, both certificate
pairs and wallet output with cold replay. The allowance assumes intact local records.
It excludes TLS, framing and failed response bytes. See the
[operator guide](../../runtime/vertra-network/README.md#limit-a-resumed-transfer).

### Proof dependencies

To inspect the proof dependencies after the focused build, pass this
example to `lake env lean --stdin` from `lean/`.

```lean
import Protocol.Vertra
import Protocol.Storage.PublicStack.Recovery
open HomotopicalEncryption.Protocol.Consensus
#print axioms CertifiedPrefix.common_prefix
#print axioms CertifiedPrefix.isPrefix_of_length_le
#print axioms CertifiedPrefix.eq_of_length_eq
#print axioms RoundJournal.Reachable.replay
#print axioms RoundChange.opportunity_spec
#print axioms RoundChange.progress
#print axioms RoundProposal.Disseminated.ready
#print axioms RoundProposal.Covers.of_summaries
#print axioms RoundProposal.progress
#print axioms RoundProposal.one_of_two
#print axioms RoundEntry.reservations
#print axioms RoundEntry.timeout_skew
#print axioms RoundEntry.ready_after_timeout
#print axioms RoundEntry.progress_after_timeout
#print axioms RoundCatchup.Second.unique
#print axioms RoundCatchup.Exit.witness
#print axioms RoundCatchup.Path.backing
#print axioms RoundCatchup.Routes.spread
#print axioms RoundCatchup.Routes.ready
#print axioms RoundCatchup.Routes.progress
#print axioms RoundCatchup.Routes.progress_after_outsider
#print axioms RoundHeal.Healing.overlap
#print axioms RoundHeal.Healing.reservations
#print axioms RoundHeal.Healing.ready
#print axioms RoundHeal.Healing.progress
#print axioms RoundStair.Scenario.retained_required
#print axioms RoundStair.Scenario.convergence
#print axioms RoundStair.Scenario.progress
#print axioms RoundShared.Window.convergence
#print axioms RoundShared.Window.progress
#print axioms RoundShared.expired_before_offer
#print axioms RoundShared.no_decision
#print axioms RoundShared.missed_turn
#print axioms RoundBuffered.Window.progress
#print axioms HeightIsolation.votes_iff
#print axioms HeightIsolation.wrong_target
#print axioms HeightIsolation.check_unchanged
#print axioms HeightIsolation.recheck_required
#print axioms HeightIsolation.certified_iff
#print axioms HeightIsolation.stale_frame
#print axioms HeightIsolation.feed_unchanged
#print axioms HeightIsolation.catchup_iff
#print axioms HeightIsolation.one_sender
#print axioms HeightIsolation.buffered_successor
#print axioms RoundRejoin.Link.Earlier.only
#print axioms RoundRejoin.no_pair
#print axioms RoundRejoin.unchanged
#print axioms RoundRejoin.first_pair
#print axioms RoundRejoin.jump_one
#print axioms RoundRejoin.mismatch
#print axioms RoundRejoin.Reopen.idle_again
#print axioms RoundRejoin.rejoin
#print axioms RoundRejoin.same_prevote
#print axioms RoundResend.encoded
#print axioms RoundResend.released_only
#print axioms RoundResend.copies_reachable
#print axioms RoundResend.exact_retry
#print axioms RoundResend.retry_after_timeout
#print axioms RoundResend.retry_after_rejoin
#print axioms RoundResend.support_iff
#print axioms RoundResend.observed_once
#print axioms RoundResend.duplicate_rejected
#print axioms RoundHandoff.received
#print axioms RoundHandoff.unchanged
#print axioms RoundHandoff.inserted_iff
#print axioms RoundHandoff.partial_delivery
#print axioms RoundHandoff.quorum_iff
#print axioms RoundHandoff.no_quorum
#print axioms RoundHandoff.certificate_iff
#print axioms RoundHandoff.certificate_catchup
#print axioms RoundPrecommit.unique_file
#print axioms RoundPrecommit.backed
#print axioms RoundPrecommit.recovered_lock
#print axioms RoundPrecommit.encoded
#print axioms RoundPrecommit.copies_reachable
#print axioms RoundPrecommit.exact_retry
#print axioms RoundPrecommit.prevote_check_unchanged
#print axioms RoundPrecommit.invalid_ignored
#print axioms RoundPrecommit.received
#print axioms RoundPrecommit.unchanged
#print axioms RoundPrecommit.support_iff
#print axioms RoundPrecommit.partial_delivery
#print axioms RoundPrecommit.no_quorum
open HomotopicalEncryption.Protocol.Transfer.Owned
#print axioms Precommit.prevotes_preserved
#print axioms Precommit.checked_exchange
#print axioms Precommit.outer_iff
#print axioms Precommit.certified_of_precommits
#print axioms Precommit.certified_exchange
#print axioms Precommit.extends_parent
open HomotopicalEncryption.Protocol.Storage.PublicStack.Recovery
#print axioms strict_prefix
#print axioms Attempts.at_most_once
#print axioms Attempts.acknowledged
#print axioms lost_then_confirmed
open HomotopicalEncryption.Protocol.Storage.PublicStack
#print axioms Pieces.assemble_spec
#print axioms Pieces.Fetch.complete
#print axioms Pieces.Fetch.remaining
#print axioms Pieces.join
#print axioms Pieces.never_intermediate
#print axioms PieceBudget.Run.account
#print axioms PieceBudget.Run.complete
#print axioms PieceBudget.Run.can_finish
#print axioms PieceBudget.Run.insufficient
#print axioms PieceBudget.Run.interrupted
#print axioms PieceBudget.Run.exact_after_exit
#print axioms PieceBudget.Run.short_after_exit
#print axioms PieceBudget.Run.refuse_last
open HomotopicalEncryption.Protocol.Routing.Submission
#print axioms Trace.bounded
#print axioms Trace.ordered
#print axioms Trace.same_references
```

Read the axiom reports alongside the theorem hypotheses. The prefix
claims require common checked traces and a fault bound.
`RoundProposal.one_of_two` establishes proposer membership.
`RoundEntry` accounts for one timeout. `RoundCatchup` allows different
finite paths with earlier lock changes. `RoundHeal`, `RoundStair` and
`RoundShared` give sufficient restart schedules. `RoundBuffered` treats one
subsequent recovery. `HeightIsolation` assumes the receiver has established
its current height and authenticates the exact bytes. `RoundRejoin`
assumes faithful reopening under the same guard. `RoundResend` also
requires a deterministic signer for byte equality. `RoundHandoff` compares
receiver tables after verified delivery of that same share. `RoundPrecommit`
requires retention of the supporting prevote certificate. Sustained progress
through arbitrary failures remains open. The publication model separately
assumes atomic tip replacement.

## Proof-carrying resource transitions

The first implemented endpoint is one conservative, proof-carrying resource
transition. It reuses `CochainCommitmentData`, the cellular-sheaf payload
interpretation and snapshot, TCB artifact/observation envelopes, and the
existing authenticated proposal and quorum types.

The [local chain](Storage/PublicStack/LocalChain.md) accepts canonical Paper 1
ciphertext files, appends fixture-authorized transfers under a caller-pinned
history, and verifies the stored bytes and ledger across process restarts.

## Modules

| Module | Role |
|---|---|
| `Ledger/ValueFlow` | Mathlib `Finsupp` resource inventories and additive asset valuations; enabled conservative updates preserve the actual inventory value. |
| `Ledger/Nullifier` | Finite spent sets, freshness of the action's body list, monotone consumption and nonempty replay rejection. |
| `Ledger/State`, `Ledger/Transition` | Public state/context, action, candidate, computed successor, concrete validity, deterministic accepted application and connected-execution invariants. |
| `Ledger/Sheaf` | `SnapshotModel.ofSheaf` uses the existing `CochainPayloadInterpretation F`, snapshot root and accepted exact-cochain predicate. |
| `Evidence/Transition` | Identifies the TCB-observed statement with that candidate's validity and joins the same payload, actual states, transition digest and evidence inclusion. |
| `Ledger/Certified` | Attaches the existing acceptance quorum to the same complete proposal, including snapshot root; derives validity and excludes hold/rejection certificates. |
| `Ledger/Examples`, `Ledger/EvidenceExamples` | A positive-value transfer and accepted evidence/quorum fixture; rejection checks for overspending, imbalance, replay, duplicate/empty nullifiers and substituted context. |
| `Storage/Anchor`, `Storage/ProjectionAnchor` | Join the same candidate evidence to the original snapshot/artifact and exact sealed projection manifest, with explicit history authentication and actual gate-database inclusion. Derive payload acceptance and retain the matching quorum/RS-word endpoints. |
| `Ephemeral/Rotation`, `Ephemeral/Delivery`, `Ephemeral/HCP` | Separately imported actual integral/presented rotation, coefficient-preserving recipient recovery, original bound-sample/payload migration and scoped delivery receipts. Channel/authentication, generation and lifecycle enforcement remain explicit. |
| [Ephemeral/NativeDelivery](Ephemeral/NativeDelivery.lean) | Exported by `Protocol.Ephemeral`: exact rational native transport, canonical scoped tokens and held-token byte migration/recovery on the original contexts. Uses the same delivery receipt; concrete protected delivery remains an application obligation. |
| `Transfer` | Focused conditional owned-resource profile: actual catalog and public input-ID nullifier, typed canonical packet checks, trusted-decoder proof result, derived candidate/update, staged hash inputs and original input-manifest/evidence/history joins. Secure primitives and runtime/state-origin/finality contracts remain explicit. |
| `Evidence/TransferCheck`, `Transfer/Operational` | The same canonical packet and resource checks without assumed primitive soundness; local semantic good facts derive validity and actual accepted-invalid outcomes reduce to authorization or exact-payload false acceptance. |
| `Transfer/PublicView`, `Transfer/PublicAssembly`, `Transfer/Confidentiality`, `Transfer/Security` | Original checked release; exact reconstruction from fixed supplied setup, base payload, ciphertext digest and signature/proof bytes; perfect branch distinction for changed public input IDs; conditional one-shot integrity error bound. The assembly event bound requires an independently justified bound on those four variable fields. No primitive estimate or HCP privacy theorem follows. |
| [NativeCommittedRelease](Transfer/PathSignature/NativeCommittedRelease.lean), [Simulation](Transfer/PathSignature/NativeCommittedRelease/Simulation.lean) | The V2 public instance and aligned fields reconstruct the original checked release and signing input. Evidence simulation and adaptive recovery share one byte-oracle cache. The conditional real-release bound charges joint simulation error, including the message and live cache. |
| [HonestEvidence](Transfer/PathSignature/NativeCommittedRelease/HonestEvidence.lean), [Honest](Transfer/PathSignature/NativeCommittedRelease/Honest.lean) | The selected CRS prover signs the full V2 input with the original nonce-bearing witness and sampled proof randomness. Honest and simulated evidence start from the same native sample and live cache. An almost-everywhere conditional release-and-cache distance implies the joint-prefix premise and honest recovery bound. The backend must establish that distance estimate. |
| [Checked](Transfer/PathSignature/NativeCommittedRelease/Checked.lean), [Payload](Transfer/PathSignature/NativeCommittedRelease/Payload.lean) | The producer uses the exact certificate subject and ciphertext digest. Reading an already cached digest preserves the cache. The generated owner and payload bytes pass the original operational checker under the stated setup, approval, observation binding, primitive correctness and encoding hypotheses. |
| `Transfer/Primitives` | Actual owner/key/message/history and byte-proof backend agreement, with five-event same-PMF error composition. Query coverage, backend-to-original-context refinement and concrete primitive budgets remain explicit. Current spectral runtime paths do not instantiate these joins. |
| [Transfer/Certificates](Transfer/Certificates.lean), [Certificates/Statement](Transfer/Certificates/Statement.lean) | The generic reflection contract remains available. The constructed adapter executes the selected byte verifier on the original full subject, with reflexive algorithm agreement and canonical-decoding reflection for its declared meaning. Actual checking yields certification or backend false acceptance; this supplies no arbitrary-verifier soundness or knowledge theorem. |
| [Certificates/Codec](Transfer/Certificates/Codec.lean), [Calibration](Transfer/Certificates/Calibration.lean), [Evidence](Transfer/Certificates/Evidence.lean), [Bundle](Transfer/Certificates/Bundle.lean) | Canonical full intent/metadata subjects, optional exact rational calibration, actual subject-and-proof entry hashes and one immutable seven-entry bundle/root. Hard/naturality/final verification requires the same five/six/seven-entry prefix. A failed earlier prefix rejects later checking; raw root commitment alone certifies no gate. |
| [Certificates/Native](Transfer/Certificates/Native.lean), [Projection](Transfer/Certificates/Projection.lean) | Instantiate the declared statement with the existing original-observation binding or exact retained projection record/certificate, including its chosen metric functions and original cochain input. Final projection meaning requires rational realization of the actual calibration. The preferred `boundConfig` checks the actual record's database root and all seven leaf digests, deriving `DatabaseBound` from acceptance. The native CRS reference and exact approved implementation selection below add bounded execution/security reductions. Secure primitive instantiation and complete circuit/semantic refinement remain explicit. |
| [Certificates/SampledMCA](Transfer/Certificates/SampledMCA.lean) | The retained intent fixes the canonical pair before one uniform field draw. The verifier checks a strict-radius scalar RS polynomial and the original packet. The far-acceptance bound uses the fixed line's MCA bad fraction. Runtime challenge generation and session persistence remain open. |
| `Transfer/Signing`, `Transfer/Issuance`, `Transfer/Authorization` | Reuse the complete subject, packet codec, existing key map/history and release carrier. Construct owner-domain byte checks and exact authorized query projection; the bounded fixed-policy theorem excludes queried-unauthorized targets and leaves four same-PMF errors. Concrete wire/key/oracle refinement remains separate. |
| `Transfer/PathSignature` | Partial finite-byte decoding and a supplied path realization retain the original credential opening, admissible path and rotation. The existing proof backend executes on credential/full-signing inputs and actual `ownerSignature` bytes. Statement reflection and witness encoding remain supplied; existence establishes no knowledge or unforgeability. |
| [Transfer/PathSignature/Codec](Transfer/PathSignature/Codec.lean) | Concrete byte-key/full-message framing, canonical parser, roundtrip and injectivity. `canonical_input_subject_eq` discharges the outer encoding premise; typed owner-packet, HCP ciphertext and private-witness codecs remain separate. |
| [PathSignature/NativeRelation](Transfer/PathSignature/NativeRelation.lean), [NativeProgram](Transfer/PathSignature/NativeProgram.lean) | Canonical bounded private matrices/message/openings/salt, public instance/program bytes and actual native checker. Existing typed Helfer equivalence and full native ciphertext transport apply; this is separate from the generic fingerprint/path-to-isometric-rotation adapter. Original bound-observation artifact/lifecycle joins remain explicit. |
| [PathSignature/CRS](Transfer/PathSignature/CRS.lean), [NativeSecurity](Transfer/PathSignature/NativeSecurity.lean) | A bounded response-dependent signing interpreter generates actual real/simulated query logs from supplied CRS algorithms. The event-specific `WinningHybrid` premise concerns the executable Boolean forgery test, not statistical closeness for all transcript sets. Native extraction yields original coefficients or snapshot/ciphertext collisions; the five-term bound applies when canonical full target-ciphertext bytes are actually supplied to the adversary. Primitive implementation, PPT/negligibility and richer-view hardness remain separate. |
| [Certificates/Profile](Transfer/Certificates/Profile.lean), [PathSignature/Registered](Transfer/PathSignature/Registered.lean), [NativeRegistered](Transfer/PathSignature/NativeRegistered.lean) | Existing quorum approval binds exact descriptor/program/key/CRS bytes and original metadata/scope/epoch. The preferred native adapter also checks the exact expected program and derives the key from the existing owner credential, actual context snapshot root and ciphertext digest. Wrong code, inapplicability or parsing failure rejects; honest completeness retains actual setup agreement and primitive `Correct`. The original-context and sampled application adapters below construct the conditional joins; approval proves neither finality nor secure setup generation. |
| [PathSignature/NativeContext](Transfer/PathSignature/NativeContext.lean), [NativeApplication](Transfer/PathSignature/NativeApplication.lean) | Actual source credential, target snapshot/sample/hash and parsed-setup equations derive the native key, real-reference verification and original ciphertext view. The application selects the primitive and completes the actual generated target through the canonical signing-message and signer-key guards, retaining original packet checks and supplied payload proof. Fresh accepted completion implies a CRS win on the same PMF. The preferred `nativeSource_application_bound` consumes actual credential/snapshot/sample/hash and setup equations, deriving the selected owner-key and released-ciphertext equalities together with the five-term bound; `errorBudget` is that event sum, not an estimate. This is not a compiler for arbitrary packet adversaries or a bound on all accepted/accepted-invalid transfers; other released data belongs in auxiliary input. |
| [PathSignature/NativeSampler](Transfer/PathSignature/NativeSampler.lean) | Uniform finite seeds have cardinality `(2K+1)^(2mn+n+m+1) * 256^ell`, injective decoding and bounded witness support. A fixed cryptographic-tape PMF is independent of the seed, with both marginals retained. Neither seed cardinality nor uniformity proves public-hash uniformity, hardness or confidentiality. |
| [PathSignature/NativeRecovery](Transfer/PathSignature/NativeRecovery.lean), [NativeSignSampler](Transfer/PathSignature/NativeSignSampler.lean) | Original full-seed scalar public recovery has exact probability `7/9` for any credential salt length; a known zero message can reveal a reused scalar operator. The separate fresh-sign candidate has equal one-use ciphertext-byte laws, with identity and dense Hadamard instances. It is not the default storage privacy profile; operator hashes and the rest of the public view remain outside that law. |
| [NativeSignSampler/CheckedRecovery](Transfer/PathSignature/NativeSignSampler/CheckedRecovery.lean), [NativeSignSampler/Reuse](Transfer/PathSignature/NativeSignSampler/Reuse.lean) | Paper 1's checked fresh-sign decoder accepts exactly the generated byte language at the declared public profile. Canonical ciphertexts under a reused sign key reveal their plaintext XOR, and one known message recovers the sign key and the other plaintext. Each valid sign key gives a compatible decryption. |
| [PathSignature/NativeSignPrivacy](Transfer/PathSignature/NativeSignPrivacy.lean) | Under uniform message and independent fresh key, the actual ciphertext-only joint law factors. Every complete-message decoder succeeds with exactly `2^-n`, also with a deterministic digest or independently sampled fixed tape. For positive `d`, every partial integer-coefficient extractor succeeds with probability at most `2^-n`. This is not the full-view CRS recovery event. |
| [PathSignature/NativeOperatorGuessing](Transfer/PathSignature/NativeOperatorGuessing.lean) | Actual-byte parsing and public transpose/parity arithmetic recover the masked signs. The correct plaintext guess passes the raw operator-hash test; a wrong accepted guess supplies distinct canonical matrix bytes with equal hashes. No timed CPA game or hiding-commitment implementation is claimed. |
| [NativeCommittedRandomOracle/Indistinguishability](Transfer/PathSignature/NativeCommittedRandomOracle/Indistinguishability.lean) | A fair fixed-pair challenge bit has ideal guessing probability `1/2`. In the one-use nonce-bearing instance and ciphertext view, `Q` adaptive postrelease byte-oracle queries give a guessing bound of `1/2+(Q+2)/256^32`. |
| [PathSignature/NativeNoiseRefresh](Transfer/PathSignature/NativeNoiseRefresh.lean) | Actual canonical-byte coexact correction produces the desired target opening after transport. Ordinary transport retains the original opening and generally does not sample the fresh-sign target law. Key freshness, public-token safety and one-use enforcement remain separate. |
| [PathSignature/NativeCircuit](Transfer/PathSignature/NativeCircuit.lean), [NativeCircuitBounds](Transfer/PathSignature/NativeCircuitBounds.lean), [NativeCircuitRanges](Transfer/PathSignature/NativeCircuitRanges.lean) | Paper 1's finite-field refinement gives an explicit honest assignment and a unique bounded integer lift for each satisfying field assignment under the modulus bounds. The result supplies the arithmetic component for Paper 2's native proof relation. Credential, salt, nonce, canonical byte and hash constraints remain open. |
| [Storage/Retrieval](Storage/Retrieval.lean) | Optional native Hodge query/answer and same-answer CVP laws, local content-address verification and original HCP recovery, fixed-bucket uniform-read privacy, and a conditional joint-query obstruction. See the [storage leaf map](Storage/README.md#harmonic-lattice-recovery-and-optional-query-evaluation) for separate hypotheses. |
| [Storage/Retrieval/Coupled](Storage/Retrieval/Coupled.lean) | Optional concrete codec join for original bound coupled samples, actual isometric rotation and scoped private delivery. Hash-checked recovery gives original coefficients or a byte collision under the existing directory and availability hypotheses. |
| [Storage/Retrieval/Native](Storage/Retrieval/Native.lean) | Exact rational held-token recovery from canonical native ciphertext bytes and hash lookup, retaining original observations. Its generic directory naming/availability premises are separate; `NativeAnchored` derives the view and naming from an actual target seal. |
| [Storage/CiphertextManifest](Storage/CiphertextManifest.lean), [Storage/NativeManifest](Storage/NativeManifest.lean), [Storage/Retrieval/NativeAnchored](Storage/Retrieval/NativeAnchored.lean) | One canonical raw two-slot seal for the original exact artifact and selected full-ciphertext bytes. Raw naming does not establish ciphertext validity. The separate `BindsOriginal` certificate supplies the original observation/context binding; projection and the same `TransitionAnchor` give native message/history association. Availability, canonical issued token and authentication remain explicit. |
| [Transfer/Native](Transfer/Native.lean) | Connects the actual checked owned packet and its computed two-slot history anchor to native recovery on that same manifest. The native certificate and canonical sample-byte equation remain explicit; no relation identifies harmonic coefficients with catalogue amounts or action semantics. |

`Protocol.Core` is the focused review entry point. `Protocol.Ledger` is the
broader compatibility aggregate. Its legacy `Chain` import remains for
compatibility; the new leaf modules do not use spectral validator identities,
cumulative-gap fork choice or raw edge sums as ledger semantics.

The selected design target combines exact harmonic recovery, fresh geometry
per public encrypted object and persistent private master-key management.
Wallet-at-rest and reused-geometry roles remain separate. The [nonce-bearing operator construction](Storage/OperatorCommitment.lean)
and [V2 witness/program/instance](Transfer/PathSignature/NativeCommitted.lean)
now reuse the original snapshot and bounded witness. The
[context adapter](Transfer/PathSignature/NativeCommittedContext.lean) executes
the approved V2 program at the original owner checker. The
[finite public-instance experiment](Transfer/PathSignature/NativeCommittedPrivacy.lean)
reduces recovery above `2^-n` to an explicit operator-commitment distinguishing
test. Bounding that test and accounting for proof/storage transcripts are the
next privacy endpoints.

The broad `Protocol` facade also checks the finite
[signed-axis sampler](../HCP/AxisSignedSampler.lean) and conditional
[fixed-key span attack](../HCP/NoiseSpanAttack.lean). Both analyze the native
HCP sample; neither proves confidentiality of a full storage or transfer view.

`Protocol.Ephemeral` is the separate recovery/rotation facade. The actual
message is a declared integer lattice coefficient vector; both target-key
decoding and retained-base-key inverse transport recover it. Its delivery
scope contains recipient and epoch labels plus identifiers derived from the
original source/target contexts. Scope equality alone authenticates no caller
and prevents no repeated valid request. Actual delivery, epoch/state binding
and lifecycle security remain supplied channel/policy obligations. The
[axis fixture](Ephemeral/Examples.lean) constructs the rotation and encoding
law without fabricating contexts, envelopes or authorization proofs.

Given a supplied path-to-`PresentedRotation` realization,
`PresentedRotation.pathFiberSystem` constructs the original `FiberSystem` on
full cochains, with harmonic-projection, harmonic-invariance and recovery laws.
`EphemeralRotation.ofPath` retains that same path's rotation; arbitrary older
carrier values need not satisfy this alignment. The
native join map (archived reference: `archive/documentation/docs/PROTOCOL_PARITY_QUEUE.md`)
keeps those conditional geometry results separate from credential setup,
finite decoding algorithms and message-bound knowledge security.

`Protocol.Storage.Retrieval` is separate from both focused cores and is
exported by the broader `Protocol.Storage` facade. Its native queries use
the original `HodgeNoise` fields; their public weighted answer is an actual
HCP encryption with aggregated exact/coexact openings. This preserves the
existing coefficient/CVP correspondence. Efficient selector privacy needs
a joint sampler/view argument; the uniform whole-bucket reference has exact
same-bucket privacy at linear download cost. These results select no public-key
HCP encryption or conventional/native signature combiner.

`Protocol.Transfer` selects one whole-resource transfer in the fixed current
snapshot and epoch. Catalog ownership, assets and positive amounts give its
inventory a value independent of cochain coordinates. It derives validity
from local resource checks and actual packet verification under signature and
trusted-interpretation proof contracts. Owner authorization covers a typed
pre-proof intent; the full packet determines evidence before the complete
block proposal is constructed. Its signed manifest root covers the original
exact artifact and separately named full-ciphertext bytes in two distinct
slots, separate from the six-stage projection manifest. Raw sealing admits
invalid inputs. The selected native and projection certificate profiles now
construct their intended byte predicates separately from exact-payload
acceptance. The projection profile parses the actual packet proof bytes as
one seven-entry bundle and requires every earlier check before its selected
level can pass. The raw transfer specification is noncomputable; the new finite
codecs and prefix checks do not establish a Rust refinement or proof-system
soundness.

## Exact endpoint and assumptions

A candidate contains one before-state, its resource flow and nonempty
nullifier list, the original cochain payload, a snapshot/interpretation, and a
`Consensus.ProposalRef`. Its successor is computed by subtracting available
consumed resources, adding produced resources, and recording the body's
nullifiers. Validity checks availability and equal consumed/produced asset
value, authorization, payload/snapshot acceptance, and the proposal's parent,
height, epoch, topology and snapshot context.

The resource, asset and nullifier types remain abstract. An application
supplies an additive valuation, ownership/authorization and the meaning of
resources. The current transition conserves value; fees must be among the
produced resources. Mint/burn policy is a separate extension.

The flow application and successor are noncomputable Lean specifications
using finite-map truncated subtraction. Their preservation proofs do not
provide an executable ledger; that implementation and its refinement remain
runtime work.

`Evidence.Transition.valid` derives candidate validity from the existing TCB
observation and an exact statement match. It does not store a second validity
proof. `RootBindings` uses relations indexed by the actual states, candidate,
payload and artifact. It keeps the cochain leaf digest distinct from the
snapshot, topology, cochain and evidence roots. Concrete encodings, hashes,
inclusion checks, proof/signature verification and nullifier derivation remain
explicit runtime/security obligations. No global hash injectivity is asserted.

`RootBindings.artifactIncluded` relates the candidate, the existing
`HashedCommittedCochain` public artifact, and its evidence root. It does not
take the full `ProofCarryingCommittedCochain` or bind serialized proof bytes,
proof-system identifiers, statements or verifier metadata into that root.
The selected owned profile separately computes its evidence root from the
actual full packet, including metadata, signature and proof bytes. Canonical
root encodings and cryptographic binding remain concrete-profile work.

`Storage.TransitionAnchor` additionally joins that candidate evidence to the
same full public artifact, sheaf interpretation and exact sealed manifest.
`Storage.ProjectionAnchor` authenticates the actual final prefix and requires
inclusion of its actual gate database. Their object-indexed inclusion
relations remain supplied authentication contracts; they do not implement a
wire format, hash function or public serialization of private proof data.

A concrete root scheme must also specify an acyclic dependency order for
canonical preimages, state roots, block digests and evidence. The computed
successor contains the proposal's block digest as its tip and retains the
proposal's cochain and evidence roots. Hashing the complete proposal, including
the after-state root, into that same block digest can therefore create a
self-dependency. A profile must state exactly which fields each digest covers
and how the complete signed proposal binds the remaining coordinates. The
legacy Rust block-header hash does not instantiate this new state/proposal
profile. The abstract relations here do not supply such an encoding.

`CertifiedTransition` joins quorum support to that same proposal. The
Vertra modules above supply admission, authenticated observations, lock
rules, agreement and conditional round progress. General liveness and
independent operational assurance remain open.

## Validation

From `lean/`:

```sh
lake build Protocol
lake build Protocol.Core
lake build Protocol.Ledger.Examples Protocol.Ledger.EvidenceExamples
```

The examples are separate from the production aggregate and explicitly checked
by CI. For the theorem-dependency check, save this as a scratch Lean file and
run `lake env lean <file.lean>` from `lean/`:

```lean
import Protocol.Core
import Protocol.Ledger.EvidenceExamples

#print axioms HomotopicalEncryption.Protocol.Ledger.ResourceFlow.value_apply
#print axioms HomotopicalEncryption.Protocol.Ledger.Candidate.not_valid_replay
#print axioms HomotopicalEncryption.Protocol.Ledger.AcceptedUpdate.deterministic
#print axioms HomotopicalEncryption.Protocol.Ledger.Execution.value_preserved
#print axioms HomotopicalEncryption.Protocol.Ledger.Execution.spent_monotone
#print axioms HomotopicalEncryption.Protocol.Evidence.Transition.valid
#print axioms HomotopicalEncryption.Protocol.Evidence.Transition.toAcceptedUpdate
#print axioms HomotopicalEncryption.Protocol.Ledger.CertifiedTransition.toAcceptedUpdate
#print axioms HomotopicalEncryption.Protocol.Ledger.EvidenceExamples.certified_positive_value
#print axioms HomotopicalEncryption.Protocol.Ledger.EvidenceExamples.valid_other_block_old_envelope_rejected
#print axioms HomotopicalEncryption.Protocol.Ledger.EvidenceExamples.valid_other_block_old_quorum_rejected
#print axioms HomotopicalEncryption.Protocol.Ledger.SnapshotModel.ofSheaf_accepts_decoded_isOneCocycle
```

The release record (archived reference: `archive/documentation/PUBLIC_REVIEW.md`) distinguishes completed checks
from reproducible commands and records the actual axiom report. Even an
endpoint using only standard Lean logical axioms retains its explicit
profile and verification hypotheses.

The Paper 2 scope (archived reference: `archive/documentation/papers/paper2/SCOPE.md`) and
protocol parity queue (archived reference: `archive/documentation/docs/PROTOCOL_PARITY_QUEUE.md`) distinguish this
bounded kernel from the remaining protocol and implementation work.
