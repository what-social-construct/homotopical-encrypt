# Vertra two-phase consensus

Four unit-weight validators check two authorized spends of the same
seven-unit resource. Three distinct validators form a quorum. The
[scheduled run](check.py) audits one height under a fixed sequence of
faults. The [live run](live.py) launches independent local peers at two
successive heights. The [routed run](routed.py) adds a separately signed
spectral reading, individually provisioned stations, two approved relay
queues and recovery after the issuer goes offline.
See [Paper 2](../../papers/paper2/README.md).

Run from the repository root with Rust, Lean and Python 3.9 or newer. The
peer and mirror tests use IPv4 loopback. The live, routed, continuation
and recovery runs also need OpenSSL, as does the three-reader comparison.

```sh
sh scripts/check_vertra_consensus.sh
sh scripts/check_vertra_consensus.sh --live
sh scripts/check_vertra_consensus.sh --routed
sh scripts/check_vertra_consensus.sh --follow
sh scripts/check_vertra_consensus.sh --rejoin
# Each of the above accepts a setup directory as its last argument.
sh scripts/check_vertra_consensus.sh --live /path/to/development-setup
```

The runner builds the tools, generates a local Groth16 setup unless given
`params.bin` and `vk.bin` in the setup directory, and removes the temporary
run directory on exit. The live command first runs the peer and object
tests. A [separate weighted test](../vertra-validator/README.md) exercises
the 2, 2, 1, 1 roster and the three possible judgments.

## After a silent proposer

Run either version of the [same peer exercise](test_cluster.py). Use new
paths for the reports. Omit `VERTRA_OBSERVATIONS` for disposable runs.

```sh
VERTRA_OBSERVATIONS=output/vertra/round sh scripts/check_vertra_consensus.sh --entry
VERTRA_OBSERVATIONS=output/vertra/payment sh scripts/check_vertra_consensus.sh --entry --funded
```

The quick version uses preapproved targets and the Rust signer. The
[funded version](funded_entry.py) starts with Alice's seven units,
two fresh owner proofs, a signed reading of 100 and four Lean admissions.
It accepts an optional development setup directory after `--funded`.

In both runs, peer 0 holds a round-0 lock on slot 1. Only peer 1 has
the newer certificate for slot 2 from round 2. Peer 2 is unlocked.
Proposer 3 stays offline in round 3. After a five-second timeout, peer
0 waits 1,500 ms from its own entry to round 4. Peer 1 sends its
certificate first. The harness reopens the remaining links and checks
that peer 0 justified its change of vote with those exact bytes. The
three peers decide slot 2. In the funded run, the harness closes round 3
on the returning signer before starting its peer. Otherwise it could
still propose in that round before the first retransmission arrives.
Validator 3 checks the relayed decision without a new vote and commits the same
payment as the others. The signer and guard keep their original paths
from admission through voting. A fresh reader replays the export from
genesis.

The [journal capture](entry_journal.py) uses eight preparatory shares
and six final shares from the decision certificates. It reconstructs
the scope from the roster and both targets. A [Lean reader](Journal.lean)
loads the public registry against the independent committee pin, checks
each signature and replays the four journals. It compares saved locks
with the entry observations and the final precommits. Two damaged
copies remove the switch proof or replace it with a genuine certificate
from round 4, too late to authorize that vote. Both must fail. This
audit covers the observed votes. Exclusive key custody and complete
reporting of reservations remain assumptions.

The [observer](entry.py) reads only the three deciding processes.
`entry.json` records the committee and scope. To repeat the comparison
with the same one-millisecond clock assumption, use the committee from
the report. The funded run also writes `funded.json` with the restored
checkpoint, history and state roots, resource IDs and balances.
`journal.json` summarizes the separate replay of the signed votes.
The temporary journal inputs are removed after checking.

```sh
run=output/vertra/payment
pin=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["committee"])' "$run/entry.json")
python3 -B runtime/vertra-consensus/entry.py "$run" "$pin" 1 4 2 --clock-error-ms 1
```

The [entry theorem](../../lean/Protocol/Consensus/RoundEntry.lean) uses one
clock. Assume monotonic timers run at its rate. Let `S` bound initial entry
skew and `R` bound the overrun beyond the missed turn's timeout `W`.
The next skew is at most `J = S + R`. Allow `A` for preparing and applying
one summary, `D` for delivery through authenticated receipt and `P` for
each local voting stage. The proposer needs `G >= J + A + D` for evidence
and the successor timeout must satisfy `T > J + G + 4P + 3D`. The test
uses `T = W`. Its conditional deadline starts at the first entry to the
missed turn and includes `W` once.

`missed_proposer` identifies the scheduled proposer whose offer the three
did not observe. The logs cannot establish why. The observer checks that
each advertised summary was applied by the cutoff and that the proposal
uses a newest eligible certificate. The report distinguishes a finish
wholly within the deadline from an interval overlapping it. If the
individual votes cannot all be timed, or the margins are insufficient,
`deadline_ns` is null and `incomplete` explains why. A verified relayed
decision can still settle. The logs are unsigned diagnostics. The
checkpoint reader never trusts them.

## Catching up after two missed turns

```sh
VERTRA_OBSERVATIONS=output/vertra/jump sh scripts/check_vertra_consensus.sh --catchup
VERTRA_OBSERVATIONS=output/vertra/restart sh scripts/check_vertra_consensus.sh --catchup --funded
```

Use new directories. Both schedules start with the same two locks as
the single-miss test. Peer 0 stops in round 3. Peers 1 and 2 wait four
seconds each in rounds 3 and 4 while proposers 3 and 0 are absent.
Peer 0 reopens round 3 and hears from peer 1. Even repeated reports
from that signer cannot advance it. Peer 2's report lets it enter round
5. Proposer 1 uses the round-2 prevote quorum for slot 2. That quorum
authorizes the switch at peer 0.

The [harness](test_cluster.py) drops peer 0's outbound traffic and stops
it after the new precommit. It removes the replaceable certificate cache,
leaving the signer, guard, lock and switch evidence in place. On restart
the peer must release the identical precommit. After the three decide,
the harness closes through round 4 on signer 3 and brings it back to
check the relayed decision without casting a vote.

The [observer](catchup.py) compares process-local event sequences, matched
frames and share digests. Rerun it with the independently known committee
pin as `python3 -B runtime/vertra-consensus/catchup.py RUN_DIR COMMITTEE_PIN`.
The output in `catchup.json` has seven voting events and six distinct
ballots in round 5. It sets no deadline across restarts. The
[Lean bound](../../lean/Protocol/Consensus/RoundCatchup.lean) assumes
bounded processing, timers and delivery along paths to a common turn.
It leaves open how long it takes to obtain those conditions.

With `--funded`, a final setup directory is optional. The journal
reader compares each observed ballot digest with its signed share,
checks locks before and after the restart and verifies all 14 distinct
ballots, including the eight preparatory shares. Both missed rounds
must be empty. Expect `journal.json` and `funded.json` to agree with
the observed committee, scope and round. All four stores and an
independent restore must leave Carol's output 2 live.

## Reopening after a partition

```sh
VERTRA_OBSERVATIONS=output/vertra/reopen sh scripts/check_vertra_consensus.sh --heal
VERTRA_OBSERVATIONS=output/vertra/funded-reopen sh scripts/check_vertra_consensus.sh --heal --funded
```

Use a fresh observation directory. The quick run starts with two
preapproved targets. The funded run checks both spends and the signed
reading, then checks four journals and independently restores Carol's
seven units. It accepts an optional setup directory after `--funded`.

Isolate peer 0 in round 3 while peers 1 and 2 time out twice. Stop all
three before any vote in round 5. Stagger their restarts in rounds
3, 5 and 5. Delay the two signed reports to peer 0 by 110 and 120 ms.
The final gather lasts 2.5 seconds and the timeout is 10 seconds.
The second distinct report enables the jump. Peer 1 must still justify
slot 2 with its round-2 certificate. Peer 3 returns after the three
decide and checks the relay without voting.

Rerun the [observer](heal.py) with the independent committee pin and
the same error allowances as the test.

```sh
python3 -B runtime/vertra-consensus/heal.py RUN_DIR COMMITTEE_PIN --clock-error-ms 1 --timer-drift-ms 2
```

In `heal.json`, the clock starts with the earliest of the final three
reopenings and ends at their last vote decision. The [entry bound](../../lean/Protocol/Consensus/RoundHeal.lean)
adds the restart spread, wait for the reports, verified delivery and
local advance. The wait includes time with the link still closed.
The observer checks the gather and timeout margins with the supplied
error allowances. A missing deadline means the sampled bounds do
not suffice. The calculation assumes complete honest logs, fresh
signer slots, no higher report through entry and no intermediate
future report at peer 0 through the report deadline. It supplies no
bound on downtime or the fourth peer's return.

## Catching up from three different rounds

```sh
VERTRA_OBSERVATIONS=output/vertra/two-jumps sh scripts/check_vertra_consensus.sh --stair
VERTRA_OBSERVATIONS=output/vertra/funded-jumps sh scripts/check_vertra_consensus.sh --stair --funded
```

Use a new directory. The funded command also accepts an existing setup
directory after `--funded`. Both commands start from the same two locks
as the [single jump](#reopening-after-a-partition). The difference is the
order in which the reports can arrive.

| What peer 0 receives | Its round after processing | What is still required |
|---|---:|---|
| Peer 2 reports round 5 | 3 | One sender cannot advance it. The harness now closes this link. |
| Peer 1 reports round 4 | 4 | Keep peer 2's report. The round-2 certificate for slot 2 enters the local pool. The lock stays on slot 1. |
| Peer 1 times out and reports round 5 | 5 | The same retained report and the newer one allow the second jump. The signed change of vote still requires the earlier certificate. |

Peer 0 would propose in round 4. It waits 9 seconds, giving peer 1
time to expire its 6-second timer and enter round 5. Peer 1 then
gathers for 2.5 seconds. Peer 2 keeps its original 15-second timer.
Before reopening peer 2's link, the test reads peer 0's guarded state,
checks its old lock and verifies that it has not reserved a switch.
Peer 3 checks the decision on return.

To reproduce `stair.json` from an observation directory, supply the
independently approved committee and error allowances.

```sh
python3 -B runtime/vertra-consensus/stair.py RUN_DIR COMMITTEE_PIN --clock-error-ms 1 --timer-drift-ms 2
```

The [observer](stair.py) matches the frame retained across both jumps.
`total_elapsed_ns` begins with the first final reopening. `elapsed_ns`
starts when peer 1 enters round 5. Both end at the third vote decision.
The [proof](../../lean/Protocol/Consensus/RoundStair.lean) needs the
specified message order, fresh slots, timer bounds, reliable evidence
and bounded service. If an inequality fails the corresponding deadline
is absent. The observer cannot authenticate the logs or calibrate clocks.

## One timer policy

```sh
VERTRA_OBSERVATIONS=output/vertra/shared sh scripts/check_vertra_consensus.sh --shared
python3 -B runtime/vertra-consensus/shared.py output/vertra/shared 1111111111111111111111111111111111111111111111111111111111111111 --clock-error-ms 1 --timer-drift-ms 2
```

The quick [paired exercise](test_cluster.py) uses fresh signing keys,
preapproved targets and the same synthetic committee label. For admitted
spends, use a fresh observation directory and an optional development setup.

```sh
VERTRA_OBSERVATIONS=output/vertra/paid sh scripts/check_vertra_consensus.sh --shared --funded
python3 -B runtime/vertra-consensus/shared.py output/vertra/paid "$FIRST_PIN" \
  --expired-committee "$SECOND_PIN" --clock-error-ms 1 --timer-drift-ms 2
```

Supply the two independently enrolled committee pins in launch order.
The [funded runner](funded_entry.py) uses the same development verifier
and fresh keys, guards, admission and stores for each case. Each starts
with peers 0, 1 and 2 ready for rounds 3, 4 and 5. Peer 0 is locked on
slot 1 from round 0. Peer 1 is locked on slot 2 from round 2. Peer 2
has the verified round-2 certificate and no lock. All peers use a 9 s
timeout and 3.5 s gather. No driver advances a live signer's clock.

* In `feasible/`, peer 1 starts first. Peers 2 and 0 start later. The
  first report from 2 counts in both jumps by 0. The remaining time
  on 2's original alarm must cover the proposal and both voting phases.
* In `expired/`, peer 2 starts first. Its alarm fires before peer 1
  can propose in round 5. Only two voters remain for that turn. To
  exercise recovery, the harness also withholds the late proposal from
  0. Peer 0 times out, giving 1 a second report for round 6. Both
  can then use 2's buffered proposal. Peer 3 returns after the decision.

The [observer](shared.py) recomputes `shared.json` from both sets of
events. It reports the sufficient deadline, the smallest remaining
interval at peer 2 and the expiry test separately. Failure to establish
a sufficient deadline leaves the result unassessed. Only the stricter
[expiry argument](../../lean/Protocol/Consensus/RoundShared.lean)
rules out a decision by those three voters in round 5.

[Round-six recovery](../../lean/Protocol/Consensus/RoundBuffered.lean)
starts at peer 2's entry into six. Its backed offer and prevote must
reach both other peers while they are still in five. The observer
checks the retained report from 2 and the distinct report from 0 at
peer 1. Its two reset margins measure whether 1 can still jump and 2
can still vote. Each renewed timer is bounded from the preceding offer,
since the reset can precede the recorded vote. The report compares the
last active decision with deadlines from both peer 2's entries.
A busy host can leave the deadline unassessed even if the peers decide.
Use the observations to diagnose the missing margin and use fresh
rosters for a new run. A timing report never authorizes a vote.

Both commands run [Lean journal replay](Journal.lean) for each roster.
The expired case recovers the exact round-5 prevote by retrying the same
reservation before the signer advances. Its digest must match the
emission and the vote counts once. The two `journal.json` files report
14 and 15 distinct ballots. With `--funded`, each replay also checks
the enrolled registry against its own pin. Each `funded.json` records
an independent restore from genesis. The reader gets a public registry
copy. The signer verifies its guard in place before and after replay,
since moving the guard would change its authenticated path. Compare
the live output, spent set, balance and state root across rosters. Their histories and checkpoint
pins must differ. The paired `shared.json` requires both timing windows
in each case to hold.

## Following a recovered payment

Use a new directory to keep the public observations. A final argument
can name an existing development setup. The [driver](follow.py) uses
the [routed stations](routed.py) and the expired launch order from the
[shared timer test](#one-timer-policy). Run it on loopback.

```sh
VERTRA_OBSERVATIONS=output/vertra/follow sh scripts/check_vertra_consensus.sh --follow
python3 -B runtime/vertra-consensus/follow_report.py output/vertra/follow \
  "$COMMITTEE" "$FIRST_CHECKPOINT" "$SECOND_CHECKPOINT"
```

Supply the committee and both checkpoint pins from enrollment and
the accepted payments in order. The [report checker](follow_report.py)
recomputes each station summary from the event logs, preflights and
receipts. It checks the two delivery records, journal counts, timing
bounds, replay witnesses and reader result. Its output should match
`follow.json`. These reports describe a local run. Payment verification
requires the signed evidence and ledger checks.

1. Each station first obtains the public inputs and checks both spends.
   A [local launcher](follow_station.py) holds the station lock after
   admission and waits before starting the peer clock. At height one,
   peer 1 casts the only round-five prevote. Peers 0, 1 and 2 decide
   slot two in six. Peer 3 checks the relayed decision. Lean replays
   the 15 ballots and checks the lock change. A reader independently
   restores Carol's seven units before she prepares her payment.
2. At height two, the backup delivers to all four stations while the
   issuer and primary are offline. The [replay check](stale.py) runs
   after all admissions and before any live peer starts. It reconstructs
   two old reports and a voted frame, verifies their signatures and
   matches their digests to the original events. A temporary peer using
   station 0's actual targets calls `Peer.receive` directly. It rejects
   all three and a fresh envelope carrying the old vote, accepts two
   current heartbeats and stays at round zero. No TCP reader or timer
   runs in this check. The node files and all four guards stay unchanged.
3. Start peers 1, 2 and 3. They decide slot one in round one before
   peer 0 starts. Here the initial proposer already has the payment.
   In the ordinary [routed run](#routed-run) its submission arrives late.
   The same enrolled validators and guard directories span both heights.
4. The [reader](routed_recovery.py) checks that its original first
   checkpoint, voting evidence and local authorization are still in
   place. After provider loss and the [allowance tests](#a-fixed-allowance-for-the-routed-reader),
   disconnect both mirrors. Compare the exact-limit extension with a
   new restore from genesis. Both must yield the same history, state,
   two certificate pairs and cell, with only Bob's output 3 live.

A [separate TCP regression](test_stale_transport.py) uses real signing
keys and synthetic targets. Peer 3 restarts in round zero at height
two. One current sender reports four. Old round-five frames and a
repeat from that sender leave the guard unchanged. A current heartbeat
confirms the receiver processed the queue. A second current sender
reports two. The peer jumps to two and reopens there without voting.
This isolates the [one-sender case](../../lean/Protocol/Consensus/HeightIsolation.lean)
from the station's admission and ledger work.

## Restarting before the first vote

Run the [funded restart exercise](rejoin.py) with a new observation
directory. As with `--follow`, an optional last argument can point to a
development setup. Supply the enrollment pin and the two accepted
checkpoint pins in order to check the saved reports.

```sh
VERTRA_OBSERVATIONS=output/vertra/rejoin sh scripts/check_vertra_consensus.sh --rejoin
python3 -B runtime/vertra-consensus/rejoin_report.py output/vertra/rejoin \
  "$COMMITTEE" "$FIRST_CHECKPOINT" "$SECOND_CHECKPOINT"
```

The [controller](restart_station.py) waits for all four stations to
admit the second payment, then kills its own station 3 process before
it can start a voting peer. A new process takes the same station lock
and rechecks the signed inbox. The backup repeats the delivery while
the issuer and primary remain offline. Both submissions must match
byte for byte. The second attempt appends to the original retry log.
The public roster and targets may be rewritten with identical bytes.
Check that the inbox, committed guard, signer image, history pointer and
parent evidence keep their original file identities and contents.

Peer 3 starts with a 25-second timeout. Peer 2 starts with eight
seconds. Its timeout supplies the first round-one report. The controller
sends three verified height-one frames over TCP to peer 3 and waits for
an exact periodic retry from 2. It then starts peer 1 with three seconds.
The first signed heartbeat from 1 is in round zero. Its next report in
one completes the pair. The initial proposer stays isolated until the
other three decide. The controller never sets the receiving peer's
cursor. The different timers arrange a particular arrival order.

| Evidence | What to check |
|---|---|
| `restart.json` and `delivery-2.json` | Two station processes, one payment and two charged backup attempts for station 3. The second admission matches the receipt. |
| `stale.json` and `v3/events-2.jsonl` | Match the three discarded frame digests to the verified first-height sends. A wrong prefix authenticates no sender. Only two distinct current reports count. |
| `reservations.json` | Compare the six emitted share digests with the certificate members. Stations 1 and 2 are uninterrupted controls on the same targets as 3. All three retain the same round-one lock. |
| `recovery-2.json` and `rejoin.json` | Check both offline readers, the two certificate pairs and the final tip against the three pins. The [report checker](rejoin_report.py) reconstructs the [peer sequence](rejoin_trace.py) from the logs. |

Only the restarted peer samples rejections and repeat reports, with a
combined cap of 16 events on measured loopback links. Timing records
are local observations. The live check uses the original signer stores
and the ledger independently. [RoundRejoin](../../lean/Protocol/Consensus/RoundRejoin.lean)
assumes the same committed image and guard, accurate decoding, verified
current reports and no intervening vote, decision or alarm.

## Full replay at successive heights

```sh
sh scripts/check_vertra_consensus.sh --history 4 history.json
```

Use a positive count, a new report file in an existing directory and,
optionally, a final development setup directory. The [runner](history.py)
isolates replay from networking. Four guarded signers use round 0 and
all four shares in each certificate. Each height has two new owner
proofs and one signed reading. Alternating slots 2 and 1 gives live IDs
`0 → 2 → 3 → 6 → 7` through height four. The seven units alternate
between Carol and Bob. Each export must match all four stores.

After the writers exit, one Lean reader restores each prefix into a
different genesis store. It checks the complete result and published
history pointer against the original. `bytes` separates the history
bucket, checkpoint and all detached certificate pairs. `restore_ns`
times the restore command, including verification and publication.
Setup, proving, transport, reader startup and empty-store initialization
are outside that interval. Sizes and times for the four-share schedule
can differ from those for a three-voter decision.

## Continuing from a checked prefix

```sh
sh scripts/check_vertra_consensus.sh --continuation join.json
```

Give the [comparison](continuation.py) a new report path and optionally
a final development setup directory. Four signers certify `0 → 2 → 3`
in round 0 with the same signing sets as the full replay test. A fresh
replica restores both payments from genesis. Another restores the first
payment and runs `anchor`, which fully replays it. Retain the resulting
32-byte token outside the store, together with the independent committee
and checkpoint pins. It binds the committee, checkpoint and the ordered
detached certificate pairs. A digest from a mirror cannot establish that
the reader has already verified that history.

After probing the first mirror, the test stops it. The second supplies
the target checkpoint, its full ordered index, a bucket containing the
new archive and only the new pair of certificates. With both mirrors
offline, `restore-suffix` rechecks the local prefix against the retained
record, requires a strict extension and verifies the new payment at
height 2. It must reproduce the entire target checkpoint before publication.
A new process then runs ordinary `status` from genesis. Compare the roots,
live ID 3 and spent IDs 0 and 2 across all paths. Each refused join
must preserve the old active pointer and certificate bytes.

The report separates `anchor_ns`, `transfer.fetch_ns`, both `restore_ns`
intervals and the independent `full_status_ns`. Byte counts cover files,
excluding transport overhead. The original archives and certificates
must remain available locally. Without a trusted record, use full replay.
See the [host procedure](HOSTS.md) for individual commands.

## Recovering an interrupted publication

```sh
sh scripts/check_vertra_consensus.sh --recovery recovery.json
```

Supply a new report path and optionally a development setup directory.
Four writers certify `0 → 2 → 3 → 6` in a fixed committee. One reader
restores height 1. After a probe the first mirror stops. The remaining
mirror withholds the last certificate pair during the second download.
The retry must reuse a verified checkpoint whose remote copy is gone,
replace a damaged cached index and obtain the missing pair. Both mirrors
stop before the [publication test](recovery.py) begins.

| When the checker exits | Active height on restart | Required result from `recover-suffix` |
|---|---|---|
| After staging height 2 and before switching the pointer | 1 | Recheck the token and extension, then return `published`. |
| After switching to height 3 and before replying | 3 | Verify the token, replay from genesis and confirm the exact prior checkpoint. Return `already-active` without the download or another pointer change. |

On a separate copy of the checked first height, two checker processes
also issue the same request together. The report's `duplicate.replies`
must contain one `published` and one `already-active`.

The operator obtains a new local token after height 2. Reusing the old
token must fail in both branches. A late request for height 2 cannot
rewind height 3. The [host procedure](HOSTS.md#resolve-a-lost-suffix-acknowledgement)
gives the exact arguments and pin requirements. Only the test child
injects exits. The [proof](../../lean/Protocol/Storage/PublicStack/Recovery.lean)
counts atomic pointer changes for one fixed request with exclusive
access and surviving evidence. It does not establish power-loss durability.

## Comparing three recovery paths

```sh
VERTRA_OBSERVATIONS=output/vertra/first-vote sh scripts/check_vertra_consensus.sh --pieces pieces.json
```

Use a new report file in an existing directory. The observation directory
is optional and must also be new. Supply an existing setup directory
after the report if available. This [local comparison](piece_run.py)
runs the funded two-jump vote at height 1, audits its four journals
before advancing the signers, and continues the very same committee
through `0 → 2 → 3 → 6`. The last two payments use the fixed round-zero
schedule with all four shares. Only the first height tests progress.

| Reader | Starting point | Downloads and checks |
|---|---|---|
| `full` | Genesis | Complete height-3 export, including all three detached pairs. |
| `successive` | Checked height 1 | Restore height 2, issue a fresh local token and restore height 3. |
| `pieces` | The same checked height 1 | One ordered extension through height 3, including the intermediate payment and both new certificate pairs. |

Each reader starts with a distinct empty download cache. After four
different pieces have been saved, the test exits the first downloader,
stops its mirror and removes one cached piece's remote copy from the
surviving mirror. It damages a different cache entry. A fresh process
must finish, reusing the first piece and fetching a replacement for
the second. Both mirrors stop before the ledger checks.

The reader exits again after staging both new checkpoints. The
height-1 pointer and original quorum pair must be unchanged. A fresh
checker repeats the pinned request and publishes height 3. All three
readers must match every checkpoint, history root and quorum pair.
The test covers process exits on one host with an atomic pointer
replacement. Power-loss ordering remains an assumption.

`transfers.*.network_bytes` counts verified object payloads across both
processes where applicable. `payload_bytes` is the reassembled length.
`metadata_bytes` measures the serialized inventory separately. No count
includes TLS, framing, failed responses or the earlier cost of checking
height 1. See the [operator guide](HOSTS.md#resume-a-suffix-by-piece) for the standalone
[`pieces.py`](pieces.py) commands and the existing file limits.
The [cache accounting](../../lean/Protocol/Storage/PublicStack/Pieces.lean)
assumes exact verified contents. The independent checkpoint pins and
the reader's own prefix token still control ledger acceptance.

## Routed run

The [host guide](HOSTS.md) describes the individual commands. The fixture
uses eleven role homes on **one loopback host**. Each validator generates
its own signing key and enrollment proof. The issuer, source, two relays,
four validators, two mirrors and reader exchange only public provisioning
files. The four validator registries must yield the same committee pin.

### Signed readings and delivery

Install the [source's](observation.py) `observation.pub` in the validators',
issuer's and reader's `registry/` directories before enrollment. The key
is bound into the series profile, possession proofs and committee pin.
Keep `observation.seed` on the source host. The source signs the profile,
epoch, height, committee, previous checkpoint, cell digest, both proof
digests in slot order and tick count. Its output is the original
**283-byte binary `ticks` file** distributed with `cell`, `1.proof` and
`2.proof`. See the [signing procedure](HOSTS.md#authenticate-the-spectral-reading).

The V2 [publish command](dispatch.py) verifies the signed input set and
checks the [spectral judgment](../../lean/Axioms/SpectralV1.lean) **before**
creating a queue entry. Counts 100 through 400 pass. Counts 99 and 401
give `hold observation=Undetermined`. Other counts give
`reject observation=Invalid`. A hold or rejection stops publication.
The same two owner proofs can accompany a fresh signed reading before
the first submission. Once queued, all four references are fixed.

The [station](station.py) verifies the source signature on the fetched
pair and sends the intact signed file to Lean. The
[Lean verifier](../../lean/Protocol/Consensus/Observation.lean) checks the
exact context and each candidate's proof digest against the same packet.
Admission independently evaluates both owner proofs and recomputes the
judgment. Only `ready` starts a peer. Commit and cold replay verify the
original signed evidence for the chosen slot. The archived record includes
the other slot's proof digest. The source authenticates a supplied reading,
with no proof of how it was measured.

The issuer signs one expiring envelope per validator. The two approved
relays receive identical copies. The V2 command contacts them in parallel
and attempts all eight handoffs despite transport failures. A missing
acknowledgement gives a nonzero exit. An exact retry reuses the stored
envelope while valid. Each relay records up to four forwarding attempts
per recipient and payment before connecting. A renewal preserves the
references and attempt counts. Either authorized relay reaches the same
validator queue. The [Lean submission model](../../lean/Protocol/Routing/Submission.lean)
proves the bound on reservations and the stability of all four digests
under those checks. See [delivery and failover](../vertra-network/README.md#delivery-and-failover).

### A fixed allowance for the routed reader

After both payments the [recovery test](routed_recovery.py) takes the
issuer, source, relays and stations offline. The reader independently
replays payment 1, retaining the local token. Its extension cache starts
empty. The reader allows 11 KiB for the canonical inventory and lookup
reservations, with at most 1,024 bytes per piece. The first process
exits after saving four pieces. The first mirror stops, the survivor
loses one cached piece and a different cache entry is damaged.

A new process must reject even a one-byte increase to the allowance,
keep the good local copy and replace the damaged one within the original
limit. The survivor then receives the missing verified piece again.

Two fresh downloaders each exit just after reserving the first lookup,
before asking a mirror for bytes. With the inventory, distinct pieces
and one forfeiture funded exactly, the reader finishes with zero left.
One byte less must stop it before the final lookup. A retry cannot
contact a provider or change the account, prefix evidence or active
checkpoint. Neither attempt may leave a partial destination. See
`reservation_boundary` in `recovery-2.json` for the two accounts.

A separate empty cache receives the full two-height export from the
surviving mirror. After that mirror stops, both stores must reach
the same tip, retain both exact certificate pairs from station 0 and
open the same wallet cell. The checked extension uses the exact-limit
download after comparison with the repaired one. The other stations can use different
signing subsets for the same target.

`recovery-2.json` reports the first replay, resumed extension and full
download separately. `network_bytes` counts verified payload and
`metadata_bytes` counts one inventory per request. The [allowance](budget.py)
reserves a piece before the first GET across the mirror set. Failed or
interrupted lookups consume the reservation. A later replacement costs
another reservation. TLS, framing and rejected replies are outside these
counts. See the [operator procedure](HOSTS.md#resume-a-suffix-by-piece)
and [completion criterion](../../lean/Protocol/Storage/PublicStack/PieceBudget.lean).
The local counter must survive restart without rollback.

### Operator reports

To keep the observation files, name a **new** directory before running
the test. The runner normally removes them with the temporary homes.

```sh
VERTRA_OBSERVATIONS=output/vertra/run-1 sh scripts/check_vertra_consensus.sh --routed
```

The directory contains `summary-1.json`, `summary-2.json` and three
files per validator and height. The [preflight](preflight.py) checks
the key pair, public enrollment, endpoint assignments, signer state and
guard location. The event log and receipt describe that station's work.
The [comparison tool](measure.py) checks the committee, parent, candidate
scope and resulting checkpoint before matching frames. Keep these
observations private to the operators. They include addresses, key
fingerprints, process IDs and timing. They contain no signing keys or
owner witnesses. See [how to read the intervals](HOSTS.md#compare-the-observations).

After cold replay, `--routed` writes `delivery-1.json` and
`delivery-2.json` to the same directory. For all eight signed submissions
across the two heights, it compares the issuer's bytes with both relay
queues and the intended station's inbox. It checks the signed references
at issuance and the exact contents of each relay's attempt log, including
the deliberate retry to validator 1. The files record submission and
observation digests, attempt counts and pins. These local operator
observations confer no permission to forward an expired submission.

| Stage | What the test checks |
|---|---|
| Preparation | All four public configurations match. Validator keys are distinct. The test reports one shared device for signer and guard storage. |
| Reading | Direct Lean admission holds at 99 and rejects at 98 with the signer and guard untouched. Signed 100 uses the same owner proofs. Unsigned or altered records, a changed source key, a wrong height and an expired window fail. |
| Submission | The two queues match byte for byte. After the issuer leaves, the primary delivers to validator 1 and goes offline. The backup redelivers to the same inbox and reaches the remaining validators. |
| First payment | A missing cell holds validator 0 before signer initialization. One valid copy restores admission. A 2–2 split prevents a quorum until reconnection. Each station publishes the same checkpoint with ID 2 live. |
| Second payment | Carol checks the parent from a mirror. Validators 1–3 decide without proposer 0, who later retrieves the inputs and checks both relayed quorums. All four report ID 3 live and IDs 0 and 2 spent. |
| Restart | A station loses its receipt after publication. Checked replay reconstructs it and the peer reopens the decision. The active history, signing journal and guard must remain unchanged. |
| Recovery | [Two readers](#a-fixed-allowance-for-the-routed-reader) check the same payments offline. One starts at genesis. The other restarts midway through a budgeted extension. Both must open wallet bit 1. |

The [peer test](test_cluster.py) isolates partition, restart and catch-up
with synthetic targets and real signatures. One case interrupts a locked
precommit and reverses the order of incoming replies. Another heals a
partition while validator 0 retransmits an old slot-1 precommit. Its
retries leave validator 1's newer slot-2 lock intact. Validator 0 then
receives the round-1 slot-2 prevote quorum. It can precommit slot 2
directly, keeping both lock proofs. This path requires no changed
prevote. The [journal regression](#signer-recovery) covers that separate
case.

The full routed run adds 10–40 ms of asymmetric delay per active link, owner proofs,
storage and checkpoint checks. One observer times the interval from healing
to active decisions. Each peer measures its own process and round durations.
A peer that learns a decision without entering its round has no duration for
that round. These intervals do not establish the delivery and processing
bounds in the [favorable-round theorem](../../lean/Protocol/Consensus/RoundProgress.lean).
The [rotation theorem](../../lean/Protocol/Consensus/RoundOpportunity.lean)
shows how a highest lock holder can supply a compatible proposal if three
honest responders retain verified evidence, make no intervening precommit
and enter its turn with fresh slots. The [round-change result](../../lean/Protocol/Consensus/RoundChange.lean)
also identifies an eligible turn no later than `start + 3B + 3` when at
most `B` of the next `3B + 3` rounds contain a precommit reservation by
those responders and the range fits the wire format. This is a bound
on round numbers. Completion still depends on retained evidence and the
delivery, processing and expiry assumptions for the selected turn.

The guard and signer directories share a machine in this experiment.
Remote addresses need explicit opt-in. The submission and mirror connections
use pinned mutual TLS. Peer messages are signed and visible on the wire.
Each relay can see the destination, object digests and validity window.
The source key, issuer key and validator keys serve separate purposes.
The fixture establishes no timing or availability guarantee across hosts.

## Live run

The driver provisions the keys, sets a preferred proposal slot at each
height and controls connectivity. Each [peer](peer.py) chooses when to
advance, proposes when its ID equals `round % 4`, gathers votes and
retransmits its signed state. It uses a local monotonic timeout of two
seconds in this run. Per destination, a peer keeps one send in flight
and one replaceable pending update. When a send finishes, the newest
pending state goes out immediately if the link is still open.
Reports of later rounds from two distinct
validators can advance a lagging peer. A peer buffers verified proposals,
votes and quorum evidence for the immediately following round, at most
one record per sender and type. It uses those records only on entering
that round. A jump past it discards them. A decided peer relays both
certificates until stopped. The driver stops the peers before advancing
the signers.

In the [signed rotation test](test_peer.py), validator 0 has a round-0
lock on slot 1. Validator 1 holds a round-1 lock on slot 2. Starting in
round 2, three timeouts put validator 1 in charge of round 5. It can
restart, recover its own prevote certificate and justify slot 2 to the
other two participants. The test uses synthetic admitted targets with
the real series signer. No new precommit intervenes.

| Height | Exercise | Checked result |
|---|---|---|
| 1 | Split validators 0–1 from 2–3. Wait for round 1, restart peer 3 and heal the partition. | Neither half decides alone. Alice's ID 0 funds Carol's ID 2 through slot 2. |
| 2 | Corrupt one mirror's cell and remove the other copy. Restore one copy, repair the first mirror and start peers 1–3 without proposer 0. | Missing data holds signer 0 at height 1. The other three decide slot 1. Peer 0 catches up. Bob owns ID 3 and IDs 0 and 2 are spent. |

This run uses a legacy series registry without a source key. The owner
supplies two proofs for distinct signing inputs and one teaching wallet
cell, then goes offline. Two [object providers](../vertra-network/objects.py)
serve explicitly published bytes over mutually authenticated TLS. Each
client requests a known SHA-256 address and verifies the returned bytes.
After both payments, the driver takes all four stores and one provider
offline. A reader retrieves the bundles from the surviving provider,
replays from genesis or a checked prefix, and opens wallet bit 1. The run
also tests wrong-height certificates, rollback and damaged earlier evidence.

To compare runs, read each validator's `height`, `live`, `spent` and
`state` together. At height 2 the example produces

```text
height=2 live=3 spent=0,2 state=243a699f95650c1349d5cb4b3095e17aee2132c10afec746d3e9211e22c1c172
```

The [state digest](../../lean/Protocol/Transfer/Owned/BoundedProof.lean)
covers the resource marking, spent IDs, height, epoch, snapshot, topology
and cochain. It does not authenticate the path by which the payment arrived.
Compare the committee, history and checkpoint pins **within** a run. Fresh
keys and proofs change those pins. The round can differ even for valid
certificates on the same target.

### Running the live components separately

Use the following commands from `lean/` with `VERTRA_KEYS` and `VERTRA_ZK`
set to the built executables. [Vertra.lean](Vertra.lean) accepts one command
at a time or runs as a local `worker` for [validator.py](validator.py).
Each ledger operation reopens the registry and store. Provision each validator with
its own `NODE/seed`, store and separate empty guard directory. The registry
contains `vk.bin`, four public keys and their series enrollment proofs.
For the authenticated series profile, include `observation.pub` before
enrollment. The resulting pin differs from the legacy profile.
Use `enroll REGISTRY ID SEED` for each key and `pin REGISTRY` to inspect the
committee digest. Distribute the expected pin independently.

```sh
v=../runtime/vertra-consensus/Vertra.lean
lake env lean --run "$v" init "$store"
parent=genesis
height=1
lake env lean --run "$v" admit "$registry" "$committee_pin" "$store" "$parent" \
  "$inputs" "$node" "$guard" "$id"
lake env python3 -B ../runtime/vertra-consensus/peer.py \
  "$node" "$guard" "$registry" "$committee_pin" "$id" "$height" "$ports" \
  --slot 2 --timeout 2
```

Start one peer per validator after `admit` reports `ready`. The driver uses
`prepare REGISTRY PIN STORE PARENT DEST` and the Groth16 prover to supply
`cell`, `ticks`, `1.proof` and `2.proof`. Only a registry without a source
key uses unsigned decimal ASCII ticks, for example
`printf '%s' 100 > "$inputs/ticks"`. With a source key supply the unchanged
signed record. Missing inputs return `hold`. A nonvalid judgment returns
`hold observation=Undetermined` or `reject observation=Invalid` without
reserving a vote. Check the response before launching the peer.
The ports file is a JSON array of four distinct loopback
ports in ID order. The driver can pass an already bound socket with
`--fd N`. The optional `NODE/blocked.json` lists IDs blocked in both
directions. The peer keeps serving after writing `decision-HEIGHT/` with
a one-byte ASCII `slot`, `prevote.qc` and `precommit.qc`. Stop it with
SIGTERM after the other peers have caught up.

```sh
lake env lean --run "$v" commit "$registry" "$committee_pin" "$store" "$parent" \
  "$inputs" "$node/decision-$height"
# Set checkpoint_pin to the checkpoint= value from the trusted commit.
lake env lean --run "$v" export "$registry" "$committee_pin" "$store" "$checkpoint_pin" "$bundle"
lake env lean --run "$v" init "$replica"
lake env lean --run "$v" restore "$registry" "$committee_pin" "$replica" genesis \
  "$bundle" "$checkpoint_pin"
lake env lean --run "$v" read "$registry" "$committee_pin" "$replica" "$checkpoint_pin" "$new_cell_file"
```

Use that checkpoint digest as the next height's `parent`. Only an empty store uses the literal
`genesis`. The `history=` digest names the history index. A restore takes
the current local checkpoint first and the independently expected new
checkpoint last. The [checker](../../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
replays the entire `history.bucket`, `checkpoint.bin` and one `H.rounds`
certificate pair per height before publishing a longer history. An exact
retry rechecks the bytes and leaves the active pointer unchanged.
Certificate pairs are detached. If another valid pair for the same target
comes from a different round, a retry reports the round retained locally.
A new replica can store the other pair under the same checkpoint.

The local reader accepts a checkpoint of at most 8,192 bytes and a history
bucket of at most 1 MiB. The [mirror protocol](../vertra-network/README.md#object-protocol)
reserves one byte of its 1 MiB frame for status. For delivery through a
mirror each file must therefore fit in 1,048,575 bytes. Admission checks
both proposed checkpoint sizes before advancing the signer. Export
checks the mirror limit before creating the destination. The routed
suite includes a [boundary test](CheckpointLimits.lean) for both limits.
Ordinary reads and `status` always replay from genesis. Only
[`restore-suffix`](#continuing-from-a-checked-prefix) and the predecessor
branch of [`recover-suffix`](#recovering-an-interrupted-publication) can
reuse a separately authenticated prefix without rerunning its proofs.

### Signer recovery

The peer syncs each required certificate and its containing directory
before asking the signer to reserve a step. Keep these files with the node.

| File | Use on recovery |
|---|---|
| `NODE/lock-HEIGHT-ROUND-SLOT.qc` | The same-round prevote quorum backing a precommit. Only a durable precommit changes the lock. |
| `NODE/switch-HEIGHT-ROUND-SLOT.qc` | The quorum justifying a prevote for another target. The filename names the reserved prevote round. The certified round inside must fall strictly after the old lock and before that prevote. |
| `NODE/valid-HEIGHT.qc` | A replaceable cache of the latest checked prevote quorum and slot. Newer cache entries leave both kinds of retained evidence intact. |

A crash before reservation can leave an unused file. The signer's
authenticated state determines the active lock and latest retryable
step. When reopening an undecided height the peer rechecks the active
lock certificate. A matching old cache can supply a missing copy. If
neither copy is available, startup fails. A saved switch lets a validator
retry the same justified prevote after the cache has moved on. Keep
superseded files too. The current implementation has no pruning policy.

The [journal regression](test_journal.py) interrupts real peer processes
on each side of a reservation, checks the guard, and compares signer
status and retained evidence with independently recorded rows. From
`lean/` with the built signer and consensus modules, run

```sh
lake env python3 -B ../runtime/vertra-consensus/test_journal.py --lean-replay
```

The routed script includes this check. [Journal.lean](Journal.lean)
rechecks 14 real signed ballots on synthetic targets, replays all four
histories and compares the locks and decision. Removing a switch or
replacing it with a later same-target quorum must fail even after a new
precommit. The test captures the rows separately. The compact signer
snapshot alone cannot reconstruct a complete execution.

[RoundJournal](../../lean/Protocol/Consensus/RoundJournal.lean) proves
the replay and retained-evidence invariants for its reservation model.
Applying that result to the running peer assumes authenticated messages,
durable writes and one intact signer history per honest key.

The [series signer](../hcp-relay-keys/src/round/series.rs) checks the
previous chosen target and both certificates before installing the next
candidate pair. It checks the expected signer ID and rejects an old
height's timeout while holding the same lock used for an advance.
Inspect its height, latest vote and retained lock with
`"$VERTRA_KEYS" series-status "$node" "$guard"`. A signed prepare record,
the signed `NODE/series.state` snapshot and the final `GUARD/series.guard`
token are synced in order. Reopening can finish an interrupted prepare.
Keep the guard at its original path outside the node directory. A stale
snapshot paired with the current committed guard fails closed. The test
uses separate directories on one host. Protection against rollback assumes
an independently preserved guard and exclusive control of the signing seed.
Restoring both directories together or cloning a seed can fork the history.

## Scheduled run

The [driver](check.py) selects proposer `round % 4`, authenticates its proposal
for each recipient, and controls delivery, omission and timeout events.
These are logical deadlines. A timeout closes the current round on disk.
It leaves the previous lock intact.

| Round | Proposer and delivery | Result |
|---|---|---|
| 0 | Proposer 0 is absent. | All four close the round. A delayed vote fails. |
| 1 | Proposer 1 signs different proposals for the two halves of a partition. | Validators 0 and 1 prevote Bob. Validators 2 and 3 prevote Carol. Both pairs fall short. |
| 2 | Validators 0, 1 and 2 prevote Bob. Only 0 receives the quorum. | An occupied output file prevents publication after 0 locks Bob. A fresh process can retry the exact precommit. The driver withholds that share from peers and retains it for audit. |
| 3 | Validator 0 refuses Carol. The other three prevote Carol. | A new prevote quorum forms. The driver withholds it until the next round. |
| 4 | Proposer 0 carries the round-3 quorum for Carol. Validator 1 stays silent. | Validators 0, 2 and 3 prevote and precommit Carol. A reader requires both round-4 certificates. |

The [signer](../hcp-relay-keys/src/round.rs) serializes updates under
`round.lock`. A signed snapshot in `round.state` binds the voter, committee,
roster, two exact targets, latest step and last precommit lock. The signer
syncs the replacement and directory before generating the vote signature.
A precommit needs the same round's prevote quorum for its target. A prevote
changing the locked target needs a prevote quorum for the new target strictly
between the lock round and the current round. Changing a prevote alone leaves
the lock in place. A signature on the snapshot detects edits. Restoring an
older authentic snapshot or copying a seed can fork the history.

### What each checker verifies

- [Node.lean](Node.lean) exposes `enroll`, `pin`, `prepare` and `init`.
  [Fixture.lean](Fixture.lean) enrolls the four locally generated keys and
  prepares both owner inputs. Each validator uses only its own seed and checks
  every proof of possession, the independent committee pin, both Groth16
  proofs, the wallet cell, funded transition and supplied observation.
  The unit weights, catalog and verification key have a distinct profile.
- [Audit.lean](Audit.lean) verifies all 17 recorded shares and reconstructs
  four logical histories from the fixed schedule and the four certificates.
  It checks exact message origin, replays locks and checks that validator 0
  enters rounds 3 and 4 with its round-2 lock. A missing undelivered precommit or
  a substituted round-3 certificate fails. The audit does not read a permanent
  event log or establish what an unobserved signer did.
- [RoundReplay.checked_agreement](../../lean/Protocol/Consensus/RoundReplay.lean)
  proves that two checked precommit quorums at one height agree on the
  complete target. It requires a common observation table, a checked history
  explaining each honest key's signatures and faulty weight below one third.
  [RoundBallot](../../lean/Protocol/Consensus/RoundBallot.lean) proves the
  signed bytes determine the round, phase and target.
- [Chain.lean](Chain.lean) exposes `init`, `commit`, `export`, `restore` and
  `read`. The [reader](../../lean/Protocol/Storage/PublicStack/RoundChain.lean)
  starts with independent committee and checkpoint pins. It verifies the
  history bucket, recomputes the transfer from the archived packet and cell,
  compares the entire canonical successor, and verifies both detached quorums
  before changing the active history. A failed restore may cache immutable
  objects. A repeat restore verifies everything again without replacing the
  active pointer. The recovered state has height 1, live ID 2 and spent ID 0.
  The teaching wallet reads bit 1 after the original store goes offline.

### Replaying a scheduled decision independently

The test uses the commands below from `lean/` with `VERTRA_KEYS` and
`VERTRA_ZK` set to the built executables. For a manual run, keep the
registry, bundle and trusted pins outside the runner's temporary directory.
The registry holds `vk.bin` and the four public keys and possession proofs
named `0.pub`, `0.pop` through `3.pub`, `3.pop`. A recipient needs no seed
or owner witness.

```sh
chain=../runtime/vertra-consensus/Chain.lean
parent=$(lake env lean --run "$chain" init "$replica")
lake env lean --run "$chain" restore "$registry" "$committee_pin" \
  "$replica" "$parent" "$bundle" "$checkpoint_pin"
lake env lean --run "$chain" read "$registry" "$committee_pin" \
  "$replica" "$checkpoint_pin" "$new_cell_file"
```

The bundle directory contains `history.bucket`, `checkpoint.bin`,
`prevote.qc` and `precommit.qc`. On retry, supply the active history
digest printed by the first restore in place of the initial parent.
The committee and checkpoint pins remain unchanged. The output path
for each read must be new.

## Bytes and trust boundary

All outer rounds use unsigned 64-bit big-endian encoding. A phase byte of
0 means prevote and 1 means precommit. The original target retains the
proposal's inner round and phase on every reproposal.

| Record | Fields in order |
|---|---|
| Signed proposal | `VERTRA_PROPOSAL_V1`, round, one-byte leader ID, SHA-256 of the original target, SHA-256 of the justification or empty bytes |
| Signed ballot | `VERTRA_ROUND_V1`, round, phase, complete original `HODGE_VOTE_TARGET_V1` bytes |
| Share | One-byte signer ID, 64-byte Ed25519 signature on the ballot |
| Quorum certificate | `VERTRA_QC_V1`, round, phase, three or four shares in strictly increasing ID order |

Peers send one signed frame per TCP connection. A four-byte
big-endian length precedes at most 1,536 bytes. The signed body begins with
`VERTRA_PEER_V1`, the committee pin, roster digest, 64-bit height, both
ordered target digests, one-byte sender ID and 64-bit round. Each record
has a one-byte tag, one-byte slot and two-byte big-endian length. The tags
0–4 carry a signed proposal with optional prior quorum, a prevote, a valid
prevote quorum, a precommit or a decision pair. A 64-byte Ed25519 signature
ends the frame. Live peers use exactly three shares per certificate.
Consensus frames are public. Pinned mutual TLS protects submission and
object retrieval. All three runs use local processes.

All three runs trust the Lean admission path, verifier binaries, provisioned
pins and local signing environment. The driver has access to the test keys.
[CertifiedPrefix](../../lean/Protocol/Consensus/CertifiedPrefix.lean)
applies the agreement theorem at each shared height. It needs a common
checked history for the honest signatures there. The checkpoint alone
does not establish that assumption. The live run uses fixed membership
on one host. Liveness and formal refinement of the
network, signer and filesystem operations remain open.
