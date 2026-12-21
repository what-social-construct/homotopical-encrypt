module

public import Protocol.Consensus.RoundShared

@[expose] public section

/-!
# Recovery after one isolated prevote

The clock starts when C (2) times out of five and enters six. A (0) and
B (1) enter five later. A misses B's proposal. B prevotes once, renewing
its timer but keeping its old lock. C's authenticated offer for six can
arrive at A and B during five. After A's timeout its report and C's earlier
report enable B to jump. C must still be able to precommit on the alarm
renewed by its own prevote. No proposal or gather is repeated at the jump.

This is a sufficient schedule for the three active keys in the shared-timer
exercise. The protected prefix, cache, bounded service, externally verified
messages, controlled loss and absence of other advancing reports are inputs.
The clocks are elapsed times on one axis. Neither the launch offsets nor
the network and signer obligations follow from the consensus rules.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundBuffered

open RoundBallot (Phase Verified check message?)
open RoundLock (AcceptedBlock)
open RoundJournal (State Reachable reserve)
open RoundCatchup (Feed Report close)
open RoundOpportunity (Retains)
open RoundHeal (Enabled single_sender)
open RoundProgress (Run)
open RoundEntry (CheckedBy)
open ValidatorRegistry (Ballot)
open Evidence.TransferCodec (Bytes)

variable {C : Committee ℕ} {height : ℕ}

/-- Both entry intervals refer to local round five, relative to C entering
six. R covers one timeout or catch-up transition, F the wait to advertise
after A's advance, Dc the authenticated status delay. P and D bound local
work and delivery for each voting stage. -/
structure Bounds where
  W : ℕ
  G : ℕ
  E : ℕ
  R : ℕ
  F : ℕ
  Dc : ℕ
  P : ℕ
  D : ℕ
  alo : ℕ
  ahi : ℕ
  blo : ℕ
  bhi : ℕ

namespace Bounds

def L (d : Bounds) := d.alo + d.W - d.E
def H (d : Bounds) := d.ahi + d.W + d.E + d.R
def J (d : Bounds) := d.H + d.F + d.Dc + d.R
def K (d : Bounds) := d.G + d.E + 2 * d.P
def U (d : Bounds) := d.J + 3 * d.P + 2 * d.D

/-- A conservative deadline when the timer was armed at or after t. -/
def alarm (d : Bounds) (t : ℕ) := t + d.W - d.E

/-- Keep the entry alarm unless the original voting rule emits a share.
The reset bound starts at the earliest possible beginning of that cast. -/
def afterVote (d : Bounds) (entry start : ℕ) (vote : Option Ballot) :=
  if vote.isSome then d.alarm start else d.alarm entry

structure Fits (d : Bounds) : Prop where
  openA : d.ahi + d.E < d.G
  openB : d.bhi + d.E < d.G
  early : d.K + d.D < d.L
  lone : d.bhi + d.K < d.L
  initial : d.K + d.E < d.W
  resetB : d.J + 2 * d.E < d.blo + d.G + d.W
  resetC : d.U + 2 * d.E < d.G + d.W
  fresh : d.U + d.E < d.L + d.W

/-- Any actual timer armed no earlier than the indicated stage has at
least the claimed deadline. In particular, later votes cannot shorten
this lower bound even with independent error at every reset. -/
theorem before_actual {d : Bounds} {t reset due done : ℕ}
    (before : done < d.alarm t) (later : t ≤ reset)
    (timer : reset + d.W ≤ due + d.E) : done < due := by
  unfold alarm at before
  omega

end Bounds

/-- The two alarm-triggered advances have actual alarm times and separate
processing costs. All other alarms are guarded at their earliest possible
expiry. The two reports are the high-water marks at B, per sender. -/
structure Plan where
  d : Bounds
  cWait : ℕ
  cWork : ℕ
  a5 : ℕ
  b5 : ℕ
  aAlarm : ℕ
  aWork : ℕ
  bWork : ℕ
  high : Report
  next : Report
  gatherB : ℕ
  gatherC : ℕ
  proposeB : ℕ
  proposeC : ℕ
  voteB : ℕ
  offerDelay : ℕ → ℕ
  work : Phase → ℕ → ℕ
  delay : Phase → ℕ → ℕ → ℕ
  finish : ℕ → ℕ

namespace Plan

def origin (a : Plan) := a.cWait + a.cWork
def a6 (a : Plan) := a.aAlarm + a.aWork
def b6 (a : Plan) := a.next.received + a.bWork
def entry (a : Plan) (i : ℕ) := if i = 0 then a.a6 else if i = 1 then a.b6 else 0
def offerB (a : Plan) := a.b5 + (a.gatherB + a.proposeB)
def offerC (a : Plan) := a.gatherC + a.proposeC

/-- Renewal occurs during the local cast, after the proposal, before the
vote event is logged. Charge from the proposal itself, not the later log.
A and B can conservatively keep their round-six entry lower bounds. -/
def renewedB (a : Plan) := a.d.alarm a.offerB
def floor (a : Plan) (i : ℕ) := if i = 2 then a.offerC else a.entry i

end Plan

/-- The same admitted second candidate x and round-two quorum are used
by both proposers. The target attached to A's older lock is y. -/
structure Case (C : Committee ℕ) (height : ℕ) where
  w : RoundOpportunity.Window C height
  feed : Feed w
  a : Plan
  state : ℕ → State C height
  x : AcceptedBlock C height
  y : AcceptedBlock C height
  qc : List Ballot
  observed : Verified
  signature : ℕ → Phase → ℕ → Bytes
  accepted : ℕ → Bool

namespace Case

variable (z : Case C height)

/-- C's earlier five has expired at this origin. A never gets B's offer.
Only B has a deliverable five. Arrival of C's offer for six is separate. -/
def failed : Run C height where
  ids := z.w.ids
  round := 5
  block := z.x
  justification := some (2, z.qc)
  offerOK i := i != 0
  prior i := (z.state i).journal
  signature := z.signature 5
  observed := z.observed
  time := {
    entry := fun i => if i = 0 then z.a.a5 else if i = 1 then z.a.b5 else 0
    expiry := fun i => if i = 0 then z.a.aAlarm else if i = 1 then z.a.d.alarm z.a.b5 else 0
    propose := z.a.gatherB + z.a.proposeB
    offerDelay := fun _ => 0
    work := fun _ _ => z.a.voteB
    delay := fun _ _ _ => 0
    finish := fun _ => 0 }

def bytes := (message? 5 .prevote z.x.val).getD []

/-- Only B reserves and releases a vote. Closing five retains this row,
including when B advances on the two-report rule rather than timeout. -/
def pending (i : ℕ) : State C height :=
  if i = 1 then
    { reserve (z.state i) 5 z.x none with released := z.bytes :: (z.state i).released }
  else z.state i

def resumed (i : ℕ) := close (z.pending i) 6

/-- The lower bound for the post-prevote timer is used for the remaining
checks. The initial prevote deadline is checked separately for every key.
The Run rule uses max(entry, receipt) for a buffered proposal. -/
def final : Run C height where
  ids := z.w.ids
  round := 6
  block := z.x
  justification := some (2, z.qc)
  offerOK := z.accepted
  prior i := (z.resumed i).journal
  signature := z.signature 6
  observed := z.observed
  time := {
    entry := z.a.entry
    expiry := fun i => z.a.d.alarm (z.a.floor i)
    propose := z.a.offerC
    offerDelay := z.a.offerDelay
    work := z.a.work
    delay := z.a.delay
    finish := z.a.finish }

/-- Evaluate the first vote using only the original entry alarms. -/
def initial : Run C height :=
  { z.final with time := { z.final.time with expiry := fun i => z.a.d.alarm (z.a.entry i) } }

end Case

/-- Service times describe the candidate operations. Signature observation
is required only for messages actually emitted. Retained quorum bytes are
tied to B's replayed precommit, not an extra free certificate. -/
structure Window (z : Case C height) : Prop where
  ids : z.w.ids = [0, 1, 2]
  start : z.w.start = 5
  reached : ∀ i ∈ z.w.ids, Reachable z.w.observed (z.state i)
  journals : ∀ i ∈ z.w.ids, z.w.trace.journal i = (z.state i).journal
  free : ∀ i ∈ z.w.ids, (z.state i).cursor.limit ≤ 5
  old : (z.state 0).locked = some (0, z.y)
  distinct : z.x ≠ z.y
  recent : (z.state 1).locked = some (2, z.x)
  cached : (RoundReplay.row (z.state 1).journal 2).precommit = some (z.x, z.qc)
  unlocked : (z.state 2).locked = none
  kept : Retains z.w.observed z.observed
  accepted : ∀ i ∈ z.w.ids, z.accepted i = true
  authentic5 : z.failed.Authentic .prevote z.failed.prevote
  authenticPV : z.final.Authentic .prevote z.final.prevote
  authenticPC : z.final.Authentic .precommit z.final.precommit
  fits : z.a.d.Fits
  bootA : z.a.d.alo ≤ z.a.a5 ∧ z.a.a5 ≤ z.a.d.ahi
  bootB : z.a.d.blo ≤ z.a.b5 ∧ z.a.b5 ≤ z.a.d.bhi
  timerC : z.a.d.W ≤ z.a.cWait + z.a.d.E ∧ z.a.cWait ≤ z.a.d.W + z.a.d.E
  timerA : z.a.a5 + z.a.d.W ≤ z.a.aAlarm + z.a.d.E ∧
    z.a.aAlarm ≤ z.a.a5 + z.a.d.W + z.a.d.E
  gatherB : z.a.d.G ≤ z.a.gatherB + z.a.d.E ∧ z.a.gatherB ≤ z.a.d.G + z.a.d.E
  gatherC : z.a.d.G ≤ z.a.gatherC + z.a.d.E ∧ z.a.gatherC ≤ z.a.d.G + z.a.d.E
  advances : z.a.aWork ≤ z.a.d.R ∧ z.a.bWork ≤ z.a.d.R ∧ z.a.cWork ≤ z.a.d.R
  proposals : z.a.proposeB ≤ z.a.d.P ∧ z.a.voteB ≤ z.a.d.P ∧ z.a.proposeC ≤ z.a.d.P
  localC : z.a.offerDelay 2 = 0
  deliver : ∀ i ∈ z.w.ids, z.a.offerDelay i ≤ z.a.d.D
  work : ∀ p i, i ∈ z.w.ids → z.a.work p i ≤ z.a.d.P
  delay : ∀ p j, j ∈ z.w.ids → ∀ i, i ∈ z.w.ids → z.a.delay p j i ≤ z.a.d.D
  finish : ∀ i ∈ z.w.ids, z.a.finish i ≤ z.a.d.P
  -- No second advanced key at A. At B the first other sender is A.
  alone : ∀ m, z.feed.accepted 0 m → m.received ≤ z.a.aAlarm → 5 < m.round → m.sender = 2
  high : z.feed.accepted 1 z.a.high ∧ z.a.high.sender = 2 ∧ z.a.high.round = 6 ∧
    z.a.b5 ≤ z.a.high.received ∧ z.a.high.received ≤ z.a.offerC + z.a.offerDelay 1
  onlyC : ∀ m, z.feed.accepted 1 m → m.received < z.a.next.received → 5 < m.round → m.sender = 2
  reply : ¬ Enabled z.feed 0 5 z.a.aAlarm →
    z.feed.accepted 1 z.a.next ∧ z.a.next.sender = 0 ∧ z.a.next.round = 6 ∧
    z.a.a6 ≤ z.a.next.sent ∧ z.a.next.sent ≤ z.a.a6 + z.a.d.F ∧
    z.a.next.received ≤ z.a.next.sent + z.a.d.Dc
  frontier : ∀ i ∈ z.w.ids, ∀ m, z.feed.accepted i m → m.received ≤ z.a.d.U → m.round ≤ 6

namespace Window

variable {z : Case C height} (h : Window z)
include h

theorem members : 0 ∈ z.w.ids ∧ 1 ∈ z.w.ids ∧ 2 ∈ z.w.ids := by simp [h.ids]

theorem backing : check C height z.observed 2 .prevote z.x.val z.qc = true := by
  have pc := (RoundReplay.checked_row (h.reached 1 h.members.2.1).replay 2).2
  rw [RoundReplay.precommitOK, h.cached] at pc
  exact h.kept.check_prevote pc

theorem timeout : ¬ Enabled z.feed 0 5 z.a.aAlarm := single_sender 2 h.alone

theorem entries : z.a.d.L ≤ z.a.aAlarm ∧ z.a.d.L ≤ z.a.a6 ∧ z.a.a6 ≤ z.a.d.H ∧
    z.a.a6 ≤ z.a.next.received ∧ z.a.next.received ≤ z.a.b6 ∧ z.a.b6 ≤ z.a.d.J := by
  obtain ⟨ok, _, _, sent, ready, delivered⟩ := h.reply h.timeout
  have := (z.feed.registered _ _ ok).2.2
  have := h.bootA
  have := h.timerA
  have := h.advances
  unfold Plan.a6 at *
  unfold Plan.b6 Bounds.J Bounds.H Bounds.L
  omega

theorem early : z.a.offerB + z.a.voteB ≤ z.a.b5 + z.a.d.K ∧
    z.a.offerB + z.a.voteB < z.a.d.L ∧
    z.a.offerB + z.a.voteB < z.a.d.alarm z.a.b5 ∧
    z.a.offerC + z.a.work .prevote 2 ≤ z.a.d.K ∧
    z.a.d.K < z.a.d.alarm 0 := by
  have := h.bootB
  have := h.gatherB
  have := h.gatherC
  have := h.proposals
  have := h.work .prevote 2 h.members.2.2
  have := h.fits.lone
  have := h.fits.initial
  unfold Plan.offerB Plan.offerC Bounds.alarm Bounds.K at *
  omega

/-- Both next-round offers and C's local prevote are received while each
recipient is still in five. The proposal will be usable on local entry. -/
theorem buffered (i : ℕ) (hi : i = 0 ∨ i = 1) :
    (if i = 0 then z.a.a5 else z.a.b5) < z.a.offerC + z.a.offerDelay i ∧
    z.a.offerC + z.a.offerDelay i < z.a.d.L ∧
    z.a.offerC + z.a.work .prevote 2 + z.a.delay .prevote 2 i < z.a.d.L := by
  have mem : i ∈ z.w.ids := by rcases hi with rfl | rfl <;> simp [h.ids]
  have := h.early.2.2.2.1
  have := h.fits.early
  have := h.deliver i mem
  have := h.delay .prevote 2 h.members.2.2 i mem
  have := h.fits.openA
  have := h.fits.openB
  have := h.bootA
  have := h.bootB
  have := h.gatherC
  unfold Plan.offerC at *
  split <;> omega

/-- With the isolated loss at A and expired C there is exactly one
prevote. It is emitted before B's initial alarm. It creates no quorum. -/
theorem isolated :
    RoundShared.Miss z.failed 2 ∧ z.failed.prevote 0 = none ∧
    z.failed.prevote 1 = some (z.failed.share .prevote 1) ∧
    z.failed.prevoteAt 1 < z.a.d.L ∧
    z.failed.prevoteAt 1 < z.a.d.alarm z.a.b5 := by
  have missing := RoundShared.no_decision z.w z.failed rfl 2 h.members.2.2 (Nat.zero_le _)
  have lone : z.failed.prevoteAt 1 = z.a.offerB + z.a.voteB := by
    simp [Run.prevoteAt, Run.offered, Run.proposer, Case.failed, Plan.offerB]
  have ok : z.failed.permitted 1 = true := by
    change RoundReplay.prevoteOK z.observed 5 (RoundReplay.saved (z.state 1).journal 5)
      { prevote := some z.x, justification := some (2, z.qc) } = true
    rw [(h.reached 1 h.members.2.1).lock_eq _ ((z.state 1).cursor.bounds.1.trans
      (h.free 1 h.members.2.1)), h.recent]
    simp [RoundReplay.prevoteOK]
  have fresh : (z.state 1).journal.length ≤ 5 := by
    simpa [State.journal] using h.free 1 h.members.2.1
  have timely := h.early.2.2.1
  refine ⟨missing, ?_, ite_eq_left ⟨?_, rfl, fresh, ok, ?_⟩, lone ▸ ?_, lone ▸ ?_⟩
  · simp [Run.prevote, Case.failed]
  · have lt : z.a.offerB < z.a.d.alarm z.a.b5 := by omega
    simpa [Run.offered, Run.proposer, Case.failed, Plan.offerB] using lt
  · rw [lone]
    exact timely
  · exact h.early.2.1
  · exact timely

/-- The two reporters, sorted destination and earliest qualifying tick
are derived from authenticated observations. The clock for this jump was
renewed on B's isolated vote. A later retry of C alone cannot suffice. -/
theorem jump :
    RoundStair.First z.feed 1 5 z.a.b5 z.a.renewedB z.a.high z.a.next ∧
    z.a.next.round = 6 ∧ z.failed.prevoteAt 1 < z.a.next.received ∧
    z.a.b6 < z.a.renewedB := by
  obtain ⟨first, cid, cr, afterBoot, earlyC⟩ := h.high
  obtain ⟨second, aid, ar, _⟩ := h.reply h.timeout
  have sent := h.entries
  have early := (h.buffered 1 (.inr rfl)).2.1
  have renewal : z.a.d.J < z.a.renewedB := by
    have := h.fits.resetB
    have := h.bootB
    have := h.gatherB
    unfold Plan.renewedB Bounds.alarm Plan.offerB
    omega
  have before := h.isolated.2.2.2.1
  have diff : z.a.high.sender ≠ z.a.next.sender := by omega
  refine ⟨⟨⟨first, second, diff, by omega, by omega, le_rfl⟩, ?_,
    ⟨first, second, diff, ⟨by omega, le_rfl⟩, by omega, ?_⟩, ?_, by omega⟩,
    ar, by omega, by omega⟩
  · intro t ht
    exact single_sender 2 fun m ok seen => h.onlyC m ok (seen.trans_lt ht)
  · intro m accepted seen _
    have upper : z.a.next.received ≤ z.a.d.U := by unfold Bounds.U; omega
    exact (h.frontier 1 h.members.2.1 m accepted (seen.trans upper)).trans ar.ge
  · unfold RoundCatchup.trigger
    omega

theorem no_higher (i : ℕ) (hi : i ∈ z.w.ids) : ¬ Enabled z.feed i 6 z.a.d.U := by
  rintro ⟨p, _, pair⟩
  exact (Nat.not_lt_of_le (h.frontier i hi _ pair.left pair.seen.1)) pair.future.1

private theorem pending_ok (i : ℕ) (hi : i ∈ z.w.ids) :
    Reachable z.w.observed (z.pending i) ∧ (z.pending i).cursor.limit ≤ 6 := by
  by_cases choice : i = 1
  · subst i
    have same : RoundJournal.Permitted z.w.observed (z.state 1) 5 z.x none := by
      apply RoundJournal.Permitted.same
      intro l y locked
      rw [h.recent] at locked
      exact (Prod.mk.inj (Option.some.inj locked)).2
    have reserved := Reachable.prevote (h.reached 1 hi) (h.free 1 hi) (by decide) same
    have signed : message? 5 .prevote z.x.val = some z.bytes := by rfl
    rw [Case.pending, ite_eq_left rfl]
    exact ⟨.release reserved rfl signed, le_rfl⟩
  · rw [Case.pending, ite_eq_right choice]
    exact ⟨h.reached i hi, Nat.le_succ_of_le (h.free i hi)⟩

theorem resumed_ok (i : ℕ) (hi : i ∈ z.w.ids) : Reachable z.w.observed (z.resumed i) :=
  .timeout (h.pending_ok i hi).1 (h.pending_ok i hi).2 (by decide)

/-- The emission in the failed slot is authenticated on the original
message, and remains reserved and replayable even after catch-up. All
precommit rows at five are empty. Neither advance changes the old lock. -/
theorem replay :
    z.observed 1 z.bytes (z.signature 5 .prevote 1) = true ∧
    z.bytes ∈ (z.resumed 1).released ∧
    ∀ i ∈ z.w.ids, RoundReplay.replay z.w.observed (z.resumed i).journal = true ∧
      RoundReplay.selected (z.resumed i).journal .prevote 5 =
        (if i = 1 then some z.x else none) ∧
      RoundReplay.selected (z.resumed i).journal .precommit 5 = none ∧
      RoundReplay.saved (z.resumed i).journal 6 = (z.state i).locked ∧
      (z.resumed i).files = (z.state i).files ∧ (z.resumed i).journal.length = 6 := by
  have seen := h.authentic5 1 h.members.2.1 h.isolated.2.2.1 z.bytes (by rfl)
  refine ⟨seen.2, ?_, ?_⟩
  · simp [Case.resumed, close, Case.pending]
  intro i hi
  have ok := h.resumed_ok i hi
  have lock := ok.lock_eq 6 (by change 6 ≤ 6; exact le_rfl)
  have blank := (h.reached i hi).consistent.empty 5 (h.free i hi)
  refine ⟨ok.replay, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ok.selected]
    by_cases eq : i = 1 <;>
      simp [Case.resumed, close, Case.pending, eq, reserve, RoundJournal.pick, blank]
  · rw [ok.selected]
    by_cases eq : i = 1 <;>
      simp [Case.resumed, close, Case.pending, eq, reserve, RoundJournal.pick, blank]
  · rw [lock]
    unfold Case.resumed close Case.pending
    split <;> rfl
  · unfold Case.resumed close Case.pending
    split <;> rfl
  · simp [State.journal, Case.resumed, close, RoundJournal.Cursor.limit]

/-- The earlier certificate really permits A to change targets. B remains
on its locked candidate and C's cache does not become a lock. -/
theorem compatible (i : ℕ) (hi : i ∈ z.w.ids) : z.final.permitted i = true := by
  change RoundReplay.prevoteOK z.observed 6 (RoundReplay.saved (z.resumed i).journal 6)
    { prevote := some z.x, justification := some (2, z.qc) } = true
  rw [(h.replay.2.2 i hi).2.2.2.1]
  rw [h.ids] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp [RoundReplay.prevoteOK, h.old, h.backing]
  · simp [RoundReplay.prevoteOK, h.recent]
  · simp [RoundReplay.prevoteOK, h.unlocked]

/-- Under these optional observations, both original alarms can have
elapsed before the second report. The preceding strict bounds therefore
rely on the vote timer resets, not merely a longer entry timeout. -/
theorem originals_expired (oldB : z.a.d.bhi + z.a.d.W + z.a.d.E ≤ z.a.d.L) :
    z.a.b5 + z.a.d.W + z.a.d.E ≤ z.a.next.received ∧
    z.a.d.W + z.a.d.E ≤ z.a.next.received := by
  have := h.entries
  have := h.bootB
  omega

omit h in
private theorem offered (z : Case C height) : z.final.offered = z.a.offerC := by
  simp [Run.offered, Run.proposer, Case.final, Plan.entry]

theorem residual (i : ℕ) (hi : i ∈ z.w.ids) :
    z.a.d.U < z.final.time.expiry i := by
  change z.a.d.U < z.a.d.alarm (z.a.floor i)
  have := h.fits.resetC
  have := h.gatherC
  have := h.fits.fresh
  have := h.entries
  rw [h.ids] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;>
    simp [Plan.floor, Plan.entry, Plan.offerC, Bounds.alarm] <;> omega

/-- At A and B the wait for the proposal is over before entry. For C,
both the offer and the first local vote fit under the original alarm.
Only later phases may rely on C's renewal. -/
theorem first_vote (i : ℕ) (hi : i ∈ z.w.ids) :
    z.final.prevoteAt i ≤ z.a.d.J + z.a.d.P ∧
    z.final.prevoteAt i < z.a.d.alarm (z.a.entry i) := by
  have bounds := h.entries
  have cap := h.work .prevote i hi
  have upper : z.a.d.J + z.a.d.P ≤ z.a.d.U := by unfold Bounds.U; omega
  have safe := h.residual i hi
  unfold Run.prevoteAt
  rw [offered]
  change max (z.a.entry i) (z.a.offerC + z.a.offerDelay i) + z.a.work .prevote i ≤ _ ∧
    max (z.a.entry i) (z.a.offerC + z.a.offerDelay i) + z.a.work .prevote i < _
  by_cases leader : i = 2
  · subst i
    have := h.early.2.2.2
    have := h.fits.early
    simp only [Plan.entry, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ite_false, h.localC, Nat.add_zero, Nat.zero_le, max_eq_right]
    omega
  · have pair : i = 0 ∨ i = 1 := by
      simpa [h.ids, leader] using hi
    have ahead := (h.buffered i pair).2.1
    have span : z.a.d.L ≤ z.a.entry i ∧ z.a.entry i ≤ z.a.d.J := by
      rcases pair with rfl | rfl <;> simp [Plan.entry] <;> omega
    change _ < z.a.d.alarm (z.a.floor i) at safe
    rw [Plan.floor, ite_eq_right leader] at safe
    omega

/-- Each reset is earned by a vote under its original deadline. A late
vote cannot first extend the deadline and thereby authorize itself. -/
theorem resets :
    z.a.b6 < z.a.d.afterVote z.a.b5 z.a.offerB (z.failed.prevote 1) ∧
    ∀ i ∈ z.w.ids, z.initial.prevote i = some (z.final.share .prevote i) ∧
      z.a.d.afterVote (z.a.entry i) (z.a.floor i) (z.initial.prevote i) =
        z.final.time.expiry i := by
  constructor
  · rw [h.isolated.2.2.1]
    exact h.jump.2.2.2
  intro i hi
  have initialOffer : z.initial.offered < z.initial.time.expiry z.initial.proposer := by
    change z.final.offered < z.a.d.alarm (z.a.entry z.final.proposer)
    rw [offered, show z.final.proposer = 2 by simp [Run.proposer, Case.final]]
    have := h.early.2.2.2
    change z.a.offerC < z.a.d.alarm 0
    omega
  have fresh : (z.final.prior i).length ≤ 6 := (h.replay.2.2 i hi).2.2.2.2.2.le
  have emitted : z.initial.prevote i = some (z.final.share .prevote i) :=
    ite_eq_left ⟨initialOffer, h.accepted i hi, fresh, h.compatible i hi, (h.first_vote i hi).2⟩
  exact ⟨emitted, by rw [emitted]; rfl⟩

private theorem ready_by (p : Phase) {sent : ℕ → ℕ} {t : ℕ}
    (bound : ∀ j ∈ z.w.ids, sent j ≤ t) (i : ℕ) (hi : i ∈ z.w.ids) :
    z.final.ready p sent i ≤ t + z.a.d.D := by
  refine max_le ((bound i hi).trans (Nat.le_add_right _ _)) (Finset.sup_le ?_)
  intro j hj
  have mem : j ∈ z.w.ids := List.mem_toFinset.mp hj
  exact Nat.add_le_add (bound j mem) (h.delay p j mem i hi)

theorem second_vote (i : ℕ) (hi : i ∈ z.w.ids) :
    z.final.precommitAt i ≤ z.a.d.J + 2 * z.a.d.P + z.a.d.D := by
  have := h.ready_by .prevote (sent := z.final.prevoteAt)
    (fun j hj => (h.first_vote j hj).1) i hi
  have := h.work .precommit i hi
  change z.final.ready .prevote z.final.prevoteAt i + z.a.work .precommit i ≤ _
  omega

theorem finish_by (i : ℕ) (hi : i ∈ z.w.ids) : z.final.finishAt i ≤ z.a.d.U := by
  have := h.ready_by .precommit h.second_vote i hi
  have := h.finish i hi
  change z.final.ready .precommit z.final.precommitAt i + z.a.finish i ≤ _
  unfold Bounds.U
  omega

omit h in
/-- Count only delivered, emitted shares. Explicitly apply the registered
weight, sorted IDs, accepted target and per-message authentication tests
for the actual round-six run with its unequal entry times. -/
private theorem certificate (p : Phase) (sent : ℕ → ℕ) (emit : ℕ → Option Ballot)
    (auth : z.final.Authentic p emit)
    (all : ∀ i ∈ z.w.ids, emit i = some (z.final.share p i)) (i : ℕ) :
    check C height z.observed 6 p z.x.val
      (z.final.collect p sent emit i (z.final.ready p sent i)) = true := by
  have collected : z.final.collect p sent emit i (z.final.ready p sent i) =
      z.w.ids.map (z.final.share p) := by
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro j hj
    have arrived : sent j + z.final.time.delay p j i ≤ z.final.ready p sent i :=
      le_trans (Finset.le_sup (f := fun k => sent k + z.final.time.delay p k i)
        (List.mem_toFinset.mpr hj)) (le_max_right _ _)
    exact (ite_eq_left arrived).trans (all j hj)
  have ids : (z.w.ids.map (z.final.share p)).map Prod.fst = z.w.ids := by
    simp [List.map_map, Function.comp_def, Run.share]
  have quorum := RoundProgress.three_of_four
    (show C.members.card = 4 by rw [z.w.roster, Finset.card_range])
    z.w.unit z.w.registered z.w.sorted.nodup z.w.three
  have support : ValidatorRegistry.checkSupport C z.x.val (z.w.ids.map (z.final.share p)) = true := by
    unfold ValidatorRegistry.checkSupport
    dsimp only
    rw [ids, decide_eq_true_eq]
    exact ⟨z.w.sorted.nodup, z.x.property.1.1, z.x.property.1.2, quorum⟩
  obtain ⟨msg, encoded⟩ : ∃ msg, message? 6 p z.x.val = some msg := ⟨_, by rfl⟩
  rw [collected]
  simp only [check, encoded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨support, z.x.property.2.1, z.x.property.2.2, ids.symm ▸ z.w.sorted⟩, ?_⟩
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  exact auth j hj (all j hj) msg encoded

theorem checked : CheckedBy z.final z.a.d.U := by
  have offer : z.final.offered < z.final.time.expiry z.final.proposer := by
    have := h.early.2.2.2.1
    have := h.fits.early
    have := h.entries
    have late := h.residual 2 h.members.2.2
    have id : z.final.proposer = 2 := by simp [Run.proposer, Case.final]
    rw [id, offered]
    unfold Bounds.U at late
    omega
  have pv (i : ℕ) (hi : i ∈ z.w.ids) : z.final.prevote i = some (z.final.share .prevote i) := by
    have fresh : (z.final.prior i).length ≤ 6 := (h.replay.2.2 i hi).2.2.2.2.2.le
    have := (h.first_vote i hi).1
    have late := h.residual i hi
    unfold Bounds.U at late
    exact ite_eq_left ⟨offer, h.accepted i hi, fresh, h.compatible i hi, by omega⟩
  have prevotes := certificate .prevote z.final.prevoteAt z.final.prevote h.authenticPV pv
  have pc (i : ℕ) (hi : i ∈ z.w.ids) :
      z.final.precommit i = some (z.final.share .precommit i) := by
    have := h.second_vote i hi
    have late := h.residual i hi
    unfold Bounds.U at late
    exact ite_eq_left ⟨by omega, prevotes i⟩
  have precommits := certificate .precommit z.final.precommitAt z.final.precommit h.authenticPC pc
  intro i hi
  have bound := h.finish_by i hi
  have before := bound.trans_lt (h.residual i hi)
  exact ⟨bound, before, prevotes i, precommits i, ite_eq_left ⟨before, prevotes i, precommits i⟩⟩

/-- The sole round-five vote is followed by a timeout at A and the first
two-sender trigger at B. All three check both certificates on the same
target and finish by U after C's entry into six, before the residual
deadlines. Adding the preceding timeout gives a bound from C's five. -/
theorem progress :
    RoundShared.Miss z.failed 2 ∧ z.failed.prevote 0 = none ∧
    z.failed.prevote 1 = some (z.failed.share .prevote 1) ∧
    (¬ Enabled z.feed 0 5 z.a.aAlarm) ∧
    RoundStair.First z.feed 1 5 z.a.b5 z.a.renewedB z.a.high z.a.next ∧
    z.a.next.round = 6 ∧ z.a.b6 < z.a.d.afterVote z.a.b5 z.a.offerB (z.failed.prevote 1) ∧
    CheckedBy z.final z.a.d.U ∧
    ∀ i ∈ z.w.ids, (¬ Enabled z.feed i 6 z.a.d.U) ∧
      z.final.prevoteAt i < z.a.d.alarm (z.a.entry i) ∧
      z.final.finishAt i < z.a.d.afterVote (z.a.entry i) (z.a.floor i) (z.initial.prevote i) ∧
      z.a.origin + z.final.finishAt i ≤ z.a.d.W + z.a.d.E + z.a.d.R + z.a.d.U := by
  obtain ⟨miss, lost, alone, _⟩ := h.isolated
  obtain ⟨first, next, _⟩ := h.jump
  refine ⟨miss, lost, alone, h.timeout, first, next, h.resets.1, h.checked, ?_⟩
  intro i hi
  refine ⟨h.no_higher i hi, (h.first_vote i hi).2, ?_, ?_⟩
  · rw [(h.resets.2 i hi).2]
    exact (h.checked i hi).2.1
  have := h.finish_by i hi
  have := h.timerC
  have := h.advances
  unfold Plan.origin
  omega

end Window

/-! ## Illustrative timings in milliseconds -/

private def sample : Bounds := ⟨9000, 3500, 2, 80, 100, 100, 100, 200, 710, 770, 530, 590⟩

example : sample.Fits := by constructor <;> decide
example : sample.L = 9708 ∧ sample.H = 9852 ∧ sample.J = 10132 ∧
    sample.K = 3702 ∧ sample.U = 10832 := by decide

-- Both original alarms may have rung even though the renewed clocks fit.
example : sample.bhi + sample.W + sample.E ≤ sample.L ∧
    sample.W + sample.E ≤ sample.L := by decide

-- Increasing the phase allowance can defeat the renewed C test even if
-- all three enter six. Failure of this sufficient test is inconclusive.
example : let d := { sample with D := 1100 }
    ¬ d.U + 2 * d.E < d.G + d.W := by decide

end HomotopicalEncryption.Protocol.Consensus.RoundBuffered
