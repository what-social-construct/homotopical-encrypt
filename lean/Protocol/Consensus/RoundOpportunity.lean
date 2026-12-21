module

public import Protocol.Consensus.RoundProgress

@[expose] public section

/-!
# A rotating proposer whose own journal can justify an offer

Consider three responsive honest validators in the four-member profile.
Select a holder of a highest saved lock at the start of an interval.
Within four proposer turns it can use the prevote certificate backing its
own reservation. Lower locks can switch. A tied lock has the same original
target by quorum intersection in the common checked trace. With no locks,
any locally accepted fallback will do.

The maximizing holder is a witness in the analysis. No validator needs to
inspect another's journal to construct its own offer. The bound is on round
numbers, conditional on no intervening precommit by these participants.
It does not bound the time to reach the turn, force earlier silence, or
prove that a running signer retains and transmits all the required bytes.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundOpportunity

open Evidence.TransferCodec (Bytes)
open RoundLock (AcceptedBlock)
open RoundBallot (Phase Verified check quorum_of_check)
open RoundReplay (Journal Trace row selected saved checked_row prevoteOK precommitOK)
open RoundProgress (Run Schedule budget three_of_four)
open ValidatorRegistry (Ballot)

variable {C : Committee ℕ} {height : ℕ} {before after : Verified}

/-- A saved lock always points back to the exact local reservation. -/
private theorem saved_entry {j : Journal C height} {r k : ℕ} {x : AcceptedBlock C height}
    (locked : saved j r = some (k, x)) :
    k < r ∧ selected j .precommit k = some x := by
  induction r with
  | zero => simp [saved, RoundLock.lock] at locked
  | succ r ih =>
    cases atRound : selected j .precommit r with
    | none =>
      rw [RoundReplay.silence_retains_lock j r atRound] at locked
      obtain ⟨lt, reservation⟩ := ih locked
      exact ⟨Nat.lt_succ_of_lt lt, reservation⟩
    | some y =>
      rw [RoundReplay.precommit_replaces_lock j r y atRound] at locked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj locked)
      exact ⟨Nat.lt_succ_self _, atRound⟩

/-- Replay supplies a checked backing certificate even when the precommit
itself was reserved but never published. -/
theorem backing {j : Journal C height} {r k : ℕ} {x : AcceptedBlock C height}
    (ok : RoundReplay.replay before j = true) (locked : saved j r = some (k, x)) :
    k < r ∧ ∃ shares, (row j k).precommit = some (x, shares) ∧
      check C height before k .prevote x.val shares = true := by
  obtain ⟨lt, reservation⟩ := saved_entry locked
  obtain ⟨⟨y, shares⟩, stored, rfl⟩ := Option.map_eq_some_iff.mp reservation
  have checked := (checked_row ok k).2
  rw [precommitOK, stored] at checked
  exact ⟨lt, shares, stored, checked⟩

/-- Same-round consistency follows from replay and the fault bound, even
for two different lists of signatures. -/
theorem prevote_unique (t : Trace C height before) {k : ℕ}
    {x y : AcceptedBlock C height} {xs ys : List Ballot}
    (left : check C height before k .prevote x.val xs = true)
    (right : check C height before k .prevote y.val ys = true) : x = y := by
  obtain ⟨u, ux, qu⟩ := quorum_of_check left
  obtain ⟨v, vy, qv⟩ := quorum_of_check right
  have same := t.execution.prevote_unique qu qv
  exact Subtype.ext (ux.symm.trans ((congrArg Subtype.val same).trans vy))

/-- Current verification still recognizes historical triples. The earlier
trace need not contain any votes from the proposed round. -/
def Retains (before after : Verified) : Prop :=
  ∀ i msg sig, before i msg sig = true → after i msg sig = true

theorem Retains.check_prevote (kept : Retains before after)
    {k : ℕ} {x : VoteTarget} {shares : List Ballot}
    (ok : check C height before k .prevote x shares = true) :
    check C height after k .prevote x shares = true := by
  unfold check at ok ⊢
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true, List.all_eq_true] at ok ⊢
    exact ⟨ok.1, fun b hb => ⟨(ok.2 b hb).1, kept _ _ _ (ok.2 b hb).2⟩⟩

/-- A local proposal rule using just the proposer's own reservations at the
current round. No knowledge of the maximizing lock or other keys is needed. -/
def offer (j : Journal C height) (r : ℕ) (fallback : AcceptedBlock C height) :
    AcceptedBlock C height × Option (ℕ × List Ballot) :=
  match saved j r with
  | none => (fallback, none)
  | some (k, x) => (x, (row j k).precommit.map fun p => (k, p.2))

/-- The start is an outer round, not a wall-clock timestamp. -/
structure Window (C : Committee ℕ) (height : ℕ) where
  start : ℕ
  room : start + 3 < 2 ^ 64
  observed : Verified
  trace : Trace C height observed
  roster : C.members = Finset.range 4
  unit : ∀ i ∈ C.members, C.votingWeight i = 1
  ids : List ℕ
  three : ids.length = 3
  sorted : ids.Pairwise (· < ·)
  registered : ids.toFinset ⊆ C.members
  honest : ∀ i ∈ ids, i ∉ trace.faulty

/-- These are inputs for the selected turn only. The proposed target and
justification are calculated from the selected proposer's own journal. -/
structure Inputs (C : Committee ℕ) (height : ℕ) where
  fallback : AcceptedBlock C height
  observed : Verified
  offerOK : ℕ → Bool
  signature : Phase → ℕ → Bytes
  time : Schedule

namespace Window

variable (w : Window C height)

def rank (i : ℕ) : ℕ :=
  match saved (w.trace.journal i) w.start with
  | none => 0
  | some (k, _) => k + 1

def leader : ℕ :=
  w.ids.maxOn w.rank (by intro empty; have := w.three; simp [empty] at this)

theorem leader_mem : w.leader ∈ w.ids := List.maxOn_mem

theorem highest (i : ℕ) (hi : i ∈ w.ids) : w.rank i ≤ w.rank w.leader :=
  List.le_apply_maxOn_of_mem (f := w.rank) hi

def turn : ℕ := w.start + ((w.leader + 4 - w.start % 4) % 4)

/-- This is the actual rotating proposer at some offset in `{0,1,2,3}`. -/
theorem rotation : w.start ≤ w.turn ∧ w.turn ≤ w.start + 3 ∧ w.turn % 4 = w.leader := by
  have member := w.registered (List.mem_toFinset.mpr w.leader_mem)
  rw [w.roster, Finset.mem_range] at member
  unfold turn
  omega

/-- Earlier prevotes and intervening timeouts are allowed. All three slots
at the selected turn must still be fresh. -/
structure Quiet : Prop where
  fresh : ∀ i ∈ w.ids, (w.trace.journal i).length ≤ w.turn
  silent : ∀ i ∈ w.ids, ∀ k, w.start ≤ k → k < w.turn →
    selected (w.trace.journal i) .precommit k = none

/-- In particular, the same checked prefixes can be used after any number
of intervening timeouts with no new reservations. -/
theorem quiet_of_prefix (done : ∀ i ∈ w.ids, (w.trace.journal i).length ≤ w.start) :
    w.Quiet where
  fresh i hi := (done i hi).trans w.rotation.1
  silent := by
    intro i hi k start _
    simp [selected, row, List.getElem?_eq_none ((done i hi).trans start)]

theorem stable (q : w.Quiet) (i : ℕ) (hi : i ∈ w.ids) :
    saved (w.trace.journal i) w.turn = saved (w.trace.journal i) w.start := by
  suffices ∀ r, w.start ≤ r → r ≤ w.turn →
      saved (w.trace.journal i) r = saved (w.trace.journal i) w.start from
    this w.turn w.rotation.1 le_rfl
  intro r lower
  induction r, lower using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro upper
    rw [RoundReplay.silence_retains_lock _ _ (q.silent i hi k hk upper)]
    exact ih (Nat.le_of_succ_le upper)

def nomination (fallback : AcceptedBlock C height) :=
  offer (w.trace.journal w.leader) w.turn fallback

def run (s : Inputs C height) : Run C height where
  ids := w.ids
  round := w.turn
  block := (w.nomination s.fallback).1
  justification := (w.nomination s.fallback).2
  offerOK := s.offerOK
  prior := w.trace.journal
  signature := s.signature
  observed := s.observed
  time := s.time

private theorem checked (i : ℕ) (hi : i ∈ w.ids) :
    RoundReplay.replay w.observed (w.trace.journal i) = true :=
  w.trace.checked i (w.registered (List.mem_toFinset.mpr hi)) (w.honest i hi)

/-- A proposer may instead use a more recent checked prevote certificate.
Since the rank of a lock at `l` is `l + 1`, the lower bound on `k` places
it strictly after every saved lock, even for a different target. -/
theorem newer_compatible (s : Inputs C height) (q : w.Quiet)
    {k : ℕ} {x : AcceptedBlock C height} {shares : List Ballot}
    (newer : w.rank w.leader ≤ k) (earlier : k < w.turn)
    (verified : check C height s.observed k .prevote x.val shares = true)
    (i : ℕ) (hi : i ∈ w.ids) :
    ({ w.run s with block := x, justification := some (k, shares) } : Run C height).permitted i =
      true := by
  change prevoteOK s.observed w.turn (saved (w.trace.journal i) w.turn)
    { prevote := some x, justification := some (k, shares) } = true
  rw [w.stable q i hi]
  cases locked : saved (w.trace.journal i) w.start with
  | none => rfl
  | some localValue =>
    obtain ⟨l, _⟩ := localValue
    have later : l < k := by
      change l + 1 ≤ k
      simpa only [rank, locked] using (w.highest i hi).trans newer
    simp [prevoteOK, later, earlier, verified]

/-- The chosen offer passes every actual replay lock test. No external
assumption of lock compatibility or delivery of other journals is needed. -/
theorem compatible (s : Inputs C height) (q : w.Quiet) (kept : Retains w.observed s.observed)
    (i : ℕ) (hi : i ∈ w.ids) : (w.run s).permitted i = true := by
  change prevoteOK s.observed w.turn (saved (w.trace.journal i) w.turn)
    { prevote := some (w.nomination s.fallback).1,
      justification := (w.nomination s.fallback).2 } = true
  have leaderSaved := w.stable q _ w.leader_mem
  rw [w.stable q i hi]
  cases localLock : saved (w.trace.journal i) w.start with
  | none => rfl
  | some localValue =>
    obtain ⟨l, x⟩ := localValue
    have high := w.highest i hi
    cases leaderLock : saved (w.trace.journal w.leader) w.start with
    | none => simp [rank, localLock, leaderLock] at high
    | some leaderValue =>
      obtain ⟨k, y⟩ := leaderValue
      simp only [rank, localLock, leaderLock, Nat.add_le_add_iff_right] at high
      obtain ⟨prior, shares, stored, signed⟩ :=
        backing (w.checked _ w.leader_mem) leaderLock
      rcases Nat.eq_or_lt_of_le high with same | later
      · subst l
        obtain ⟨_, _, _, other⟩ := backing (w.checked i hi) localLock
        have equal := prevote_unique w.trace other signed
        subst x
        simp [nomination, offer, leaderSaved, leaderLock, prevoteOK]
      · have past := lt_of_lt_of_le prior w.rotation.1
        simp [nomination, offer, leaderSaved, leaderLock, stored, prevoteOK, later, past,
          kept.check_prevote signed]

end Window

/-- Remaining service, time and admission assumptions of the one-round
model. Neither compatibility, vote counts nor decision outcomes occur here. -/
structure Service (a : Run C height) (S P D : ℕ) : Prop where
  accepted : ∀ i ∈ a.ids, a.offerOK i = true
  authenticPV : a.Authentic .prevote a.prevote
  authenticPC : a.Authentic .precommit a.precommit
  entered : ∀ i ∈ a.ids, a.time.entry i ≤ S
  proposal : a.time.propose ≤ P
  received : ∀ i ∈ a.ids, a.time.offerDelay i ≤ D
  processing : ∀ p i, i ∈ a.ids → a.time.work p i ≤ P
  delivery : ∀ p j, j ∈ a.ids → ∀ i ∈ a.ids, a.time.delay p j i ≤ D
  finalCheck : ∀ i ∈ a.ids, a.time.finish i ≤ P
  expiry : ∀ i ∈ a.ids, budget S P D < a.time.expiry i

namespace Window

variable (w : Window C height) (s : Inputs C height) {S P D : ℕ}

theorem favorable (q : w.Quiet) (kept : Retains w.observed s.observed)
    (h : Service (w.run s) S P D) : (w.run s).Favorable S P D where
  proposer_mem := by
    change w.turn % 4 ∈ w.ids
    rw [w.rotation.2.2]
    exact w.leader_mem
  sorted := w.sorted
  quorum := three_of_four (by rw [w.roster, Finset.card_range]) w.unit w.registered
    w.sorted.nodup w.three
  encodable := lt_of_le_of_lt w.rotation.2.1 w.room
  accepted := h.accepted
  fresh := q.fresh
  compatible := w.compatible s q kept
  authenticPV := h.authenticPV
  authenticPC := h.authenticPC
  entered := h.entered
  proposal := h.proposal
  received := h.received
  processing := h.processing
  delivery := h.delivery
  finalCheck := h.finalCheck
  expiry := h.expiry

/-- A highest lock holder's turn is at most three advances away. Measured
from the first entry to that turn, all three participants check both phases
and decide its proposed target by the one-round deadline. -/
theorem progress (q : w.Quiet) (kept : Retains w.observed s.observed)
    (h : Service (w.run s) S P D) :
    w.start ≤ w.turn ∧ w.turn ≤ w.start + 3 ∧
    ∀ i ∈ w.ids, (w.run s).finishAt i ≤ budget S P D ∧
      (w.run s).finishAt i < s.time.expiry i ∧
      check C height s.observed w.turn .prevote (w.run s).block.val ((w.run s).prevotes i) = true ∧
      check C height s.observed w.turn .precommit (w.run s).block.val ((w.run s).precommits i) = true ∧
      (w.run s).decision i = some (w.run s).block.val :=
  ⟨w.rotation.1, w.rotation.2.1, (w.favorable s q kept h).progress⟩

end Window

end HomotopicalEncryption.Protocol.Consensus.RoundOpportunity
