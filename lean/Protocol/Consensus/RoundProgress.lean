module

public import Protocol.Consensus.RoundReplay

@[expose] public section

/-!
# One favorable consensus round

Times are nonnegative ticks from the first entry. A fixed set of responsive
validators includes the proposer. Each receives the same authenticated offer
and retains early messages until needed. Delivery costs are per directed link,
including local delivery. Processing includes queueing, validation, signing
and durable writes. The fourth validator need not send anything.

This is a sufficient schedule in a buffered model. It does not show that an
implementation buffers future messages, that a suitable proposal exists, that
peers will synchronize, or that any particular clock or timeout suffices.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundProgress

open RoundBallot (Phase Verified check message?)
open RoundLock (AcceptedBlock)
open RoundReplay (Journal prevoteOK saved)
open ValidatorRegistry (Ballot checkSupport)
open Evidence.TransferCodec (Bytes)

def budget (S P D : ℕ) : ℕ := S + 4 * P + 3 * D

/-- Any three distinct registered IDs suffice in the live unit-weight profile. -/
theorem three_of_four {C : Committee ℕ} {ids : List ℕ} (four : C.members.card = 4)
    (unit : ∀ i ∈ C.members, C.votingWeight i = 1) (registered : ids.toFinset ⊆ C.members)
    (unique : ids.Nodup) (three : ids.length = 3) : C.IsQuorum ids.toFinset := by
  have weight (s : Finset ℕ) (hs : s ⊆ C.members) : C.supportWeight s = s.card := by
    unfold Committee.supportWeight
    calc
      _ = ∑ _i ∈ s, (1 : ℕ) := Finset.sum_congr rfl fun i hi => unit i (hs hi)
      _ = s.card := by simp
  refine ⟨registered, ?_⟩
  change 2 * C.supportWeight C.members < 3 * C.supportWeight ids.toFinset
  rw [weight C.members Finset.Subset.rfl, weight _ registered, four,
    List.toFinset_card_of_nodup unique, three]
  decide

/-- Service times and delays, without any assumption of ordered delivery. -/
structure Schedule where
  entry : ℕ → ℕ
  expiry : ℕ → ℕ
  propose : ℕ
  offerDelay : ℕ → ℕ
  work : Phase → ℕ → ℕ
  delay : Phase → ℕ → ℕ → ℕ
  finish : ℕ → ℕ

/-- The same fixed target, proposal justification and initial journals are
used throughout the round. Signatures are candidate outputs of the signer.
An absent vote contributes no share to any receiver. -/
structure Run (C : Committee ℕ) (height : ℕ) where
  ids : List ℕ
  round : ℕ
  block : AcceptedBlock C height
  justification : Option (ℕ × List Ballot)
  /-- External proposal authentication and independent local block validation. -/
  offerOK : ℕ → Bool
  prior : ℕ → Journal C height
  signature : Phase → ℕ → Bytes
  observed : Verified
  time : Schedule

namespace Run

variable {C : Committee ℕ} {height S P D : ℕ} (a : Run C height)

def proposer : ℕ := a.round % 4

def offered : ℕ := a.time.entry a.proposer + a.time.propose

def prevoteAt (i : ℕ) : ℕ :=
  max (a.time.entry i) (a.offered + a.time.offerDelay i) + a.time.work .prevote i

/-- Wait for the local stage and for the last delivery slot in this phase.
The receiver may already have buffered some or all of these messages. -/
def ready (p : Phase) (sent : ℕ → ℕ) (i : ℕ) : ℕ :=
  max (sent i) (a.ids.toFinset.sup fun j => sent j + a.time.delay p j i)

def precommitAt (i : ℕ) : ℕ :=
  a.ready .prevote a.prevoteAt i + a.time.work .precommit i

def finishAt (i : ℕ) : ℕ :=
  a.ready .precommit a.precommitAt i + a.time.finish i

def share (p : Phase) (i : ℕ) : Ballot := (i, a.signature p i)

def permitted (i : ℕ) : Bool :=
  prevoteOK a.observed a.round (saved (a.prior i) a.round)
    { prevote := some a.block, justification := a.justification }

def prevote (i : ℕ) : Option Ballot :=
  if a.offered < a.time.expiry a.proposer ∧ a.offerOK i = true ∧ (a.prior i).length ≤ a.round ∧
      a.permitted i = true ∧ a.prevoteAt i < a.time.expiry i then
    some (a.share .prevote i)
  else none

/-- Collect only emitted shares delivered by the indicated local cutoff.
Sorting by registered ID is independent of network arrival order. -/
def collect (p : Phase) (sent : ℕ → ℕ) (emit : ℕ → Option Ballot) (i cutoff : ℕ) :
    List Ballot :=
  a.ids.filterMap fun j => if sent j + a.time.delay p j i ≤ cutoff then emit j else none

def prevotes (i : ℕ) : List Ballot :=
  a.collect .prevote a.prevoteAt a.prevote i (a.ready .prevote a.prevoteAt i)

def precommit (i : ℕ) : Option Ballot :=
  if a.precommitAt i < a.time.expiry i ∧
      check C height a.observed a.round .prevote a.block.val (a.prevotes i) = true then
    some (a.share .precommit i)
  else none

def precommits (i : ℕ) : List Ballot :=
  a.collect .precommit a.precommitAt a.precommit i (a.ready .precommit a.precommitAt i)

def decision (i : ℕ) : Option VoteTarget :=
  if a.finishAt i < a.time.expiry i ∧
      check C height a.observed a.round .prevote a.block.val (a.prevotes i) = true ∧
      check C height a.observed a.round .precommit a.block.val (a.precommits i) = true then
    some a.block.val
  else none

/-- The backend obligation concerns only votes actually emitted. In particular,
neither phase is assumed to produce any particular number of votes. -/
def Authentic (p : Phase) (emit : ℕ → Option Ballot) : Prop :=
  ∀ i ∈ a.ids, emit i = some (a.share p i) → ∀ msg,
    message? a.round p a.block.val = some msg →
    (a.signature p i).length = 64 ∧ a.observed i msg (a.signature p i) = true

structure Favorable (S P D : ℕ) : Prop where
  proposer_mem : a.proposer ∈ a.ids
  sorted : a.ids.Pairwise (· < ·)
  quorum : C.IsQuorum a.ids.toFinset
  encodable : a.round < 2 ^ 64
  accepted : ∀ i ∈ a.ids, a.offerOK i = true
  fresh : ∀ i ∈ a.ids, (a.prior i).length ≤ a.round
  compatible : ∀ i ∈ a.ids, a.permitted i = true
  authenticPV : a.Authentic .prevote a.prevote
  authenticPC : a.Authentic .precommit a.precommit
  entered : ∀ i ∈ a.ids, a.time.entry i ≤ S
  proposal : a.time.propose ≤ P
  received : ∀ i ∈ a.ids, a.time.offerDelay i ≤ D
  processing : ∀ p i, i ∈ a.ids → a.time.work p i ≤ P
  delivery : ∀ p j, j ∈ a.ids → ∀ i ∈ a.ids, a.time.delay p j i ≤ D
  finalCheck : ∀ i ∈ a.ids, a.time.finish i ≤ P
  expiry : ∀ i ∈ a.ids, budget S P D < a.time.expiry i

variable {a}

theorem Favorable.offered_le (h : a.Favorable S P D) : a.offered ≤ S + P :=
  Nat.add_le_add (h.entered _ h.proposer_mem) h.proposal

theorem Favorable.prevote_le (h : a.Favorable S P D) (i : ℕ) (hi : i ∈ a.ids) :
    a.prevoteAt i ≤ S + 2 * P + D := by
  have := h.entered i hi
  have := h.offered_le
  have := h.received i hi
  have := h.processing .prevote i hi
  unfold prevoteAt
  omega

private theorem Favorable.ready_le (h : a.Favorable S P D) (p : Phase)
    {sent : ℕ → ℕ} {t : ℕ} (bound : ∀ j ∈ a.ids, sent j ≤ t) (i : ℕ) (hi : i ∈ a.ids) :
    a.ready p sent i ≤ t + D := by
  refine max_le ((bound i hi).trans (Nat.le_add_right _ _)) (Finset.sup_le ?_)
  intro j hj
  have member := List.mem_toFinset.mp hj
  exact Nat.add_le_add (bound j member) (h.delivery p j member i hi)

theorem Favorable.precommit_le (h : a.Favorable S P D) (i : ℕ) (hi : i ∈ a.ids) :
    a.precommitAt i ≤ S + 3 * P + 2 * D := by
  have := h.ready_le .prevote h.prevote_le i hi
  have := h.processing .precommit i hi
  unfold precommitAt
  omega

theorem Favorable.finish_le (h : a.Favorable S P D) (i : ℕ) (hi : i ∈ a.ids) :
    a.finishAt i ≤ budget S P D := by
  have := h.ready_le .precommit h.precommit_le i hi
  have := h.finalCheck i hi
  unfold finishAt budget
  omega

/-- No ballot is lost to either reordering or the receiver's cutoff. -/
private theorem collected {p : Phase} {emit : ℕ → Option Ballot}
    (sent : ℕ → ℕ) (all : ∀ j ∈ a.ids, emit j = some (a.share p j)) (i : ℕ) :
    a.collect p sent emit i (a.ready p sent i) = a.ids.map (a.share p) := by
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro j hj
  have arrived : sent j + a.time.delay p j i ≤ a.ready p sent i :=
    le_trans (Finset.le_sup (f := fun k => sent k + a.time.delay p k i)
      (List.mem_toFinset.mpr hj)) (le_max_right _ _)
  exact (ite_eq_left arrived).trans (all j hj)

private theorem Favorable.checked (h : a.Favorable S P D)
    {p : Phase} {emit : ℕ → Option Ballot} (auth : a.Authentic p emit)
    (all : ∀ j ∈ a.ids, emit j = some (a.share p j)) :
    check C height a.observed a.round p a.block.val (a.ids.map (a.share p)) = true := by
  have ids : (a.ids.map (a.share p)).map Prod.fst = a.ids := by
    simp [List.map_map, Function.comp_def, share]
  have support : checkSupport C a.block.val (a.ids.map (a.share p)) = true := by
    unfold checkSupport
    dsimp only
    rw [ids, decide_eq_true_eq]
    exact ⟨h.sorted.nodup, a.block.property.1.1, a.block.property.1.2, h.quorum⟩
  obtain ⟨msg, encoded⟩ : ∃ msg, message? a.round p a.block.val = some msg := by
    simp only [message?, ite_eq_left h.encodable]
    exact ⟨_, rfl⟩
  simp only [check, encoded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨support, a.block.property.2.1, a.block.property.2.2, ids.symm ▸ h.sorted⟩, ?_⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact auth i hi (all i hi) msg encoded

/-- Every participant obtains both checked certificates on the same original
target and decides by the budget, strictly before its own earliest expiry.
The assigned voting weight is required only of the responsive set. -/
theorem Favorable.progress (h : a.Favorable S P D) (i : ℕ) (hi : i ∈ a.ids) :
    a.finishAt i ≤ budget S P D ∧ a.finishAt i < a.time.expiry i ∧
    check C height a.observed a.round .prevote a.block.val (a.prevotes i) = true ∧
    check C height a.observed a.round .precommit a.block.val (a.precommits i) = true ∧
    a.decision i = some a.block.val := by
  have offer : a.offered < a.time.expiry a.proposer := by
    have := h.expiry _ h.proposer_mem
    have := h.offered_le
    unfold budget at *
    omega
  have pv : ∀ j ∈ a.ids, a.prevote j = some (a.share .prevote j) := by
    intro j hj
    refine ite_eq_left ⟨offer, h.accepted j hj, h.fresh j hj, h.compatible j hj, ?_⟩
    have := h.expiry j hj
    have := h.prevote_le j hj
    unfold budget at *
    omega
  have pvOK (j : ℕ) :
      check C height a.observed a.round .prevote a.block.val (a.prevotes j) = true := by
    rw [prevotes, collected a.prevoteAt pv]
    exact h.checked h.authenticPV pv
  have pc : ∀ j ∈ a.ids, a.precommit j = some (a.share .precommit j) := by
    intro j hj
    refine ite_eq_left ⟨?_, pvOK j⟩
    have := h.expiry j hj
    have := h.precommit_le j hj
    unfold budget at *
    omega
  have pcOK :
      check C height a.observed a.round .precommit a.block.val (a.precommits i) = true := by
    rw [precommits, collected a.precommitAt pc]
    exact h.checked h.authenticPC pc
  have before := lt_of_le_of_lt (h.finish_le i hi) (h.expiry i hi)
  exact ⟨h.finish_le i hi, before, pvOK i, pcOK, ite_eq_left ⟨before, pvOK i, pcOK⟩⟩

end Run

namespace Example

private def four : Committee ℕ where
  digest := fun _ => 0
  epoch := 1
  members := {0, 1, 2, 3}
  votingWeight := fun _ => 1
  members_nonempty := ⟨0, by simp⟩
  member_weight_pos := by intros; decide

/-- Only the timing and quorum rules are exercised here. The synthetic table
accepts any 64-byte share. Proposer 1 enters last, validator 0 stays offline. -/
private def sample (b : AcceptedBlock four 2) (expiry : ℕ) : Run four 2 where
  ids := [1, 2, 3]
  round := 1
  block := b
  prior := fun _ => []
  justification := none
  offerOK := fun _ => true
  signature := fun _ _ => List.replicate 64 0
  observed := fun _ _ sig => decide (sig.length = 64)
  time := {
    entry := fun i => if i = 1 then 2 else 0
    expiry := fun _ => expiry
    propose := 3
    offerDelay := fun _ => 5
    work := fun _ _ => 3
    delay := fun _ i j => if i = j then 0 else 5
    finish := fun _ => 3 }

private theorem timely (b : AcceptedBlock four 2) : (sample b 30).Favorable 2 3 5 where
  proposer_mem := by change 1 ∈ [1, 2, 3]; decide
  sorted := by change [1, 2, 3].Pairwise (· < ·); decide
  quorum := three_of_four (ids := [1, 2, 3]) (by decide) (by intros; rfl)
    (by decide) (by decide) (by rfl)
  encodable := by change 1 < 2 ^ 64; decide
  accepted := by intros; rfl
  fresh := by intros; exact Nat.zero_le _
  compatible := by intros; rfl
  authenticPV := by intros _ _ _ _ _; exact ⟨rfl, rfl⟩
  authenticPC := by intros _ _ _ _ _; exact ⟨rfl, rfl⟩
  entered := by intro i _; change (if i = 1 then 2 else 0) ≤ 2; split <;> decide
  proposal := le_rfl
  received := by intros; exact le_rfl
  processing := by intros; exact le_rfl
  delivery := by intro _ i _ j _; change (if i = j then 0 else 5) ≤ 5; split <;> decide
  finalCheck := by intros; exact le_rfl
  expiry := by intros; exact Nat.lt_succ_self 29

example (b : AcceptedBlock four 2) (i : ℕ) (hi : i ∈ [1, 2, 3]) :
    (sample b 30).decision i = some b.val :=
  ((timely b).progress i hi).2.2.2.2

/-- Equality at the deadline is insufficient. This schedule uses all 29 ticks. -/
example (b : AcceptedBlock four 2) :
    (sample b 29).finishAt 2 = budget 2 3 5 ∧ (sample b 29).decision 2 = none := by
  refine ⟨rfl, ite_eq_right ?_⟩
  exact fun h => (lt_irrefl 29) h.1

end Example

end HomotopicalEncryption.Protocol.Consensus.RoundProgress
