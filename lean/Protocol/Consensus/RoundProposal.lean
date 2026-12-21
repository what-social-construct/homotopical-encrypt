module

public import Protocol.Consensus.RoundJournal
public import Protocol.Consensus.RoundOpportunity

@[expose] public section

/-!
# A current proposer with sufficiently recent prevote evidence

At a fixed height consider a fresh round for all three responders, possibly
after skipped slots. Inspect just the rotating proposer's
inbox. Filter out unchecked certificates and those from the current or later
rounds. A newest remaining certificate can justify its own target if the
inbox covers each responder's current lock. An empty checked inbox then
implies that all three are unlocked.

The journals remain intact. No limit on prior lock changes or interval of
silence is required. Delivery of active backing files before proposal is one
sufficient condition for coverage. Neither this delivery nor timely service
of a round follows from rotation or from the signer's retention invariant.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundProposal

open RoundBallot (check)
open RoundLock (AcceptedBlock)
open RoundReplay (saved prevoteOK)
open RoundOpportunity (Window Inputs Service Retains backing prevote_unique)
open RoundProgress (Run budget three_of_four)
open ValidatorRegistry (Ballot)

variable {C : Committee ℕ} {height : ℕ}

structure Certificate (C : Committee ℕ) (height : ℕ) where
  round : ℕ
  target : AcceptedBlock C height
  shares : List Ballot

abbrev Inboxes (C : Committee ℕ) (height : ℕ) := ℕ → List (Certificate C height)

variable (w : Window C height) (inbox : Inboxes C height)

/-- Only the scheduled proposer's received certificates enter the choice. -/
def cache : List (Certificate C height) :=
  (inbox (w.start % 4)).filter fun c =>
    decide (c.round < w.start) && check C height w.observed c.round .prevote c.target.val c.shares

theorem mem_cache (c : Certificate C height) :
    c ∈ cache w inbox ↔ c ∈ inbox (w.start % 4) ∧ c.round < w.start ∧
      check C height w.observed c.round .prevote c.target.val c.shares = true := by
  simp only [cache, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

def newest : List (Certificate C height) → Option (Certificate C height)
  | [] => none
  | c :: cs => some ((c :: cs).maxOn Certificate.round (by simp))

theorem newest_spec {cs : List (Certificate C height)} {c : Certificate C height}
    (mem : c ∈ cs) :
    ∃ best, newest cs = some best ∧ best ∈ cs ∧ ∀ other ∈ cs, other.round ≤ best.round := by
  cases cs with
  | nil => contradiction
  | cons first rest =>
    refine ⟨_, rfl, List.maxOn_mem, ?_⟩
    intro other member
    exact List.le_apply_maxOn_of_mem (f := Certificate.round) member

/-- The fallback is used only when no eligible evidence was received. -/
def propose (fallback : AcceptedBlock C height) :
    AcceptedBlock C height × Option (ℕ × List Ballot) :=
  match newest (cache w inbox) with
  | none => (fallback, none)
  | some best => (best.target, some (best.round, best.shares))

def run (s : Inputs C height) : Run C height where
  ids := w.ids
  round := w.start
  block := (propose w inbox s.fallback).1
  justification := (propose w inbox s.fallback).2
  offerOK := s.offerOK
  prior := w.trace.journal
  signature := s.signature
  observed := s.observed
  time := s.time

/-- This concerns the actual prior histories, without cutting them at the round. -/
def Fresh : Prop :=
  ∀ i ∈ w.ids, (w.trace.journal i).length ≤ w.start

/-- A single recent certificate may cover every lock. The proposer need
not know the other signers' lock rounds or receive their individual files. -/
def Covers : Prop :=
  ∀ i ∈ w.ids, ∀ l x, saved (w.trace.journal i) w.start = some (l, x) →
    ∃ c ∈ cache w inbox, l ≤ c.round

/-- A peer need only advertise one newest eligible certificate. The union
of the local pools is used in the proof, never sent over the network.
Additional arrivals at the proposer are harmless. -/
theorem Covers.of_summaries (pools : Inboxes C height)
    (enough : Covers w (fun _ => w.ids.flatMap pools))
    (delivered : ∀ i ∈ w.ids, ∀ c, newest (cache w (fun _ => pools i)) = some c →
      c ∈ inbox (w.start % 4)) :
    Covers w inbox := by
  intro i hi l x locked
  obtain ⟨c, member, bound⟩ := enough i hi l x locked
  obtain ⟨received, earlier, checked⟩ :=
    (mem_cache w (fun _ => w.ids.flatMap pools) c).mp member
  obtain ⟨j, hj, stored⟩ := List.mem_flatMap.mp received
  have eligible := (mem_cache w (fun _ => pools j) c).mpr ⟨stored, earlier, checked⟩
  obtain ⟨best, chosen, valid, maximal⟩ := newest_spec eligible
  have verified := ((mem_cache w (fun _ => pools j) best).mp valid).2
  exact ⟨best, (mem_cache w inbox best).mpr ⟨delivered j hj best chosen, verified⟩,
    bound.trans (maximal c eligible)⟩

theorem unlocked_of_empty (cover : Covers w inbox) (empty : newest (cache w inbox) = none)
    (i : ℕ) (hi : i ∈ w.ids) : saved (w.trace.journal i) w.start = none := by
  cases old : saved (w.trace.journal i) w.start with
  | none => rfl
  | some oldLock =>
    obtain ⟨l, x⟩ := oldLock
    obtain ⟨_, mem, _⟩ := cover i hi l x old
    obtain ⟨_, chosen, _⟩ := newest_spec mem
    rw [empty] at chosen
    contradiction

/-- Equality of rounds requires equality of targets in the common checked
trace. A strictly newer certificate instead satisfies the switch rule. -/
theorem compatible (s : Inputs C height) (cover : Covers w inbox)
    (kept : Retains w.observed s.observed) (i : ℕ) (hi : i ∈ w.ids) :
    (run w inbox s).permitted i = true := by
  change prevoteOK s.observed w.start (saved (w.trace.journal i) w.start)
    { prevote := some (propose w inbox s.fallback).1,
      justification := (propose w inbox s.fallback).2 } = true
  cases old : saved (w.trace.journal i) w.start with
  | none => rfl
  | some oldLock =>
    obtain ⟨l, x⟩ := oldLock
    obtain ⟨c, mem, lower⟩ := cover i hi l x old
    obtain ⟨best, chosen, member, maximal⟩ := newest_spec mem
    obtain ⟨_, earlier, verified⟩ := (mem_cache w inbox best).mp member
    rcases (lower.trans (maximal c mem)).eq_or_lt with same | later
    · have replay := w.trace.checked i (w.registered (List.mem_toFinset.mpr hi)) (w.honest i hi)
      obtain ⟨_, _, _, valid⟩ := backing replay old
      rw [same] at valid
      have eq := prevote_unique w.trace valid verified
      subst x
      simp [propose, chosen, prevoteOK]
    · simp [propose, chosen, prevoteOK, later, earlier, kept.check_prevote verified]

/-- One concrete way to supply the proposer. The three states are reachable
and correspond to the real journals. Only files for *active* locks must be
delivered. Unused staged files and old reservations impose no requirement. -/
structure Disseminated (states : ℕ → RoundJournal.State C height) : Prop where
  reachable : ∀ i ∈ w.ids, RoundJournal.Reachable w.observed (states i)
  journals : ∀ i ∈ w.ids, w.trace.journal i = (states i).journal
  available : ∀ i ∈ w.ids, (states i).cursor.limit ≤ w.start
  delivered : ∀ i ∈ w.ids, ∀ l x bs, (states i).locked = some (l, x) →
    (.precommit, l, x, l, bs) ∈ (states i).files →
    (⟨l, x, bs⟩ : Certificate C height) ∈ inbox (w.start % 4)

theorem Disseminated.ready {states : ℕ → RoundJournal.State C height}
    (sent : Disseminated w inbox states) : Fresh w ∧ Covers w inbox := by
  constructor
  · intro i hi
    rw [sent.journals i hi]
    simpa [RoundJournal.State.journal] using sent.available i hi
  · intro i hi l x old
    have reachable := sent.reachable i hi
    rw [sent.journals i hi] at old
    have prior := (backing reachable.replay old).1
    have cursor := (states i).cursor.bounds.1.trans (sent.available i hi)
    have lock := (reachable.lock_eq _ cursor).symm.trans old
    obtain ⟨bs, file, _, valid⟩ := reachable.retained lock
    refine ⟨⟨l, x, bs⟩, (mem_cache w inbox _).mpr ?_, le_rfl⟩
    exact ⟨sent.delivered i hi l x bs lock file, prior, valid⟩

variable (s : Inputs C height) {S P D : ℕ}

theorem favorable (proposer : w.start % 4 ∈ w.ids) (fresh : Fresh w) (cover : Covers w inbox)
    (kept : Retains w.observed s.observed) (h : Service (run w inbox s) S P D) :
    (run w inbox s).Favorable S P D where
  proposer_mem := proposer
  sorted := w.sorted
  quorum := three_of_four (by rw [w.roster, Finset.card_range]) w.unit w.registered
    w.sorted.nodup w.three
  encodable := lt_of_le_of_lt (Nat.le_add_right _ 3) w.room
  accepted := h.accepted
  fresh := fresh
  compatible := compatible w inbox s cover kept
  authenticPV := h.authenticPV
  authenticPC := h.authenticPC
  entered := h.entered
  proposal := h.proposal
  received := h.received
  processing := h.processing
  delivery := h.delivery
  finalCheck := h.finalCheck
  expiry := h.expiry

/-- The one-round clock starts at entry into this actual round. Coverage is
a condition on the proposer's inbox when it chooses its offer. -/
theorem progress (proposer : w.start % 4 ∈ w.ids) (fresh : Fresh w) (cover : Covers w inbox)
    (kept : Retains w.observed s.observed) (h : Service (run w inbox s) S P D) :
    let a := run w inbox s
    ∀ i ∈ w.ids, a.finishAt i ≤ budget S P D ∧ a.finishAt i < s.time.expiry i ∧
      check C height s.observed w.start .prevote a.block.val (a.prevotes i) = true ∧
      check C height s.observed w.start .precommit a.block.val (a.precommits i) = true ∧
      a.decision i = some a.block.val :=
  (favorable w inbox s proposer fresh cover kept h).progress

/-- Among two successive rotating proposers at least one belongs to the
triple. This counting fact alone gives neither fresh slots nor coverage. -/
theorem one_of_two : w.start % 4 ∈ w.ids ∨ (w.start + 1) % 4 ∈ w.ids := by
  by_contra neither
  push Not at neither
  have old := w.registered
  rw [w.roster] at old
  have first : w.start % 4 ∉ w.ids.toFinset := by simpa using neither.1
  have second : (w.start + 1) % 4 ∉ insert (w.start % 4) w.ids.toFinset := by
    simp only [Finset.mem_insert, List.mem_toFinset, not_or]
    exact ⟨by omega, neither.2⟩
  have sub : insert ((w.start + 1) % 4) (insert (w.start % 4) w.ids.toFinset) ⊆ Finset.range 4 :=
    Finset.insert_subset (Finset.mem_range.mpr (by omega))
      (Finset.insert_subset (Finset.mem_range.mpr (by omega)) old)
  have impossible := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem second, Finset.card_insert_of_notMem first,
    List.toFinset_card_of_nodup w.sorted.nodup, w.three, Finset.card_range] at impossible
  contradiction

end HomotopicalEncryption.Protocol.Consensus.RoundProposal
