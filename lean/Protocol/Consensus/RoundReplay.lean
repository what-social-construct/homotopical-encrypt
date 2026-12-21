module

public import Protocol.Consensus.RoundBallot

@[expose] public section

/-!
# From durable reservation histories to agreement on checked certificates

One ordered journal per honest key records at most one prevote and one
precommit in each round. Missing rounds are silent. A journal can include a
reservation made before a crash even if the associated signature was never
released. Replay checks the prevote certificates needed for each precommit
and for any change from a locked target.

The observation table is the union of verified outer ballots in this
execution, including all evidence used to justify local decisions. Its
signatures must have been checked against the pinned registry. For honest
keys, their exact messages must originate in the same intact journal used
on replay. Storage durability, signing order, signature authenticity and the
correct evaluation of each candidate block are explicit runtime obligations.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundReplay

open RoundLock (AcceptedBlock LocalHistory Quorum lock)
open RoundBallot (Phase Verified message? votes check quorum_of_check)
open ValidatorRegistry (Ballot)
open Evidence.TransferCodec (Bytes encodeVoteTarget encodeVoteTarget_injective)

variable {C : Committee ℕ} {height : ℕ}

/-- The list position is the outer round. The first reservation is a
    prevote, optionally justified by a prior quorum. A precommit stores
    the same-round prevote certificate for its exact target. -/
structure Row (C : Committee ℕ) (height : ℕ) where
  prevote : Option (AcceptedBlock C height) := none
  justification : Option (ℕ × List Ballot) := none
  precommit : Option (AcceptedBlock C height × List Ballot) := none

abbrev Journal (C : Committee ℕ) (height : ℕ) := List (Row C height)

def row (j : Journal C height) (r : ℕ) : Row C height :=
  j[r]?.getD {}

def selected (j : Journal C height) (p : Phase) (r : ℕ) : Option (AcceptedBlock C height) :=
  match p with
  | .prevote => (row j r).prevote
  | .precommit => (row j r).precommit.map Prod.fst

/-- Recompute the lock strictly before this round from all prior reservations. -/
def saved (j : Journal C height) (r : ℕ) : Option (ℕ × AcceptedBlock C height) :=
  lock (selected j .precommit) r

theorem silence_retains_lock (j : Journal C height) (r : ℕ)
    (silent : selected j .precommit r = none) : saved j (r + 1) = saved j r := by
  simp [saved, lock, silent]

theorem precommit_replaces_lock (j : Journal C height) (r : ℕ) (x : AcceptedBlock C height)
    (signed : selected j .precommit r = some x) : saved j (r + 1) = some (r, x) := by
  simp [saved, lock, signed]

def prevoteOK (verify : Verified) (r : ℕ) (old : Option (ℕ × AcceptedBlock C height))
    (entry : Row C height) : Bool :=
  match entry.prevote, old with
  | some v, some (l, x) =>
    decide (encodeVoteTarget v.val = encodeVoteTarget x.val) ||
      entry.justification.any fun evidence =>
        decide (l < evidence.1 ∧ evidence.1 < r) &&
        check C height verify evidence.1 .prevote v.val evidence.2
  | _, _ => true

def precommitOK (verify : Verified) (r : ℕ) (entry : Row C height) : Bool :=
  match entry.precommit with
  | none => true
  | some (v, shares) => check C height verify r .prevote v.val shares

/-- Check the finite journal, including reservations with no delivered ballot.
    The fixed row layout makes the round and phase order unambiguous. -/
def replay (verify : Verified) (j : Journal C height) : Bool :=
  decide (j.length ≤ 2 ^ 64) && (List.range j.length).all fun r =>
    prevoteOK verify r (saved j r) (row j r) && precommitOK verify r (row j r)

theorem checked_row {verify : Verified} {j : Journal C height}
    (ok : replay verify j = true) (r : ℕ) :
    prevoteOK verify r (saved j r) (row j r) = true ∧ precommitOK verify r (row j r) = true := by
  by_cases h : r < j.length
  · exact Bool.and_eq_true_iff.mp ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2)
      r (List.mem_range.mpr h))
  · have empty : row j r = {} := by
      simp [row, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rw [empty]
    exact ⟨rfl, rfl⟩

/-- A verified outer message from an honest key must be attributable to
    a reservation in its one persistent journal for this committee and height.
    No such premise is imposed on faulty validators. -/
def Origin (verify : Verified) (j : Journal C height) (id : ℕ) : Prop :=
  ∀ msg sig, verify id msg sig = true →
    ∃ r p x, selected j p r = some x ∧ message? r p x.val = some msg

theorem selected_of_observed {verify : Verified} {j : Journal C height} {id : ℕ}
    (origin : Origin verify j id) (p : Phase) (r : ℕ) (x : AcceptedBlock C height)
    (observed : votes verify p id r x) : selected j p r = some x := by
  obtain ⟨msg, sig, expected, seen⟩ := observed
  obtain ⟨s, q, y, reserved, actual⟩ := origin msg sig seen
  obtain ⟨rfl, rfl, same⟩ := RoundBallot.message_injective expected actual
  exact reserved.trans (congrArg some (Subtype.ext same.symm))

private theorem prevote_quorum {verify : Verified} {r : ℕ} {v : AcceptedBlock C height}
    {shares : List Ballot} (verified : check C height verify r .prevote v.val shares = true) :
    Quorum C (votes verify .prevote) r v := by
  obtain ⟨x, same, quorum⟩ := quorum_of_check verified
  exact (Subtype.ext same : x = v) ▸ quorum

/-- The lock and backing obligations are consequences of replay, including
    when a validator's own precommit has not appeared in the observation table. -/
def historyOfReplay {verify : Verified} {j : Journal C height} {id : ℕ}
    (ok : replay verify j = true) (origin : Origin verify j id) :
    LocalHistory C (votes verify .prevote) (votes verify .precommit) id
      (Block := AcceptedBlock C height) where
  prevote := selected j .prevote
  precommit := selected j .precommit
  sawPrevote := selected_of_observed origin .prevote
  sawPrecommit := selected_of_observed origin .precommit
  backed := by
    intro r v chosen
    obtain ⟨⟨x, shares⟩, stored, rfl⟩ := Option.map_eq_some_iff.mp chosen
    have checked := (checked_row ok r).2
    rw [precommitOK, stored] at checked
    exact prevote_quorum checked
  respectsLock := by
    intro r v l x chosen locked
    change (row j r).prevote = some v at chosen
    change saved j r = some (l, x) at locked
    have checked := (checked_row ok r).1
    unfold prevoteOK at checked
    rw [chosen, locked] at checked
    rcases Bool.or_eq_true_iff.mp checked with same | changed
    · exact Or.inl (Subtype.ext (encodeVoteTarget_injective (of_decide_eq_true same)))
    · obtain ⟨⟨k, shares⟩, _, valid⟩ := (Option.any_eq_true ..).mp changed
      obtain ⟨between, signed⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨afterLock, beforeRound⟩ := of_decide_eq_true between
      exact Or.inr ⟨k, afterLock, beforeRound, prevote_quorum signed⟩

/-- One common set of checked histories must explain both certificates and
    all of their supporting evidence. No honest-history axiom is supplied. -/
structure Trace (C : Committee ℕ) (height : ℕ) (verify : Verified) where
  faulty : Finset ℕ
  registered : faulty ⊆ C.members
  below : 3 * C.supportWeight faulty < C.totalWeight
  journal : ℕ → Journal C height
  checked : ∀ id ∈ C.members, id ∉ faulty → replay verify (journal id) = true
  origin : ∀ id ∈ C.members, id ∉ faulty → Origin verify (journal id) id

variable {verify : Verified}

def Trace.execution (trace : Trace C height verify) :
    RoundLock.Execution C (AcceptedBlock C height) where
  prevotes := votes verify .prevote
  precommits := votes verify .precommit
  faulty := trace.faulty
  registered := trace.registered
  below := trace.below
  honest id registered good := historyOfReplay (trace.checked id registered good)
    (trace.origin id registered good)

/-- Checked precommit certificates agree on the original complete target,
    even across different outer rounds or different signed subsets. -/
theorem checked_agreement (trace : Trace C height verify) {i j : ℕ} {x y : VoteTarget}
    {first second : List Ballot}
    (left : check C height verify i .precommit x first = true)
    (right : check C height verify j .precommit y second = true) :
    x = y := by
  obtain ⟨a, ax, qa⟩ := quorum_of_check left
  obtain ⟨b, byEq, qb⟩ := quorum_of_check right
  exact ax.symm.trans ((RoundLock.committed_target_eq trace.execution qa qb).trans byEq)

end HomotopicalEncryption.Protocol.Consensus.RoundReplay
