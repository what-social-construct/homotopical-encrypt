module

public import Protocol.Consensus.RoundLock

@[expose] public section

/-!
# Four unit-weight validators with a silent round

Validator 3 signs both values. The three honest validators keep the same
lock while round 1 times out. Different three-voter subsets certify the
same value in rounds 0 and 2. This is an example trace, not a liveness
argument. Booleans denote competing choices at a single height.
-/

namespace HomotopicalEncryption.Protocol.Consensus.RoundLock.Example

def four : Committee ℕ where
  digest := fun _ => 0
  epoch := 1
  members := {0, 1, 2, 3}
  votingWeight := fun _ => 1
  members_nonempty := ⟨0, by simp⟩
  member_weight_pos := by intros; decide

theorem split_falls_short : ¬ four.IsQuorum {0, 1} ∧ ¬ four.IsQuorum {2, 3} := by
  unfold Committee.IsQuorum
  decide

def choice (round : ℕ) : Option Bool :=
  if round = 0 ∨ round = 2 then some true else none

def votes (id round : ℕ) (value : Bool) : Prop :=
  id = 3 ∨ (id < 3 ∧ choice round = some value)

theorem backed {r : ℕ} {v : Bool} (selected : choice r = some v) :
    Quorum four votes r v := by
  refine ⟨{0, 1, 2}, by unfold Committee.IsQuorum; decide, ?_⟩
  intro id signed
  simp only [Finset.mem_insert, Finset.mem_singleton] at signed
  exact Or.inr ⟨by omega, selected⟩

theorem choice_true {r : ℕ} {v : Bool} (selected : choice r = some v) : v = true := by
  unfold choice at selected
  split at selected
  · exact (Option.some.inj selected).symm
  · contradiction

theorem locked_true {r l : ℕ} {x : Bool} (saved : lock choice r = some (l, x)) :
    x = true := by
  induction r with
  | zero => simp [lock] at saved
  | succ r ih =>
    cases selected : choice r with
    | none => exact ih (by simpa [lock, selected] using saved)
    | some v =>
      have h : r = l ∧ v = x := by simpa [lock, selected] using saved
      exact h.2.symm.trans (choice_true selected)

def run : Execution four Bool where
  prevotes := votes
  precommits := votes
  faulty := {3}
  registered := by decide
  below := by decide
  honest id _ good := {
    prevote := choice
    precommit := choice
    sawPrevote := fun _ _ vote => (vote.resolve_left (by simpa using good)).2
    sawPrecommit := fun _ _ vote => (vote.resolve_left (by simpa using good)).2
    backed := fun _ _ => backed
    respectsLock := fun _ _ _ _ selected saved =>
      Or.inl ((choice_true selected).trans (locked_true saved).symm) }

/-- The faulty signer supports the other value too, but cannot create
a second commit. The silent round leaves the round-zero lock in place. -/
theorem restart_with_lock :
    lock choice 2 = some (0, true) ∧
    run.precommits 3 2 false ∧ run.precommits 3 2 true ∧
    Quorum four run.precommits 0 true ∧ Quorum four run.precommits 2 true ∧
    ∀ r, ¬ Quorum four run.precommits r false := by
  have first : Quorum four run.precommits 0 true := by
    refine ⟨{0, 1, 3}, by unfold Committee.IsQuorum; decide, ?_⟩
    intro id signed
    simp only [Finset.mem_insert, Finset.mem_singleton] at signed
    rcases signed with rfl | rfl | rfl <;> simp [run, votes, choice]
  have second : Quorum four run.precommits 2 true := by
    refine ⟨{1, 2, 3}, by unfold Committee.IsQuorum; decide, ?_⟩
    intro id signed
    simp only [Finset.mem_insert, Finset.mem_singleton] at signed
    rcases signed with rfl | rfl | rfl <;> simp [run, votes, choice]
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, first, second, ?_⟩
  intro r conflict
  exact Bool.noConfusion (run.agreement first conflict)

end HomotopicalEncryption.Protocol.Consensus.RoundLock.Example
