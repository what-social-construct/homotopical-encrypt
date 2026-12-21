module

public import Protocol.Consensus.RoundReplay

@[expose] public section

/-!
# Agreement of certified target lists

Compare two lists following the same height offset under one committee. At
each shared height the signatures and all their justifications must belong
to one observation table with a common checked replay trace. Different
heights can have different tables. No trace is required beyond the shorter
list. Each certificate may use its own round and subset of the roster.

The conclusion is equality of complete original vote targets. It does not
identify certificate bytes, derive the supplied history pins, establish the
validity of links between successive blocks, or infer equality of archive
bytes from equal digests. Those are separate storage and execution checks.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.CertifiedPrefix

open RoundBallot (Verified check)
open ValidatorRegistry (Ballot)

/-- The first target follows the checkpoint at `offset`, with no skipped heights. -/
def Certified (C : Committee ℕ) (observed : ℕ → Verified) (offset : ℕ)
    (targets : List VoteTarget) : Prop :=
  ∀ (i : ℕ) (_ : i < targets.length), ∃ (round : ℕ) (shares : List Ballot),
    check C (offset + 1 + i) (observed (offset + 1 + i)) round .precommit targets[i] shares = true

/-- At a shared height, both certificates must be explained by the same
honest journals and fault assignment, including the intervening prevotes. -/
def SharedTraces (C : Committee ℕ) (observed : ℕ → Verified) (offset count : ℕ) : Prop :=
  ∀ i, i < count → Nonempty (RoundReplay.Trace C (offset + 1 + i) (observed (offset + 1 + i)))

variable {C : Committee ℕ} {observed : ℕ → Verified} {offset : ℕ} {xs ys : List VoteTarget}

theorem common_prefix (left : Certified C observed offset xs)
    (right : Certified C observed offset ys)
    (traces : SharedTraces C observed offset (min xs.length ys.length)) :
    xs.take (min xs.length ys.length) = ys.take (min xs.length ys.length) := by
  apply List.ext_getElem
  · simp only [List.length_take]
    omega
  · intro i first second
    simp only [List.length_take] at first second
    obtain ⟨trace⟩ := traces i (by omega)
    obtain ⟨_, _, a⟩ := left i (by omega)
    obtain ⟨_, _, b⟩ := right i (by omega)
    simp only [List.getElem_take]
    exact RoundReplay.checked_agreement trace a b

theorem isPrefix_of_length_le (left : Certified C observed offset xs)
    (right : Certified C observed offset ys)
    (traces : SharedTraces C observed offset (min xs.length ys.length))
    (le : xs.length ≤ ys.length) : xs <+: ys := by
  have common := common_prefix left right traces
  rw [min_eq_left le, List.take_length] at common
  exact ⟨ys.drop xs.length, (congrArg (· ++ ys.drop xs.length) common).trans
    (List.take_append_drop xs.length ys)⟩

theorem eq_of_length_eq (left : Certified C observed offset xs)
    (right : Certified C observed offset ys)
    (traces : SharedTraces C observed offset (min xs.length ys.length))
    (same : xs.length = ys.length) : xs = ys := by
  have common := common_prefix left right traces
  rw [min_eq_left same.le, List.take_length, same, List.take_length] at common
  exact common

end HomotopicalEncryption.Protocol.Consensus.CertifiedPrefix
