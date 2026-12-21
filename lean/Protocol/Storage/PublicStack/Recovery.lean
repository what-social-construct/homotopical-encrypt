module

public import Protocol.Storage.PublicStack.HistoryIndex

@[expose] public section

/-!
# Which operation may recover a checked extension?

The active history, the local checkpoint and the expected checkpoint
name canonical history roots. These strings only select a verification
path. Neither branch acknowledges a request until its evidence checks
succeed. The executable uses this choice under the replica's writer lock.

For one fixed request, count atomic changes of the active pointer and
acknowledgments separately. Interruptions can occur on either side of
publication. This model assumes an atomic pointer change, intact retained
objects and no other writer changing the tip between attempts. It makes
no claim about power loss, proof verification or filesystem durability.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.Recovery

inductive Action where
  | checkTarget
  | checkExtension
  | refuse
  deriving DecidableEq, Repr

def choose (active prior target : String) : Action :=
  if prior = target then .refuse
  else if active = target then .checkTarget
  else if active = prior then .checkExtension
  else .refuse

variable {active prior target : String}

@[simp] theorem checkTarget_iff :
    choose active prior target = .checkTarget ↔ active = target ∧ prior ≠ target := by
  unfold choose
  split_ifs <;> simp_all

@[simp] theorem checkExtension_iff :
    choose active prior target = .checkExtension ↔ active = prior ∧ prior ≠ target := by
  unfold choose
  split_ifs <;> simp_all
  grind

@[simp] theorem refuse_iff :
    choose active prior target = .refuse ↔
      prior = target ∨ (active ≠ prior ∧ active ≠ target) := by
  unfold choose
  split_ifs <;> simp_all

/-- The comparison performed when reopening an already active target
requires the same proper prefix as a first publication. -/
theorem strict_prefix {old new : HistoryIndex.Roots}
    (checked : ∃ rest, HistoryIndex.continuation old new = some rest ∧ rest ≠ []) :
    new.take old.length = old ∧ old.length < new.length := by
  obtain ⟨rest, h, nonempty⟩ := checked
  rw [(HistoryIndex.continuation_eq_some_iff ..).mp h]
  simp [List.length_pos_iff, nonempty]

/-- One request starts at its independently checked predecessor. A stop
before publication leaves the active root alone, even if evidence has been
staged. A stop after publication loses the response but counts the write.
A successful target check issues a reply without writing the pointer. -/
inductive Attempts (prior target : String) : String → Nat → Nat → Prop
  | start : Attempts prior target prior 0 0
  | unchanged {a writes replies} (prev : Attempts prior target a writes replies) :
      Attempts prior target a writes replies
  | lost {a writes replies} (prev : Attempts prior target a writes replies)
      (allowed : choose a prior target = .checkExtension) :
      Attempts prior target target (writes + 1) replies
  | published {a writes replies} (prev : Attempts prior target a writes replies)
      (allowed : choose a prior target = .checkExtension) :
      Attempts prior target target (writes + 1) (replies + 1)
  | confirmed {a writes replies} (prev : Attempts prior target a writes replies)
      (allowed : choose a prior target = .checkTarget) :
      Attempts prior target a writes (replies + 1)

variable {writes replies : Nat}

theorem Attempts.invariant (run : Attempts prior target active writes replies) :
    (active = prior ∧ writes = 0 ∧ replies = 0) ∨
    (active = target ∧ writes = 1 ∧ prior ≠ target) := by
  induction run with
  | start => exact .inl ⟨rfl, rfl, rfl⟩
  | unchanged _ ih => exact ih
  | lost _ allowed ih | published _ allowed ih =>
    obtain ⟨eq, distinct⟩ := checkExtension_iff.mp allowed
    rcases ih with h | h
    · exact .inr ⟨rfl, by rw [h.2.1], distinct⟩
    · exact (distinct (eq.symm.trans h.1)).elim
  | confirmed _ allowed ih =>
    obtain ⟨eq, distinct⟩ := checkTarget_iff.mp allowed
    rcases ih with h | h
    · exact (distinct (h.1.symm.trans eq)).elim
    · exact .inr h

theorem Attempts.at_most_once (run : Attempts prior target active writes replies) :
    writes ≤ 1 := by
  rcases run.invariant with h | h <;> simp [h.2.1]

theorem Attempts.acknowledged (run : Attempts prior target active writes replies)
    (someReply : 0 < replies) :
    active = target ∧ writes = 1 ∧ choose active prior target = .checkTarget := by
  rcases run.invariant with h | h
  · exact (Nat.ne_of_gt someReply h.2.2).elim
  · exact ⟨h.1, h.2.1, checkTarget_iff.mpr ⟨h.1, h.2.2⟩⟩

/-- A lost reply admits a read-only confirmation, even if the download
has since disappeared. The executable still checks the full local history. -/
theorem lost_then_confirmed (distinct : prior ≠ target) :
    Attempts prior target target 1 1 :=
  .confirmed (.lost .start (checkExtension_iff.mpr ⟨rfl, distinct⟩))
    (checkTarget_iff.mpr ⟨rfl, distinct⟩)

example : choose "height3" "height1" "height2" = .refuse := by decide
example : choose "height2" "height2" "height2" = .refuse := by decide

end HomotopicalEncryption.Protocol.Storage.PublicStack.Recovery
