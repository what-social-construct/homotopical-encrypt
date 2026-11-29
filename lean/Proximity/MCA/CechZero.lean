module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! # Degree-zero Čech descent for a finite point cover -/

set_option autoImplicit false

namespace ProximityCoding.Cech

variable {K α β : Type*} [Field K]

/-- A section on the disjoint union of the patches is a zero-cocycle
when its two restrictions agree at each point of overlap. -/
def zeroCocycles (projection : α → β) : Submodule K (α → K) where
  carrier := {s | ∀ a b, projection a = projection b → s a = s b}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro s t hs ht a b same
    change s a + t a = s b + t b
    rw [hs a b same, ht a b same]
  smul_mem' := by
    intro c s hs a b same
    change c • s a = c • s b
    rw [hs a b same]

/-- Compatible patch sections descend uniquely to functions on covered
points. This is the Čech equalizer for the constant coefficient on points. -/
noncomputable def zeroCocyclesEquiv (projection : α → β)
    (onto : Function.Surjective projection) : (β → K) ≃ₗ[K] zeroCocycles (K := K) projection where
  toFun s := ⟨s ∘ projection, fun _ _ same => congrArg s same⟩
  invFun s b := s.val (Classical.choose (onto b))
  left_inv s := by
    funext b
    exact congrArg s (Classical.choose_spec (onto b))
  right_inv s := by
    apply Subtype.ext
    funext a
    exact s.property _ _ (Classical.choose_spec (onto (projection a)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forgetting the patch label projects onto the finite union of patches. -/
def coverProjection [DecidableEq β] (indices : Finset α) (patch : α → Finset β) :
    (Σ i : ↥indices, ↥(patch i.val)) → ↥(indices.biUnion patch) :=
  fun p => ⟨p.2.val, Finset.mem_biUnion.mpr ⟨p.1.val, p.1.property, p.2.property⟩⟩

theorem coverProjection_surjective [DecidableEq β] (indices : Finset α)
    (patch : α → Finset β) : Function.Surjective (coverProjection indices patch) := by
  intro b
  obtain ⟨i, hi, contains⟩ := Finset.mem_biUnion.mp b.property
  exact ⟨⟨⟨i, hi⟩, ⟨b.val, contains⟩⟩, Subtype.ext rfl⟩

/-- The dimension of degree-zero compatible sections counts distinct covered
points, including when many patches contain the same point. -/
theorem finrank_zeroCocycles_coverProjection [DecidableEq β] (indices : Finset α)
    (patch : α → Finset β) :
    Module.finrank K (zeroCocycles (K := K) (coverProjection indices patch)) =
      (indices.biUnion patch).card := by
  rw [← (zeroCocyclesEquiv (K := K) (coverProjection indices patch)
    (coverProjection_surjective indices patch)).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end ProximityCoding.Cech
