module

public import Proximity.MCA.AnchoredHitCover
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-! # The vanishing polynomial of the residual challenges on one received line -/

set_option autoImplicit false

namespace ProximityCoding.BlockCode

open Polynomial

variable {ι F : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- Each distinct residual challenge contributes one factor, regardless of how
many supports witness it. The empty image has polynomial one. -/
noncomputable def anchoredEliminant (C : BlockCode ι F) (r : ℕ)
    (L : AffineLine ι F) (A : Finset F) : Polynomial F :=
  ∏ γ ∈ C.anchoredResidualHitCover r L A, (X - Polynomial.C γ)

theorem anchoredEliminant_monic (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (A : Finset F) :
    (C.anchoredEliminant r L A).Monic :=
  monic_prod_X_sub_C id _

theorem anchoredEliminant_separable (C : BlockCode ι F) (r : ℕ)
    (L : AffineLine ι F) (A : Finset F) : (C.anchoredEliminant r L A).Separable :=
  (separable_prod_X_sub_C_iff' (f := id)).mpr (fun _ _ _ _ eq => eq)

theorem anchoredEliminant_eval_eq_zero_iff (C : BlockCode ι F) (r : ℕ)
    (L : AffineLine ι F) (A : Finset F) (γ : F) :
    (C.anchoredEliminant r L A).eval γ = 0 ↔ γ ∈ C.anchoredResidualHitCover r L A := by
  simp [anchoredEliminant, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem natDegree_anchoredEliminant (C : BlockCode ι F) (r : ℕ)
    (L : AffineLine ι F) (A : Finset F) :
    (C.anchoredEliminant r L A).natDegree = Module.finrank F (C.anchoredHitCocycles r L A) := by
  rw [finrank_anchoredHitCocycles]
  exact natDegree_finsetProd_X_sub_C_eq_card _ id

/-- A proposed polynomial vanishes on the residual image exactly when it is
a multiple of the canonical image polynomial. -/
theorem anchoredEliminant_dvd_iff (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F)
    (A : Finset F) (p : Polynomial F) :
    C.anchoredEliminant r L A ∣ p ↔ ∀ γ ∈ C.anchoredResidualHitCover r L A, p.eval γ = 0 := by
  by_cases zero : p = 0
  · simp [zero]
  let S := C.anchoredResidualHitCover r L A
  change (S.val.map (fun γ => X - Polynomial.C γ)).prod ∣ p ↔ _
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots zero, Finset.val_le_iff_val_subset]
  simp only [Multiset.subset_iff, Finset.mem_val, mem_roots zero, IsRoot.def, S]

/-- The certificate polynomial can be supplied by any method that proves
its vanishing on the actual residual marks. -/
theorem finrank_anchoredHitCocycles_le_natDegree_of_vanishing
    (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (A : Finset F) {p : Polynomial F}
    (nonzero : p ≠ 0) (vanishes : ∀ γ ∈ C.anchoredResidualHitCover r L A, p.eval γ = 0) :
    Module.finrank F (C.anchoredHitCocycles r L A) ≤ p.natDegree := by
  rw [← C.natDegree_anchoredEliminant]
  exact (C.anchoredEliminant_monic r L A).natDegree_le_of_dvd nonzero
    ((C.anchoredEliminant_dvd_iff r L A p).mpr vanishes)

/-- On a fixed line and triple of bad anchors, all support patches use the
same polynomial. Its roots may include marks outside the residual image. -/
theorem worstBadCount_le_iff_anchored_vanishing_polynomials
    (C : BlockCode ι F) (r T : ℕ) (three : 3 ≤ T) :
    C.worstBadCount r ≤ T ↔ ∀ (L : AffineLine ι F) (A : Finset F),
      A ⊆ C.badChallengeSet r L → A.card = 3 →
      ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ T - 3 ∧
        ∀ E ∈ boundedSupports ι r, ∀ γ ∈ C.supportHitChart L E \ A, p.eval γ = 0 := by
  rw [C.worstBadCount_le_iff_anchoredResidualHitCover_le r T three]
  constructor
  · intro bound L A sub size
    refine ⟨C.anchoredEliminant r L A, (C.anchoredEliminant_monic r L A).ne_zero, ?_, ?_⟩
    · rw [C.natDegree_anchoredEliminant, finrank_anchoredHitCocycles]
      exact bound L A sub size
    · intro E allowed γ hit
      exact (C.anchoredEliminant_eval_eq_zero_iff r L A γ).mpr
        (Finset.mem_biUnion.mpr ⟨E, allowed, hit⟩)
  · intro cert L A sub size
    obtain ⟨p, nonzero, small, vanishes⟩ := cert L A sub size
    rw [← finrank_anchoredHitCocycles]
    apply le_trans (C.finrank_anchoredHitCocycles_le_natDegree_of_vanishing r L A nonzero ?_) small
    intro γ hit
    obtain ⟨E, allowed, member⟩ := Finset.mem_biUnion.mp hit
    exact vanishes E allowed γ member

end ProximityCoding.BlockCode
