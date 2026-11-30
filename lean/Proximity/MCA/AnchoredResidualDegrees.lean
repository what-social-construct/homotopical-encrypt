module

public import Proximity.MCA.AnchoredHitCover
public import Proximity.MCA.FiniteChartResidues

@[expose] public section

/-! # Residue degrees and distinct challenges on a fixed received line -/

set_option autoImplicit false

namespace ProximityCoding.BlockCode

open MvPolynomial

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]

/-- Fix a rational realization of the anchor field `A` in the challenge
field `F`. The chart must parametrize the distinct remaining marks on the
specified line. Its points must already identify coincident marks coming
from different supports or pivot charts. -/
theorem finrank_anchoredHitCocycles_eq_residue_degree_sum
    {K A σ J : Type*} [Field K] [Field A]
    [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F]
    [Fintype J] {E : J → Type*} [∀ j, Field (E j)] [∀ j, Finite (E j)]
    [∀ j, Algebra K (E j)] [∀ j, Algebra A (E j)] [∀ j, IsScalarTower K A (E j)]
    (C : BlockCode ι F) (r : ℕ) (line : AffineLine ι F) (anchors : Finset F)
    (system : Set (MvPolynomial σ A))
    (marks : ↥(C.badChallengeSet r line \ anchors) ≃
      {x : σ → F // ∀ p ∈ system, aeval x p = 0})
    (decomposition : (MvPolynomial σ A ⧸ (Ideal.span system).radical) ≃ₐ[A] (∀ j, E j)) :
    Module.finrank F (C.anchoredHitCocycles r line anchors) =
      ∑ j, if Module.finrank K (E j) ∣ Module.finrank K F then
        Module.finrank K (E j) / Module.finrank K A else 0 := by
  rw [C.finrank_anchoredHitCocycles, C.anchoredResidualHitCover_eq]
  calc
    _ = Nat.card ↥(C.badChallengeSet r line \ anchors) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := (Nat.card_congr marks).trans
      (MCA.FiniteChartResidues.natCard_solutions_over_anchor_eq_sum
        (K := K) (L := F) system decomposition)

/-- The fixed-line count is the number of chosen bad marks plus the dimension
of the residual cover. In particular a triple of bad anchors adds three to
the residue-degree sum for any chart satisfying the preceding theorem. -/
theorem badChallengeSet_card_eq_anchors_add_finrank
    (C : BlockCode ι F) (r : ℕ) (line : AffineLine ι F) (anchors : Finset F)
    (bad : anchors ⊆ C.badChallengeSet r line) :
    (C.badChallengeSet r line).card =
      anchors.card + Module.finrank F (C.anchoredHitCocycles r line anchors) := by
  rw [C.finrank_anchoredHitCocycles, C.anchoredResidualHitCover_eq, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card bad).symm

end ProximityCoding.BlockCode
