module

public import Proximity.MCA.AnchoredHitCover
public import Proximity.MCA.EightPointSecants
public import Proximity.MCA.EightPointNine
public import Proximity.MCA.FourLabelSecants
public import Proximity.MCA.ResidualThresholds

@[expose] public section

/-! # The four-error MCA threshold for eight-site repetition codes -/

set_option autoImplicit false

namespace ProximityCoding

open BlockCode

namespace ReedSolomon.Parameters

variable {F : Type*} [Field F] [Fintype F]

/-- The six-secant construction attains the uniform incidence bound in every
field admitting eight distinct evaluation sites. -/
theorem worstBadCount_four_eq_six_of_degree_one
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) :
    P.toBlockCode.worstBadCount 4 = 6 :=
  le_antisymm ((P.toBlockCode.worstBadCount_le_iff 4 6).mpr
    (P.badChallengeSet_four_le_six_of_degree_one degreeOne))
    (P.six_le_worstBadCount_four_of_degree_one degreeOne)

/-- Three fixed bad challenges leave at most three additional marks, and the
maximum dimension is attained on a single received line. -/
theorem anchoredHitCocycles_four_sharp [DecidableEq F]
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) :
    (∀ L A, A ⊆ P.toBlockCode.badChallengeSet 4 L → A.card = 3 →
      Module.finrank F (P.toBlockCode.anchoredHitCocycles 4 L A) ≤ 3) ∧
    ∃ L A, A ⊆ P.toBlockCode.badChallengeSet 4 L ∧ A.card = 3 ∧
      Module.finrank F (P.toBlockCode.anchoredHitCocycles 4 L A) = 3 := by
  have six := P.worstBadCount_four_eq_six_of_degree_one degreeOne
  constructor
  · intro L A sub size
    rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq, Finset.card_sdiff_of_subset sub]
    have bound := P.toBlockCode.badChallengeSet_card_le_worstBadCount 4 L
    omega
  · obtain ⟨L, maximal⟩ := P.toBlockCode.exists_badChallengeSet_card_eq_worstBadCount 4
    obtain ⟨A, sub, size⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (P.toBlockCode.badChallengeSet 4 L).card by omega)
    refine ⟨L, A, sub, size, ?_⟩
    rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq, Finset.card_sdiff_of_subset sub]
    omega

private theorem secure_iff_count_le_budget (P : Parameters F (Fin 8)) (bits r : ℕ) :
    P.toBlockCode.PairMCASecureAtBits bits r ↔
      P.toBlockCode.worstBadCount r ≤ Fintype.card F / 2 ^ bits := by
  unfold PairMCASecureAtBits
  rw [Nat.mul_comm, Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ bits)]

/-- Budgets of four or five have last safe count three. -/
theorem eightPoint_certificate_of_budget_four_or_five
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) (bits : ℕ)
    (lower : 4 ≤ Fintype.card F / 2 ^ bits) (upper : Fintype.card F / 2 ^ bits ≤ 5) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (P.toBlockCode.PairMCASecureAtBits bits) 3 := by
  have three := P.worstBadCount_eq_succ_of_triple_union_border (r := 3)
    (by omega) (by decide) (by rw [degreeOne]; decide) (by decide)
  apply P.toBlockCode.pairMCAExactGridCertificate (by decide)
  · exact (secure_iff_count_le_budget P bits 3).mpr (three.le.trans lower)
  · rw [secure_iff_count_le_budget, P.worstBadCount_four_eq_six_of_degree_one degreeOne]
    omega

/-- A budget of six has last safe count four over every prescribed domain. -/
theorem eightPoint_certificate_of_budget_six
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) (bits : ℕ)
    (budget : Fintype.card F / 2 ^ bits = 6) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (P.toBlockCode.PairMCASecureAtBits bits) 4 := by
  have sites := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
  rw [Fintype.card_fin] at sites
  obtain ⟨x, distinct, sums⟩ := MCA.RepeatedDirections.exists_four_labels (F := F) (by omega)
  have five := MCA.RepeatedDirections.seven_bad_of_four_labels P degreeOne x distinct sums
  apply P.toBlockCode.pairMCAExactGridCertificate (by decide)
  · rw [secure_iff_count_le_budget, P.worstBadCount_four_eq_six_of_degree_one degreeOne, budget]
  · rw [secure_iff_count_le_budget, budget]
    exact Nat.not_le_of_lt five

/-- At 128 bits the nine-hit witness gives the same crossing throughout
the field-budget window from six through eight. -/
theorem eightPoint_128_certificate_of_budget_six_to_eight
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1)
    (lower : 6 ≤ Fintype.card F / 2 ^ 128) (upper : Fintype.card F / 2 ^ 128 ≤ 8) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (P.toBlockCode.PairMCASecureAtBits 128) 4 := by
  have size : 15 ≤ Fintype.card F := by omega
  have nine := P.nine_le_worstBadCount_five_of_card degreeOne size
  apply P.toBlockCode.pairMCAExactGridCertificate (by decide)
  · rw [secure_iff_count_le_budget, P.worstBadCount_four_eq_six_of_degree_one degreeOne]
    exact lower
  · rw [secure_iff_count_le_budget]
    change ¬ P.toBlockCode.worstBadCount 5 ≤ Fintype.card F / 2 ^ 128
    omega

end ReedSolomon.Parameters

namespace MCA.LengthEightBudgetSix

noncomputable section

abbrev RSField := LengthSixteenQuarter.RSField

/-- The even powers in the order-sixteen subgroup over the field of size 17^32. -/
def parameters : ReedSolomon.Parameters RSField (Fin 8) where
  domain := {
    point := fun i => LengthSixteenQuarter.evaluationDomain.point ⟨2 * i.val, by omega⟩
    injective_point := by
      intro i j equal
      have indices := congrArg Fin.val (LengthSixteenQuarter.evaluationDomain.injective_point equal)
      change 2 * i.val = 2 * j.val at indices
      exact Fin.ext (by omega) }
  degreeBound := 1

theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 4 :=
  parameters.eightPoint_certificate_of_budget_six rfl 128 LengthSixteenQuarter.budget_eq_six

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((5 : ℝ) / 8) := by
  simpa [relativeRadius] using parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end
end MCA.LengthEightBudgetSix

end ProximityCoding
