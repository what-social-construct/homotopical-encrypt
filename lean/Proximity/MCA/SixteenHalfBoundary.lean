module

public import Proximity.MCA.DisjointBorder
public import Proximity.MCA.LengthSixteenOverlap
public import Proximity.MCA.ResidualThresholds
public import Proximity.MCA.SquarePullback

@[expose] public section

/-! # The half-rate, order-sixteen subgroup at the six-challenge budget -/

set_option autoImplicit false

namespace ProximityCoding

open BlockCode

namespace ReedSolomon.Parameters

/-- At the first disjoint-support shell, a line with more than `r+1` bad
challenges uses `r` separate coordinates for every bad challenge. -/
theorem worstBadCount_le_max_of_disjoint_border
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] (P : Parameters F ι)
    (degreePositive : 0 < P.degreeBound) {r : ℕ} (radiusPositive : 0 < r)
    (border : P.degreeBound + 3 * r = Fintype.card ι + 1) :
    P.toBlockCode.worstBadCount r ≤ max (r + 1) (Fintype.card ι / r) := by
  classical
  apply (P.toBlockCode.worstBadCount_le_iff r _).mpr
  intro L
  let t := (P.toBlockCode.badChallengeSet r L).card
  by_cases exceeds : r + 1 < t
  · obtain ⟨_, E, _, apart, hits⟩ := P.exists_disjoint_badSupports_of_border
      degreePositive border L exceeds (le_refl t) (by omega)
    have disjoint : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint E :=
      fun _ _ _ _ different => apart different
    have packing := Finset.card_le_univ (Finset.univ.biUnion E)
    rw [Finset.card_biUnion disjoint] at packing
    have size (i : Fin t) : (E i).card = r := (hits i).1
    have count : t * r ≤ Fintype.card ι := by simpa [size] using packing
    exact ((Nat.le_div_iff_mul_le radiusPositive).mpr count).trans (le_max_right _ _)
  · exact (le_of_not_gt exceeds).trans (le_max_left _ _)

end ReedSolomon.Parameters

namespace MCA.SixteenHalfBoundary

abbrev RSField := LengthSixteenQuarter.RSField

noncomputable abbrev parameters := LengthSixteenOverlap.parametersOver RSField

variable {F : Type*} [Field F] [Fintype F]

/-- Six distinct bad challenges at radius three would require eighteen
sites. This safe-side estimate holds for every prescribed [16,8] domain. -/
theorem worstBadCount_three_le_five (P : ReedSolomon.Parameters F (Fin 16))
    (degree : P.degreeBound = 8) : P.toBlockCode.worstBadCount 3 ≤ 5 :=
  P.worstBadCount_le_max_of_disjoint_border (by omega) (by decide) (by rw [degree]; decide)

private theorem certificate_of_seven (P : ReedSolomon.Parameters F (Fin 16))
    (degree : P.degreeBound = 8) (seven : 7 ≤ P.toBlockCode.worstBadCount 4)
    (bits : ℕ) (lower : 5 ≤ Fintype.card F / 2 ^ bits) (upper : Fintype.card F / 2 ^ bits ≤ 6) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (P.toBlockCode.PairMCASecureAtBits bits) 3 := by
  have power : 0 < (2 : ℕ) ^ bits := by positivity
  apply P.toBlockCode.pairMCAExactGridCertificate (by decide)
  · unfold PairMCASecureAtBits
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le power).mp ((worstBadCount_three_le_five P degree).trans lower)
  · unfold PairMCASecureAtBits
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le power]
    change ¬ P.toBlockCode.worstBadCount 4 ≤ Fintype.card F / 2 ^ bits
    omega

/-- A five- or six-challenge budget on this subgroup is safe at count
three and fails at count four over every extension of the base field. -/
theorem certificate_of_budget_five_or_six [Algebra (ZMod 17) F] (bits : ℕ)
    (lower : 5 ≤ Fintype.card F / 2 ^ bits) (upper : Fintype.card F / 2 ^ bits ≤ 6) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      ((LengthSixteenOverlap.parametersOver F).toBlockCode.PairMCASecureAtBits bits) 3 :=
  certificate_of_seven _ rfl (SquarePullback.seven_le_worstBadCount F) bits lower upper

theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 3 :=
  certificate_of_budget_five_or_six 128
    (by rw [LengthSixteenQuarter.budget_eq_six]; decide) LengthSixteenQuarter.budget_eq_six.le

theorem pairMCA_exact_128_bit_threshold :
    parameters.toBlockCode.pairMCAGreatestSafe 128 = (3 : WithBot ℕ) ∧
      parameters.toBlockCode.pairMCAFirstUnsafe 128 = (4 : WithTop ℕ) :=
  ⟨pairMCA_128_certificate.greatestSafe_eq, pairMCA_128_certificate.firstUnsafe_eq⟩

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((1 : ℝ) / 4) := by
  have endpoint : relativeRadius (ι := Fin 16) (3 + 1) = (1 : ℝ) / 4 := by
    norm_num [relativeRadius]
  rw [← endpoint]
  exact parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end MCA.SixteenHalfBoundary

end ProximityCoding
