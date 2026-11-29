module

public import Proximity.MCA.ResidualUnionBound
public import Proximity.MCA.LengthThirtyTwo

@[expose] public section

/-! # Exact 128-bit thresholds beyond the triple-union shell -/

set_option autoImplicit false

namespace ProximityCoding

open BlockCode

namespace ReedSolomon.Parameters

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- The residual-union bound and an adjacent cancellation line pin the
threshold when the field allows exactly r+1 bad challenges. -/
theorem pairMCAExactGridCertificate_of_residual_union
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r d bits : ℕ}
    (radius : 2 * d + 1 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + d + 1)
    (packing : 6 * Fintype.card ι + d * (r + 2) * (r + 1) < 6 * r * (r + 2))
    (room : P.degreeBound + (r + 2) ≤ Fintype.card ι)
    (budget : Fintype.card F / 2 ^ bits = r + 1) :
    FiniteThreshold.ExactGridCertificate (Fintype.card ι)
      (P.toBlockCode.PairMCASecureAtBits bits) r := by
  have powerPositive : 0 < (2 : ℕ) ^ bits := by positivity
  have fits : 2 ^ bits * (r + 1) ≤ Fintype.card F := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le powerPositive).mp budget.ge
  have exceeds : Fintype.card F < 2 ^ bits * (r + 2) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul powerPositive).mp (by rw [budget]; omega)
  have domainCard := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
  obtain ⟨L, witness⟩ := P.exists_badChallengeSet_card_ge_of_le_succ
    degreePositive (r := r + 1) (t := r + 2) le_rfl room (by omega)
  exact P.toBlockCode.pairMCAExactGridCertificate_of_countBound_and_badLine (by omega)
    (P.badChallengeSet_card_le_succ_of_residual_union degreePositive radius border packing)
    fits L (exceeds.trans_le (Nat.mul_le_mul_left _ witness))

end ReedSolomon.Parameters

namespace MCA.LengthSixteenQuarter

noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev RSField := GaloisField 17 32

instance fieldFintype : Fintype RSField := Fintype.ofFinite _

theorem card_RSField : Fintype.card RSField = 17 ^ 32 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 17 32 (by decide)

theorem budget_eq_six : Fintype.card RSField / 2 ^ 128 = 6 := by
  rw [card_RSField]
  decide

def root : (ZMod 17)ˣ := Units.mk0 3 (by decide)

private theorem root_order : orderOf root = 16 := by
  rw [← orderOf_units]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 3)
  · change (3 : ZMod 17) ^ 8 ≠ 1
    decide
  · change (3 : ZMod 17) ^ 16 = 1
    decide

/-- The full order-sixteen subgroup in the base field. -/
def evaluationDomain : ReedSolomon.EvaluationDomain RSField (Fin 16) where
  point i := algebraMap (ZMod 17) RSField (↑(root ^ i.val) : ZMod 17)
  injective_point := by
    intro i j equal
    have powers : root ^ i.val = root ^ j.val :=
      Units.ext ((algebraMap (ZMod 17) RSField).injective equal)
    have indices := pow_eq_pow_iff_modEq.mp powers
    rw [root_order] at indices
    exact Fin.ext (by
      unfold Nat.ModEq at indices
      simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using indices)

def parameters : ReedSolomon.Parameters RSField (Fin 16) where
  domain := evaluationDomain
  degreeBound := 4

theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 5 :=
  parameters.pairMCAExactGridCertificate_of_residual_union (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) budget_eq_six

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((3 : ℝ) / 8) := by
  have endpoint : relativeRadius (ι := Fin 16) (5 + 1) = (3 : ℝ) / 8 := by
    norm_num [relativeRadius]
  rw [← endpoint]
  exact parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end
end MCA.LengthSixteenQuarter

namespace MCA.LengthSixteenSixteenth

noncomputable section

abbrev RSField := LengthThirtyTwo.RSField

/-- Even powers in the order-32 subgroup give its order-sixteen subgroup. -/
def evaluationDomain : ReedSolomon.EvaluationDomain RSField (Fin 16) where
  point i := LengthThirtyTwo.evaluationDomain.point ⟨2 * i.val, by omega⟩
  injective_point := by
    intro i j equal
    have indices := LengthThirtyTwo.evaluationDomain.injective_point equal
    have doubled := congrArg Fin.val indices
    change 2 * i.val = 2 * j.val at doubled
    exact Fin.ext (by omega)

def parameters : ReedSolomon.Parameters RSField (Fin 16) where
  domain := evaluationDomain
  degreeBound := 1

theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 6 :=
  parameters.pairMCAExactGridCertificate_of_residual_union (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) LengthThirtyTwo.budget_eq_seven

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((7 : ℝ) / 16) := by
  simpa only [relativeRadius, Fintype.card_fin, show (6 : ℕ) + 1 = 7 by decide, Nat.cast_ofNat]
    using parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
      (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end
end MCA.LengthSixteenSixteenth

end ProximityCoding
