module

public import Proximity.MCA.TripleUnionThreshold
public import Proximity.MCA.RealThreshold
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! # Exact MCA threshold for the length-32 half-rate subgroup code -/

set_option autoImplicit false

namespace ProximityCoding.MCA.LengthThirtyTwo

open BlockCode

noncomputable section

abbrev BaseField := ZMod 8737

theorem base_prime : Nat.Prime 8737 := by norm_num

instance basePrimeFact : Fact (Nat.Prime 8737) := ⟨base_prime⟩

abbrev RSField := GaloisField 8737 10

instance fieldFintype : Fintype RSField := Fintype.ofFinite _

theorem card_RSField : Fintype.card RSField = 8737 ^ 10 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 8737 10 (by decide)

theorem budget_eq_seven : Fintype.card RSField / 2 ^ 128 = 7 := by
  rw [card_RSField]
  decide

/-- An explicit generator for the base-field evaluation subgroup. -/
def rootUnit : BaseFieldˣ := Units.mk0 1132 (by decide)

theorem rootUnit_order : orderOf rootUnit = 32 := by
  rw [← orderOf_units]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 4)
  · change (1132 : BaseField) ^ 16 ≠ 1
    decide
  · change (1132 : BaseField) ^ 32 = 1
    decide

/-- Embed the powers of the order-32 root into the challenge field. -/
def evaluationDomain : ReedSolomon.EvaluationDomain RSField (Fin 32) where
  point i := algebraMap BaseField RSField (↑(rootUnit ^ (i : ℕ)) : BaseField)
  injective_point := by
    intro i j equal
    have powers : rootUnit ^ i.val = rootUnit ^ j.val :=
      Units.ext ((algebraMap BaseField RSField).injective equal)
    have indices := pow_eq_pow_iff_modEq.mp powers
    rw [rootUnit_order] at indices
    exact Fin.ext (by
      unfold Nat.ModEq at indices
      simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using indices)

def parameters : ReedSolomon.Parameters RSField (Fin 32) where
  domain := evaluationDomain
  degreeBound := 16

theorem worstBadCount_six : parameters.toBlockCode.worstBadCount 6 = 7 :=
  parameters.worstBadCount_eq_succ_of_triple_union_border (r := 6)
    (by decide) (by decide) (by decide) (by decide)

private theorem thresholdCertificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 32))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 6 :=
  parameters.pairMCAExactGridCertificate_of_triple_union_budget
    (by decide) (by decide) (by decide) (by decide) budget_eq_seven

theorem pairMCA_secure_128_six : parameters.toBlockCode.PairMCASecureAtBits 128 6 :=
  thresholdCertificate.good

theorem not_pairMCA_secure_128_seven : ¬ parameters.toBlockCode.PairMCASecureAtBits 128 7 :=
  thresholdCertificate.next_unsafe

/-- Count six is the last safe radius and count seven the first unsafe one. -/
theorem pairMCA_exact_128_bit_threshold :
    parameters.toBlockCode.pairMCAGreatestSafe 128 = (6 : WithBot ℕ) ∧
      parameters.toBlockCode.pairMCAFirstUnsafe 128 = (7 : WithTop ℕ) :=
  ⟨thresholdCertificate.greatestSafe_eq, thresholdCertificate.firstUnsafe_eq⟩

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((7 : ℝ) / 32) := by
  simpa only [relativeRadius, Fintype.card_fin, show (6 : ℕ) + 1 = 7 by decide, Nat.cast_ofNat] using
    parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
      (by decide) pairMCA_secure_128_six not_pairMCA_secure_128_seven

end
end ProximityCoding.MCA.LengthThirtyTwo
