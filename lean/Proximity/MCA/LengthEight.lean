module

public import Proximity.MCA.Syndrome.Sixteen.ThresholdField
public import Proximity.MCA.TripleUnionThreshold

@[expose] public section

/-! # Exact MCA threshold for the length-eight dimension-one subgroup code -/

set_option autoImplicit false

namespace ProximityCoding.MCA.LengthEight

open BlockCode

noncomputable section

abbrev RSField := Syndrome.Sixteen.RSField

/-- The even powers of the order-sixteen root give the order-eight domain. -/
def evaluationDomain : ReedSolomon.EvaluationDomain RSField (Fin 8) where
  point i := Syndrome.Sixteen.evaluationDomain.point ⟨2 * i.val, by omega⟩
  injective_point := by
    intro i j equal
    have indices := Syndrome.Sixteen.evaluationDomain.injective_point equal
    have doubled := congrArg Fin.val indices
    change 2 * i.val = 2 * j.val at doubled
    exact Fin.ext (by omega)

def parameters : ReedSolomon.Parameters RSField (Fin 8) where
  domain := evaluationDomain
  degreeBound := 1

theorem worstBadCount_three : parameters.toBlockCode.worstBadCount 3 = 4 :=
  parameters.worstBadCount_eq_succ_of_triple_union_border (r := 3)
    (by decide) (by decide) (by decide) (by decide)

/-- The four-challenge budget is met at count three and exceeded at count four. -/
theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 3 :=
  parameters.pairMCAExactGridCertificate_of_triple_union_budget (r := 3) (bits := 128)
    (by decide) (by decide) (by decide) (by decide) Syndrome.Sixteen.budget_eq_four

theorem pairMCA_exact_128_bit_threshold :
    parameters.toBlockCode.pairMCAGreatestSafe 128 = (3 : WithBot ℕ) ∧
      parameters.toBlockCode.pairMCAFirstUnsafe 128 = (4 : WithTop ℕ) :=
  ⟨pairMCA_128_certificate.greatestSafe_eq, pairMCA_128_certificate.firstUnsafe_eq⟩

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((1 : ℝ) / 2) := by
  have endpoint : relativeRadius (ι := Fin 8) (3 + 1) = (1 : ℝ) / 2 := by
    norm_num [relativeRadius]
  rw [← endpoint]
  exact parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end
end ProximityCoding.MCA.LengthEight
