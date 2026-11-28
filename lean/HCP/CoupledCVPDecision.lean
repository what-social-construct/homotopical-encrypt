module

public import HCP.CoupledCVPLift

@[expose] public section

/-!
# Integer parity-target decision for the coupled lattice

The integer verifier computes the squared distance in the graph lattice.
An extra row of subset-sum weights together with identity rows forces each
accepted coefficient to be a bit at threshold equal to the number of items.
-/

set_option autoImplicit false

open scoped BigOperators

namespace HomotopicalEncryption.HCP.CoupledCVPDecision

open CoupledCVPLift

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

/-- Integer squared distance from the parity target to the point indexed by z. -/
def cost (B : Matrix Row Col ℤ) (y : Row → ℤ) (z : Col → ℤ) : ℤ :=
  sourceCost B y z + coefficientCost z

/-- A point in the supplied graph lattice is within the squared threshold. -/
def ParityDecision (B : Matrix Row Col ℤ) (y : Row → ℤ) (threshold : ℕ) : Prop :=
  ∃ z : Col → ℤ, cost B y z ≤ threshold

/-- The integer verifier compares the squared Euclidean distance for the
actual graph lattice and unscaled parity target. -/
theorem parityDecision_iff_squaredDistance [DecidableEq Col]
    (B : Matrix Row Col ℤ) (y : Row → ℤ) (threshold : ℕ) :
    ParityDecision B y threshold ↔
      ∃ z, CVP.squaredEuclideanDistance (scaledInstance B y 1).target
        (CVP.latticeVector (scaledInstance B y 1).lattice z) ≤ (threshold : ℝ) := by
  simp only [ParityDecision, cost, squaredDistance_eq_scaledCost, one_pow, one_mul]
  constructor <;> rintro ⟨z, within⟩ <;> refine ⟨z, ?_⟩ <;> exact_mod_cast within

/-- Every accepted certificate satisfies the coordinate square bound. -/
theorem coordinate_sq_le (B : Matrix Row Col ℤ) (y : Row → ℤ) (threshold : ℕ)
    {z : Col → ℤ} (accepted : cost B y z ≤ threshold) (i : Col) :
    z i ^ 2 ≤ (threshold : ℤ) := by
  have source_nonneg : 0 ≤ sourceCost B y z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have coordinate : z i ^ 2 ≤ coefficientCost z :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  unfold cost at accepted
  omega

/-- Bounding the magnitude of every coefficient by the threshold preserves
the decision predicate, including at zero threshold. -/
theorem parityDecision_iff_bounded (B : Matrix Row Col ℤ) (y : Row → ℤ) (threshold : ℕ) :
    ParityDecision B y threshold ↔
      ∃ z : Col → ℤ, (∀ i, (z i).natAbs ≤ threshold) ∧ cost B y z ≤ threshold := by
  constructor
  · rintro ⟨z, accepted⟩
    refine ⟨z, fun i => ?_, accepted⟩
    have square := coordinate_sq_le B y threshold accepted i
    have abs_square : ((z i).natAbs : ℤ) ^ 2 ≤ (threshold : ℤ) := by simpa using square
    have natural : (z i).natAbs ^ 2 ≤ threshold := by exact_mod_cast abs_square
    exact (Nat.le_mul_self _).trans (by simpa [pow_two] using natural)
  · rintro ⟨z, _, accepted⟩
    exact ⟨z, accepted⟩

variable {n : ℕ}

/-- Subset sum on a list of natural weights, indexed by its positions. -/
def SubsetSum (weights : Fin n → ℕ) (target : ℕ) : Prop :=
  ∃ bits : Fin n → Bool, (∑ j, if bits j then weights j else 0) = target

/-- The first row holds the weights. The remaining rows form the identity. -/
def subsetSumCoupling (weights : Fin n → ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Fin.cases (fun j => (weights j : ℤ)) (fun i j => if i = j then 1 else 0)

/-- Use the subset-sum target in the weight row and one in each identity row. -/
def subsetSumTarget (n target : ℕ) : Fin (n + 1) → ℤ :=
  Fin.cases (target : ℤ) (fun _ => 1)

private def excess (z : ℤ) : ℤ := z ^ 2 + (1 - z) ^ 2 - 1

private theorem excess_nonneg (z : ℤ) : 0 ≤ excess z := by
  unfold excess
  have split : z ≤ 0 ∨ 1 ≤ z := by omega
  rcases split with h | h
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h (show z - 1 ≤ 0 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z - 1 by omega)]

private theorem excess_eq_zero_iff (z : ℤ) : excess z = 0 ↔ z = 0 ∨ z = 1 := by
  have factor : excess z = 2 * (z * (z - 1)) := by unfold excess; ring
  rw [factor, mul_eq_zero, mul_eq_zero]
  omega

private theorem subsetSum_cost (weights : Fin n → ℕ) (target : ℕ) (z : Fin n → ℤ) :
    cost (subsetSumCoupling weights) (subsetSumTarget n target) z =
      (n : ℤ) + ((target : ℤ) - ∑ j, (weights j : ℤ) * z j) ^ 2 + ∑ j, excess (z j) := by
  unfold cost sourceCost coefficientCost
  rw [Fin.sum_univ_succ]
  simp [subsetSumCoupling, subsetSumTarget, ite_mul, excess, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- The exact squared-distance inequality is equivalent to the weight
equation together with a Boolean constraint on every integer coordinate. -/
theorem subsetSum_cost_le_iff (weights : Fin n → ℕ) (target : ℕ) (z : Fin n → ℤ) :
    cost (subsetSumCoupling weights) (subsetSumTarget n target) z ≤ (n : ℤ) ↔
      (∑ j, (weights j : ℤ) * z j) = target ∧ ∀ j, z j = 0 ∨ z j = 1 := by
  rw [subsetSum_cost]
  have nonneg : 0 ≤ ∑ j, excess (z j) := Finset.sum_nonneg fun j _ => excess_nonneg (z j)
  have residual := sq_nonneg ((target : ℤ) - ∑ j, (weights j : ℤ) * z j)
  constructor
  · intro within
    have zero : ((target : ℤ) - ∑ j, (weights j : ℤ) * z j) ^ 2 = 0 := by omega
    refine ⟨?_, fun j => (excess_eq_zero_iff _).mp ?_⟩
    · exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero)).symm
    · have single := Finset.single_le_sum (fun i _ => excess_nonneg (z i)) (Finset.mem_univ j)
      have hn := excess_nonneg (z j)
      omega
  · rintro ⟨weights_eq, binary⟩
    have zero j := (excess_eq_zero_iff (z j)).mpr (binary j)
    simp [weights_eq, zero]

/-- The explicit weight/identity block converts binary subset sum into
the integer parity-target decision problem with **threshold n**. -/
theorem subsetSum_iff_parityDecision (weights : Fin n → ℕ) (target : ℕ) :
    SubsetSum weights target ↔
      ParityDecision (subsetSumCoupling weights) (subsetSumTarget n target) n := by
  classical
  constructor
  · rintro ⟨bits, sum_eq⟩
    let z : Fin n → ℤ := fun j => if bits j then 1 else 0
    refine ⟨z, (subsetSum_cost_le_iff weights target z).mpr ⟨?_, ?_⟩⟩
    · have cast_sum := congrArg (fun v : ℕ => (v : ℤ)) sum_eq
      simpa [z, mul_ite, apply_ite] using cast_sum
    · intro j
      cases h : bits j <;> simp [z, h]
  · rintro ⟨z, within⟩
    obtain ⟨sum_eq, binary⟩ := (subsetSum_cost_le_iff weights target z).mp within
    refine ⟨fun j => decide (z j = 1), ?_⟩
    have terms (j : Fin n) :
        ((if decide (z j = 1) then weights j else 0 : ℕ) : ℤ) = (weights j : ℤ) * z j := by
      rcases binary j with h | h <;> simp [h]
    exact_mod_cast (show (∑ j, ((if decide (z j = 1) then weights j else 0 : ℕ) : ℤ)) =
      (target : ℤ) by simpa only [terms] using sum_eq)

end HomotopicalEncryption.HCP.CoupledCVPDecision
