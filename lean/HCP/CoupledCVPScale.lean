module

public import HCP.CoupledCVPLift
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-!
# An input-derived integer scale for the coupled CVP lift

The entries of a source minimizer are bounded by Cramer's rule for the
integer Gram matrix. The scale itself only uses sums, products, factorial
and powers of natural numbers and does not compute any minors.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HomotopicalEncryption.HCP.CoupledCVPLift

open Sheaf HCPCoupledFamily

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

/-- A common bound for all basis and target entries and the cost at zero. -/
def entryHeight (G : Matrix Row Col ℤ) (t : Row → ℤ) : ℕ :=
  1 + (∑ r, ∑ c, (G r c).natAbs) + ∑ r, ((t r).natAbs + (t r).natAbs ^ 2)

/-- Each entry of a Cramer numerator for an optimal coefficient has this bound. -/
def entryBound (rows height : ℕ) : ℕ := 2 * rows * height ^ 2

def coordinateBound (rows cols height : ℕ) : ℕ :=
  cols.factorial * (entryBound rows height) ^ cols

def explicitScale (rows cols height : ℕ) : ℕ :=
  1 + cols * coordinateBound rows cols height

def scale (G : Matrix Row Col ℤ) (t : Row → ℤ) : ℕ :=
  explicitScale (Fintype.card Row) (Fintype.card Col) (entryHeight G t)

theorem scale_pos (G : Matrix Row Col ℤ) (t : Row → ℤ) : 0 < scale G t := by
  simp [scale, explicitScale]

theorem exists_source_minimizer (G : Matrix Row Col ℤ) (t : Row → ℤ) :
    ∃ z : Col → ℤ, ∀ w, sourceCost G t z ≤ sourceCost G t w := by
  let P := fun v : ℤ => ∃ z, sourceCost G t z = v
  have bounded : ∃ b : ℤ, ∀ v, P v → b ≤ v := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, ⟨z, rfl⟩, least⟩ :=
    Int.exists_least_of_bdd bounded ⟨sourceCost G t 0, (⟨0, rfl⟩ : P _)⟩
  exact ⟨z, fun w => least _ ⟨w, rfl⟩⟩

private theorem abs_sum_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (b : ℕ) (bound : ∀ i, |f i| ≤ (b : ℤ)) :
    |∑ i, f i| ≤ ((Fintype.card ι * b : ℕ) : ℤ) := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (b : ℤ) := Finset.sum_le_sum fun i _ => bound i
    _ = _ := by simp

/-- The Leibniz expansion bounds an integer determinant by the number of
permutations times the entry bound raised to the dimension. -/
theorem abs_det_le_factorial_mul_pow [DecidableEq Col] (D : Matrix Col Col ℤ)
    (b : ℕ) (bound : ∀ i j, |D i j| ≤ (b : ℤ)) :
    |D.det| ≤ (( (Fintype.card Col).factorial * b ^ Fintype.card Col : ℕ) : ℤ) := by
  classical
  rw [Matrix.det_apply']
  simpa only [Fintype.card_perm, Int.cast_id] using
    abs_sum_le_card_mul (fun σ : Equiv.Perm Col =>
      (Equiv.Perm.sign σ : ℤ) * ∏ i, D (σ i) i) (b ^ Fintype.card Col) (by
        intro σ
        rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
        calc
          ∏ i, |D (σ i) i| ≤ ∏ _ : Col, (b : ℤ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => bound (σ i) i)
          _ = _ := by simp)

private theorem gram_det_ne_zero [DecidableEq Col] (G : Matrix Row Col ℤ)
    (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec) :
    (G.transpose * G).det ≠ 0 := by
  let A := G.map (Int.cast : ℤ → ℝ)
  have inj : Function.Injective (A.transpose * A).mulVec := by
    change Function.Injective (A.transpose * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr full
  have hd : (A.transpose * A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp inj))
  have castGram : (G.transpose * G).map (Int.cast : ℤ → ℝ) = A.transpose * A := by
    ext i j
    simp [A, Matrix.mul_apply]
  intro h
  apply hd
  rw [← castGram, ← Int.cast_det, h, Int.cast_zero]

private theorem input_bounds (G : Matrix Row Col ℤ) (t : Row → ℤ) :
    (∀ r c, |G r c| ≤ (entryHeight G t : ℤ)) ∧
    (∀ r, |t r| ≤ (entryHeight G t : ℤ)) ∧
    sourceCost G t 0 ≤ (entryHeight G t : ℤ) := by
  classical
  have Gsum (r : Row) : (∑ c, (G r c).natAbs) ≤ ∑ i, ∑ c, (G i c).natAbs :=
    Finset.single_le_sum (f := fun i => ∑ c, (G i c).natAbs) (by simp) (Finset.mem_univ r)
  have tsum (r : Row) : (t r).natAbs + (t r).natAbs ^ 2 ≤
      ∑ i, ((t i).natAbs + (t i).natAbs ^ 2) :=
    Finset.single_le_sum (f := fun i => (t i).natAbs + (t i).natAbs ^ 2)
      (by simp) (Finset.mem_univ r)
  constructor
  · intro r c
    have h : (G r c).natAbs ≤ ∑ j, (G r j).natAbs :=
      Finset.single_le_sum (f := fun j => (G r j).natAbs) (by simp) (Finset.mem_univ c)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (G r c).natAbs ≤ entryHeight G t by
      have := Gsum r
      unfold entryHeight
      omega)
  constructor
  · intro r
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (t r).natAbs ≤ entryHeight G t by
      have := tsum r
      unfold entryHeight
      omega)
  · have h : (∑ r, (t r).natAbs ^ 2) ≤ ∑ r, ((t r).natAbs + (t r).natAbs ^ 2) :=
      Finset.sum_le_sum fun r _ => Nat.le_add_left _ _
    have hc : (∑ r, (t r).natAbs ^ 2) ≤ entryHeight G t := by unfold entryHeight; omega
    have same : ((∑ r, (t r).natAbs ^ 2 : ℕ) : ℤ) = sourceCost G t 0 := by
      simp [sourceCost]
    exact same ▸ (show ((∑ r, (t r).natAbs ^ 2 : ℕ) : ℤ) ≤ (entryHeight G t : ℤ) by
      exact_mod_cast hc)

/-- Every coefficient vector whose squared cost is at most the cost of zero
has polynomial-bit coordinates for a full-column-rank integer basis. -/
theorem coordinate_le_of_cost_le_zero [DecidableEq Col] (G : Matrix Row Col ℤ)
    (t : Row → ℤ) (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (z : Col → ℤ) (within : sourceCost G t z ≤ sourceCost G t 0) (j : Col) :
    |z j| ≤ (coordinateBound (Fintype.card Row) (Fintype.card Col) (entryHeight G t) : ℤ) := by
  classical
  let H := entryHeight G t
  let R := entryBound (Fintype.card Row) H
  let B := G.transpose * G
  obtain ⟨Gle, tle, costZero⟩ := input_bounds G t
  have hH : 1 ≤ H := by dsimp [H, entryHeight]; omega
  have hHz : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have residual (r : Row) : |t r - (G *ᵥ z) r| ≤ (H : ℤ) := by
    have sq : (t r - (G *ᵥ z) r)^2 ≤ sourceCost G t z :=
      Finset.single_le_sum (f := fun r => (t r - (G *ᵥ z) r)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    exact abs_le_of_sq_le_sq ((sq.trans (within.trans costZero)).trans (by nlinarith)) (by positivity)
  have Gzle (r : Row) : |(G *ᵥ z) r| ≤ 2 * H := by
    have h := abs_sub_le (t r) 0 (t r - (G *ᵥ z) r)
    have h' : |(G *ᵥ z) r| ≤ |t r| + |t r - (G *ᵥ z) r| := by
      rw [abs_sub_comm (t r) ((G *ᵥ z) r)]
      simpa using h
    linarith [tle r, residual r]
  have Ble (a b : Col) : |B a b| ≤ (R : ℤ) := by
    have h := abs_sum_le_card_mul (fun r => G r a * G r b) (H^2) (by
      intro r
      rw [abs_mul, Nat.cast_pow, sq]
      exact mul_le_mul (Gle r a) (Gle r b) (abs_nonneg _) (by positivity))
    change |∑ r, G r a * G r b| ≤ _
    apply h.trans
    dsimp [R, entryBound]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) (Fintype.card Row)) (sq_nonneg (H : ℤ))]
  have rhsle (a : Col) : |(B *ᵥ z) a| ≤ (R : ℤ) := by
    change |((G.transpose * G) *ᵥ z) a| ≤ _
    rw [← Matrix.mulVec_mulVec]
    have h := abs_sum_le_card_mul (fun r => G r a * (G *ᵥ z) r) (2*H^2) (by
      intro r
      rw [abs_mul]
      push_cast
      calc
        |G r a| * |(G *ᵥ z) r| ≤ (H : ℤ) * (2*H) :=
          mul_le_mul (Gle r a) (Gzle r) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    change |∑ r, G r a * (G *ᵥ z) r| ≤ (R : ℤ)
    convert h using 1
    simp [R, entryBound]
    ring
  have dBound := abs_det_le_factorial_mul_pow (B.updateCol j (B *ᵥ z)) R (by
    intro i l
    by_cases h : l = j
    · subst l; simpa using rhsle i
    · simpa [Matrix.updateCol_ne h] using Ble i l)
  have cramer : (B.updateCol j (B *ᵥ z)).det = B.det * z j := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [cramer, abs_mul] at dBound
  have detpos : 0 < |B.det| := abs_pos.mpr (gram_det_ne_zero G full)
  have one : (1 : ℤ) ≤ |B.det| := by omega
  exact (show |z j| ≤ |B.det| * |z j| from
    (one_mul |z j|).symm.le.trans (mul_le_mul_of_nonneg_right one (abs_nonneg _))).trans dBound

/-- The explicit scale dominates the squared coefficient cost of every
source minimizer. -/
theorem scale_lower_bound_for_minimizer [DecidableEq Col] (G : Matrix Row Col ℤ)
    (t : Row → ℤ) (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (z : Col → ℤ) (minimizes : ∀ w, sourceCost G t z ≤ sourceCost G t w) :
    coefficientCost z < (scale G t : ℤ)^2 := by
  let C := coordinateBound (Fintype.card Row) (Fintype.card Col) (entryHeight G t)
  have each (j : Col) : (z j)^2 ≤ (C : ℤ)^2 := by
    have h : |z j| ≤ (C : ℤ) := coordinate_le_of_cost_le_zero G t full z (minimizes 0) j
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have total : coefficientCost z ≤ (Fintype.card Col : ℤ) * (C : ℤ)^2 := by
    simpa [coefficientCost] using Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  have dim : (Fintype.card Col : ℤ) ≤ (Fintype.card Col : ℤ)^2 := by
    have h : 0 ≤ (Fintype.card Col : ℤ) := by positivity
    by_cases hz : (Fintype.card Col : ℤ) = 0
    · simp [hz]
    · have : 1 ≤ (Fintype.card Col : ℤ) := by omega
      nlinarith
  have h := mul_le_mul_of_nonneg_right dim (sq_nonneg (C : ℤ))
  change coefficientCost z < ((1 + Fintype.card Col * C : ℕ) : ℤ)^2
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) (Fintype.card Col)) (Nat.cast_nonneg (α := ℤ) C)]

/-- A larger positive scale, for example a binary power-of-two majorant,
preserves the same exact search transfer. -/
theorem coefficients_solve_of_scale_le [DecidableEq Col]
    (G : Matrix Row Col ℤ) (t : Row → ℤ)
    (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (M : ℕ) (large : scale G t ≤ M) (closest : CVP.AmbientVector (Index Row Col))
    (solution : CVP.Solution (scaledInstance G t M) closest) :
    ∃ z : Col → ℤ, CVP.latticeVector (scaledInstance G t M).lattice z = closest ∧
      ∀ w, sourceCost G t z ≤ sourceCost G t w := by
  obtain ⟨z, best⟩ := exists_source_minimizer G t
  have positive : (0 : ℤ) < M := by exact_mod_cast (scale_pos G t).trans_le large
  have squares : (scale G t : ℤ)^2 ≤ (M : ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast large) 2
  exact coefficients_solve_source G t M positive z best
    ((scale_lower_bound_for_minimizer G t full z best).trans_le squares) closest solution

/-- Search transfer on the actual scaled coupled instance, with the original
explicit lattice giving full column rank. The scale and reference minimizer
are supplied by the construction. -/
theorem source_solution_of_explicit_scale [DecidableEq Col]
    (G : Matrix Row Col ℤ) (t : Row → ℤ) (L : CVP.ExplicitLattice Row Col)
    (basis_eq : ∀ r c, L.basis r c = (G r c : ℝ))
    (closest : CVP.AmbientVector (Index Row Col))
    (solution : CVP.Solution (scaledInstance G t (scale G t)) closest) :
    ∃ z : Col → ℤ,
      CVP.latticeVector (scaledInstance G t (scale G t)).lattice z = closest ∧
      CVP.Solution ⟨L, fun r => (t r : ℝ)⟩ (CVP.latticeVector L z) := by
  have basis : L.basis = G.map (Int.cast : ℤ → ℝ) := Matrix.ext basis_eq
  have full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec := basis ▸ L.basis_injective
  obtain ⟨z, best⟩ := exists_source_minimizer G t
  exact source_solution_of_scaled_solution G t L basis_eq _ (by exact_mod_cast scale_pos G t)
    z best (scale_lower_bound_for_minimizer G t full z best) closest solution

/-- Exact decision transfer for the explicit scale or a larger majorant. -/
theorem source_threshold_iff_of_scale_le [DecidableEq Col]
    (G : Matrix Row Col ℤ) (t : Row → ℤ)
    (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (M : ℕ) (large : scale G t ≤ M) (threshold : ℤ) :
    (∃ z, sourceCost G t z ≤ threshold) ↔
      ∃ z, CVP.squaredEuclideanDistance (scaledInstance G t M).target
          (CVP.latticeVector (scaledInstance G t M).lattice z) ≤
        (((M : ℤ)^2 * (threshold + 1) - 1 : ℤ) : ℝ) := by
  obtain ⟨z, best⟩ := exists_source_minimizer G t
  have small := scale_lower_bound_for_minimizer G t full z best
  have squares : (scale G t : ℤ)^2 ≤ (M : ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast large) 2
  exact source_threshold_iff_scaledDistance G t M
    (by exact_mod_cast (scale_pos G t).trans_le large) z best (small.trans_le squares) threshold

/-- The integer decision instance computed from the basis, target and cutoff. -/
theorem source_threshold_iff_explicit_scale [DecidableEq Col]
    (G : Matrix Row Col ℤ) (t : Row → ℤ)
    (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec) (threshold : ℤ) :
    (∃ z, sourceCost G t z ≤ threshold) ↔
      ∃ z, CVP.squaredEuclideanDistance (scaledInstance G t (scale G t)).target
          (CVP.latticeVector (scaledInstance G t (scale G t)).lattice z) ≤
        (((scale G t : ℤ)^2 * (threshold + 1) - 1 : ℤ) : ℝ) :=
  source_threshold_iff_of_scale_le G t full _ (le_refl _) threshold

end HomotopicalEncryption.HCP.CoupledCVPLift
