module

public import HCP.CoupledCVPScale

@[expose] public section

/-!
# Exact rational CVP preprocessing

A positive product of input denominators clears the rational basis and
target simultaneously. It multiplies every squared cost by the same
positive square, so the integer coupled lift returns source coefficients
for the original rational lattice and target.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HomotopicalEncryption.HCP.CoupledCVPLift

open Sheaf HCPCoupledFamily

variable {Row Col : Type*} [Fintype Row] [Fintype Col]

/-- A common positive denominator, including all target and basis entries. -/
def denominatorProduct (G : Matrix Row Col ℚ) (t : Row → ℚ) : ℕ :=
  ∏ r, ((t r).den * ∏ c, (G r c).den)

def clearEntry (D : ℕ) (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)

def clearedBasis (G : Matrix Row Col ℚ) (t : Row → ℚ) : Matrix Row Col ℤ :=
  G.map (clearEntry (denominatorProduct G t))

def clearedTarget (G : Matrix Row Col ℚ) (t : Row → ℚ) (r : Row) : ℤ :=
  clearEntry (denominatorProduct G t) (t r)

theorem denominatorProduct_pos (G : Matrix Row Col ℚ) (t : Row → ℚ) :
    0 < denominatorProduct G t :=
  Finset.prod_pos fun r _ => Nat.mul_pos (t r).den_pos
    (Finset.prod_pos fun c _ => (G r c).den_pos)

theorem clearEntry_cast (D : ℕ) (q : ℚ) (divides : q.den ∣ D) :
    (clearEntry D q : ℚ) = (D : ℚ) * q := by
  have h : (D / q.den : ℕ) * q.den = D := Nat.div_mul_cancel divides
  have hq : q * (q.den : ℚ) = q.num := by
    exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den |>.symm
  simp only [clearEntry, Int.cast_mul, Int.cast_natCast]
  rw [← hq]
  have hd : ((D / q.den : ℕ) : ℚ) * q.den = D := by exact_mod_cast h
  linear_combination q * hd

private theorem target_den_dvd (G : Matrix Row Col ℚ) (t : Row → ℚ) (r : Row) :
    (t r).den ∣ denominatorProduct G t :=
  (dvd_mul_right _ _).trans
    (Finset.dvd_prod_of_mem (fun i => (t i).den * ∏ c, (G i c).den) (Finset.mem_univ r))

private theorem basis_den_dvd (G : Matrix Row Col ℚ) (t : Row → ℚ) (r : Row) (c : Col) :
    (G r c).den ∣ denominatorProduct G t :=
  (Finset.dvd_prod_of_mem (fun j => (G r j).den) (Finset.mem_univ c)).trans
    ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => (t i).den * ∏ j, (G i j).den) (Finset.mem_univ r)))

theorem clearedBasis_cast (G : Matrix Row Col ℚ) (t : Row → ℚ) (r : Row) (c : Col) :
    (clearedBasis G t r c : ℝ) = denominatorProduct G t * (G r c : ℝ) := by
  exact_mod_cast clearEntry_cast _ _ (basis_den_dvd G t r c)

theorem clearedTarget_cast (G : Matrix Row Col ℚ) (t : Row → ℚ) (r : Row) :
    (clearedTarget G t r : ℝ) = denominatorProduct G t * (t r : ℝ) := by
  exact_mod_cast clearEntry_cast _ _ (target_den_dvd G t r)

/-- Multiplying the input coordinates by the common denominator multiplies
every original squared distance by its square, including in tie cases. -/
theorem cleared_source_cost (G : Matrix Row Col ℚ) (t : Row → ℚ)
    (L : CVP.ExplicitLattice Row Col) (basis_eq : ∀ r c, L.basis r c = (G r c : ℝ))
    (z : Col → ℤ) :
    (sourceCost (clearedBasis G t) (clearedTarget G t) z : ℝ) =
      (denominatorProduct G t : ℝ)^2 *
        CVP.squaredEuclideanDistance (fun r => (t r : ℝ)) (CVP.latticeVector L z) := by
  unfold sourceCost CVP.squaredEuclideanDistance CVP.latticeVector Matrix.mulVec dotProduct
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [clearedTarget_cast, clearedBasis_cast, basis_eq, mul_assoc, ← Finset.mul_sum]
  ring

/-- The single instance supplied to the coupled oracle for rational input. -/
noncomputable def rationalScaledInstance [DecidableEq Col]
    (G : Matrix Row Col ℚ) (t : Row → ℚ) : CVP.Instance (Index Row Col) Col :=
  scaledInstance (clearedBasis G t) (clearedTarget G t)
    (scale (clearedBasis G t) (clearedTarget G t))

/-- A scale at least as large as the computed one gives the one-query
search transfer for rational inputs, including ties. -/
theorem rational_solution_of_scale_le [DecidableEq Col]
    (G : Matrix Row Col ℚ) (t : Row → ℚ) (L : CVP.ExplicitLattice Row Col)
    (basis_eq : ∀ r c, L.basis r c = (G r c : ℝ))
    (M : ℕ) (large : scale (clearedBasis G t) (clearedTarget G t) ≤ M)
    (closest : CVP.AmbientVector (Index Row Col))
    (solution : CVP.Solution (scaledInstance (clearedBasis G t) (clearedTarget G t) M) closest) :
    ∃ z : Col → ℤ,
      CVP.latticeVector (scaledInstance (clearedBasis G t) (clearedTarget G t) M).lattice z =
        closest ∧ CVP.Solution ⟨L, fun r => (t r : ℝ)⟩ (CVP.latticeVector L z) := by
  let D := denominatorProduct G t
  have positive : (0 : ℝ) < D := by exact_mod_cast denominatorProduct_pos G t
  have cleared : (clearedBasis G t).map (Int.cast : ℤ → ℝ) = (D : ℝ) • L.basis := by
    ext r c
    simpa [Matrix.smul_apply, smul_eq_mul, basis_eq] using clearedBasis_cast G t r c
  have full : Function.Injective ((clearedBasis G t).map (Int.cast : ℤ → ℝ)).mulVec := by
    intro u v same
    apply L.basis_injective
    rw [cleared, Matrix.smul_mulVec, Matrix.smul_mulVec] at same
    ext r
    exact mul_left_cancel₀ positive.ne' (congrFun same r)
  obtain ⟨z, encoded, best⟩ := coefficients_solve_of_scale_le (clearedBasis G t)
    (clearedTarget G t) full M large closest solution
  refine ⟨z, encoded, ⟨⟨z, rfl⟩, ?_⟩⟩
  rintro _ ⟨w, rfl⟩
  have h : (sourceCost (clearedBasis G t) (clearedTarget G t) z : ℝ) ≤
      (sourceCost (clearedBasis G t) (clearedTarget G t) w : ℝ) := by exact_mod_cast best w
  rw [cleared_source_cost G t L basis_eq, cleared_source_cost G t L basis_eq] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos positive)).mp h

/-- The single computed query suffices for the original rational basis
and target; the information coordinates yield a source solution. -/
theorem rational_solution_of_scaled_solution [DecidableEq Col]
    (G : Matrix Row Col ℚ) (t : Row → ℚ) (L : CVP.ExplicitLattice Row Col)
    (basis_eq : ∀ r c, L.basis r c = (G r c : ℝ))
    (closest : CVP.AmbientVector (Index Row Col))
    (solution : CVP.Solution (rationalScaledInstance G t) closest) :
    ∃ z : Col → ℤ, CVP.latticeVector (rationalScaledInstance G t).lattice z = closest ∧
      CVP.Solution ⟨L, fun r => (t r : ℝ)⟩ (CVP.latticeVector L z) :=
  rational_solution_of_scale_le G t L basis_eq _ (le_refl _) closest solution

end HomotopicalEncryption.HCP.CoupledCVPLift
