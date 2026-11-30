module

public import HCP.CoupledSignResidual

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HomotopicalEncryption.Palomar.PaperOne.Residual

open scoped BigOperators Matrix

variable {rows cols : ℕ}

/-- The Boolean encoding of a sign, positive for true and negative for false. -/
def sign (bit : Bool) : ℤ := if bit then 1 else -1

/-- Integer coefficients of the message compatible with this key and fixed public mask. -/
def center (d : ℤ) (key masked : Fin cols → Bool) (i : Fin cols) : ℤ :=
  d * sign (key i == masked i)

/-- The squared Euclidean distance from the decoded ciphertext
`(a,0,(d+1)Aτ)` to the graph lattice point `(0,w,A diag(key) w)`.
The two sums compare the information and parity coordinates, respectively. -/
def squaredCost (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (key masked : Fin cols → Bool) (w : Fin cols → ℤ) : ℝ :=
  (a : ℝ)^2 + (∑ i, (w i : ℝ)^2) +
    ∑ r, ((((d + 1) * ∑ i, A r i * sign (masked i) : ℤ) : ℝ) -
      ∑ i, ((A r i * sign (key i) : ℤ) : ℝ) * (w i : ℝ))^2

variable (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
  (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
  (key masked : Fin cols → Bool)

include orthogonal

omit orthogonal in
private theorem squaredCost_eq_native (w : Fin cols → ℤ) :
    squaredCost A d a key masked w = HCP.CoupledSignResidual.fixedMaskCost A d a key masked w := by
  unfold HCP.CoupledSignResidual.fixedMaskCost
  rw [HCP.CoupledCVP.squaredDistance_eq_objective]
  unfold squaredCost
  change _ = (a : ℝ)^2 + (∑ i, (((0 : ℤ) : ℝ) - (w i : ℝ))^2) + _
  simp only [Int.cast_zero, zero_sub, neg_sq]
  rfl

/-- The distance has a constant residual plus the squared coefficient error scaled by `d+1`. -/
theorem squaredCost_eq_residual_add_error (w : Fin cols → ℤ) :
    squaredCost A d a key masked w =
      (a : ℝ)^2 + (d : ℝ) * (d + 1) * cols +
        (1 + (d : ℝ)) * ∑ i, ((center d key masked i : ℝ) - (w i : ℝ))^2 := by
  rw [squaredCost_eq_native A d a key masked]
  exact HCP.CoupledSignResidual.squaredDistance_fixed_mask A d a orthogonal key masked w

/-- For positive scale, every other integer coefficient vector costs at least `d+1` more. -/
theorem cost_gap (positive : 0 < d) {w : Fin cols → ℤ}
    (different : w ≠ center d key masked) :
    squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) ≤
      squaredCost A d a key masked w := by
  simp only [squaredCost_eq_native]
  exact HCP.CoupledSignResidual.cost_gap A d a orthogonal key masked positive different

/-- In positive dimension, some different integer vector realizes the gap exactly. -/
theorem cost_gap_attained (i : Fin cols) :
    ∃ w : Fin cols → ℤ, w ≠ center d key masked ∧
      squaredCost A d a key masked w =
        squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) := by
  simp only [squaredCost_eq_native]
  exact HCP.CoupledSignResidual.cost_gap_attained A d a orthogonal key masked i

end HomotopicalEncryption.Palomar.PaperOne.Residual
