module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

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

/-- The distance has a constant residual plus the squared coefficient error scaled by `d+1`. -/
theorem squaredCost_eq_residual_add_error (w : Fin cols → ℤ) :
    squaredCost A d a key masked w =
      (a : ℝ)^2 + (d : ℝ) * (d + 1) * cols +
        (1 + (d : ℝ)) * ∑ i, ((center d key masked i : ℝ) - (w i : ℝ))^2 := by
  sorry

/-- For positive scale, every other integer coefficient vector costs at least `d+1` more. -/
theorem cost_gap (positive : 0 < d) {w : Fin cols → ℤ}
    (different : w ≠ center d key masked) :
    squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) ≤
      squaredCost A d a key masked w := by
  sorry

/-- In positive dimension, some different integer vector realizes the gap exactly. -/
theorem cost_gap_attained (i : Fin cols) :
    ∃ w : Fin cols → ℤ, w ≠ center d key masked ∧
      squaredCost A d a key masked w =
        squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.Residual
