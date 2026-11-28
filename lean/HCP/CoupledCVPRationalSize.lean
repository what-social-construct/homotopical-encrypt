module

public import HCP.CoupledCVPRational
public import HCP.CoupledCVPSize

@[expose] public section

/-!
# Size of rational CVP denominator clearing

The dense input records signed numerators, positive denominators and
dimensions. Each cleared entry gains at most the sum of the denominator
word lengths. The number of entries is already charged to the input, so
the cleared dense length is at most quadratic in the original length.
-/

set_option autoImplicit false

open scoped BigOperators

namespace HomotopicalEncryption.HCP.CoupledCVPSize

open CoupledCVPLift

variable {m n : ℕ}

def denominatorBits (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : ℕ :=
  ∑ r, ((t r).den.size + ∑ c, (G r c).den.size)

/-- Dimensions and signed numerator words use the same framing as the
integer search input. Every rational entry also has a denominator word. -/
def rationalInputSize (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : ℕ :=
  denseSize (G.map Rat.num) (fun r => (t r).num) 0 + denominatorBits G t

theorem common_denominator_size_le (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    (denominatorProduct G t).size ≤ rationalInputSize G t + 1 := by
  rw [Nat.size_le, pow_succ]
  have bound : denominatorProduct G t ≤ 2 ^ denominatorBits G t := denominator_product_le G t
  have bits : denominatorBits G t ≤ rationalInputSize G t := Nat.le_add_left _ _
  have h := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) bits)
  have pos : 0 < 2 ^ rationalInputSize G t := by positivity
  omega

/-- A quadratic bound for the entire cleared signed integer search input,
including zero entries and empty row or column types. -/
theorem cleared_dense_size_le (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    denseSize (clearedBasis G t) (clearedTarget G t) 0 ≤
      rationalInputSize G t * (1 + rationalInputSize G t) := by
  let B := denominatorBits G t
  let A := denseSize (G.map Rat.num) (fun r => (t r).num) 0
  let L := rationalInputSize G t
  have hD : denominatorProduct G t ≤ 2 ^ B := denominator_product_le G t
  have entry (q : ℚ) : 1 + (clearEntry (denominatorProduct G t) q).natAbs.size ≤
      (1 + q.num.natAbs.size) + B := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (cleared_numerator_size_le q _ B hD) 1
  have growG : (∑ r, ∑ c, (1 + (clearedBasis G t r c).natAbs.size)) ≤
      (∑ r, ∑ c, (1 + (G r c).num.natAbs.size)) + (m*n)*B := by
    calc
      _ ≤ ∑ r, ∑ c, ((1 + (G r c).num.natAbs.size) + B) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => entry (G r c)
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_assoc]
  have growT : (∑ r, (1 + (clearedTarget G t r).natAbs.size)) ≤
      (∑ r, (1 + (t r).num.natAbs.size)) + m*B := by
    calc
      _ ≤ ∑ r, ((1 + (t r).num.natAbs.size) + B) :=
        Finset.sum_le_sum fun r _ => entry (t r)
      _ = _ := by simp [Finset.sum_add_distrib]
  have countG : m*n ≤ ∑ r, ∑ c, (1 + (G r c).num.natAbs.size) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun (r : Fin m) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (c : Fin n) _ =>
        Nat.le_add_right 1 (G r c).num.natAbs.size)
  have count : m*n + m ≤ A := by dsimp [A, denseSize]; omega
  have grow : denseSize (clearedBasis G t) (clearedTarget G t) 0 ≤ A + (m*n+m)*B := by
    dsimp [A, denseSize]
    rw [Nat.add_mul]
    omega
  have aL : A ≤ L := Nat.le_add_right _ _
  have bL : B ≤ L := Nat.le_add_left _ _
  calc
    _ ≤ A + (m*n+m)*B := grow
    _ ≤ L + L*L := Nat.add_le_add aL (Nat.mul_le_mul (count.trans aL) bL)
    _ = _ := by simp [Nat.mul_add, L]

/-- The binary scale for the cleared integer input has polynomially many
bits in the original rational encoding, with an explicit quartic majorant. -/
theorem rational_binaryScale_size_le (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    let L := rationalInputSize G t
    let U := L * (1+L)
    (binaryScale (denseSize (clearedBasis G t) (clearedTarget G t) 0)).size ≤
      (U+1) * (15*U+2) + 1 := by
  dsimp only
  rw [binaryScale_size]
  gcongr <;> exact cleared_dense_size_le G t

/-- The polynomial-bit power-of-two scale used by the integer bit-shift
construction also yields a correct single search query for a rational input. -/
theorem rational_solution_at_binaryScale
    (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (L : CVP.ExplicitLattice (Fin m) (Fin n)) (basis_eq : ∀ r c, L.basis r c = (G r c : ℝ))
    (closest : CVP.AmbientVector (Sheaf.HCPCoupledFamily.Index (Fin m) (Fin n))) :
    let A := clearedBasis G t
    let y := clearedTarget G t
    let M := binaryScale (denseSize A y 0)
    CVP.Solution (scaledInstance A y M) closest →
      ∃ z : Fin n → ℤ, CVP.latticeVector (scaledInstance A y M).lattice z = closest ∧
        CVP.Solution ⟨L, fun r => (t r : ℝ)⟩ (CVP.latticeVector L z) := by
  dsimp only
  exact rational_solution_of_scale_le G t L basis_eq _
    (scale_le_binaryScale _ _ 0 _ (le_refl _)) closest

end HomotopicalEncryption.HCP.CoupledCVPSize
