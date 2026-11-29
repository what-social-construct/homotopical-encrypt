module

public import Proximity.MCA.LengthSixteenOverlapWitness
public import Proximity.MCA.ResidueDegree
import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! # Occurrence of the overlapping support pattern in finite extensions -/

set_option autoImplicit false

namespace ProximityCoding.MCA.LengthSixteenOverlap

open BlockCode Polynomial

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

theorem residualPolynomial_natDegree : residualPolynomial.natDegree = 2 := by
  have coefficients : residualPolynomial = X ^ 2 + C (8 : K) * X + C (9 : K) := rfl
  rw [coefficients, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_C_mul_X 8 (by decide), natDegree_X_pow]
  decide

theorem residualPolynomial_irreducible : Irreducible residualPolynomial := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · norm_num [residualPolynomial_natDegree]
  · intro a ha
    have noRoot : ∀ a : K, a ^ 2 + 8 * a + 9 ≠ 0 := by decide
    exact noRoot a (by simpa [residualPolynomial, IsRoot] using ha)

/-- The four prescribed supports that the base-field unit identity excludes. -/
def excludedPatternOccurs (L : Type*) [Field L] [Algebra K L] : Prop :=
  ∃ (line : AffineLine (Fin 16) L) (γ : Fin 4 → L), Function.Injective γ ∧
    ∀ m, (parametersOver L).toBlockCode.BadOnSet line (γ m)
      (Finset.univ \ support false m)

/-- The scalar residual equation is necessary and sufficient for the four
prescribed supports to occur in the marked MCA event. -/
theorem excludedPatternOccurs_iff_root (L : Type*) [Field L] [Algebra K L] :
    excludedPatternOccurs L ↔ ∃ r : L, r ^ 2 + 8 * r + 9 = 0 := by
  constructor
  · rintro ⟨line, γ, injective, bad⟩
    exact exists_residual_root_of_badOnSupports L line γ injective bad
  · rintro ⟨r, root⟩
    exact exists_badOnSupports_of_residual_root L r root

/-- The marked overlap occurs exactly over finite extensions whose degree
is a multiple of the residual quadratic's degree. -/
theorem excludedPatternOccurs_iff_even_degree (L : Type*)
    [Field L] [Algebra K L] [Finite L] :
    excludedPatternOccurs L ↔ 2 ∣ Module.finrank K L := by
  apply (excludedPatternOccurs_iff_root L).trans
  have roots := ResidueDegree.exists_aeval_eq_zero_iff_natDegree_dvd (L := L)
    residualPolynomial residualPolynomial_irreducible
  rw [residualPolynomial_natDegree] at roots
  simpa [residualPolynomial, map_ofNat] using roots

/-- The base-field exclusion becomes a four-hit witness precisely at even
positive exponents in the Galois field tower. -/
theorem excludedPatternOccurs_galoisField_iff (m : ℕ) (positive : 0 < m) :
    excludedPatternOccurs (GaloisField 17 m) ↔ 2 ∣ m := by
  rw [excludedPatternOccurs_iff_even_degree, GaloisField.finrank 17 positive.ne']

end ProximityCoding.MCA.LengthSixteenOverlap
