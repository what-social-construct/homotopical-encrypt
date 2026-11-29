module

public import Proximity.MCA.WeightedLocator
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! # Rank certificates for overlapping MCA supports -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Polynomial Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Rows are private evaluation sites. Columns are the coefficients of the
two weights allowed by the degree bound after extracting complementary locators. -/
noncomputable def weightedLocatorMatrix
    (P : Parameters F ι) (A B J : Finset ι) :
    Matrix ↥J (Fin (P.degreeBound - (Finset.univ \ A).card) ⊕
      Fin (P.degreeBound - (Finset.univ \ B).card)) F :=
  fun i j =>
    let a := P.domain.point i.val
    match j with
    | .inl l => a ^ l.val * (P.capacityVanishingPolynomial (B \ A)).eval a
    | .inr l => -(a ^ l.val * (P.capacityVanishingPolynomial (A \ B)).eval a)

/-- An injective coefficient matrix rules out the four exact supports on
one affine received-word line. -/
theorem no_four_exactSupports_of_weightedLocatorMatrix_injective
    (P : Parameters F ι) (L : AffineLine ι F) (γ : Fin 4 → F) (E : Fin 4 → Finset ι)
    (injective : Function.Injective γ) (f : Fin 4 → Polynomial F)
    (bound : ∀ a, (f a).natDegree < P.degreeBound)
    (exactSupport : ∀ a i, i ∈ E a ↔ (f a).eval (P.domain.point i) ≠ (L.point (γ a)) i)
    (privateAnchor : (E 0 \ (E 1 ∪ E 2 ∪ E 3)).Nonempty)
    (fullRank : Function.Injective (P.weightedLocatorMatrix
      (E 0 ∪ E 1 ∪ E 2) (E 0 ∪ E 1 ∪ E 3) (E 0 \ (E 1 ∪ E 2 ∪ E 3))).mulVec) :
    False := by
  classical
  let A := E 0 ∪ E 1 ∪ E 2
  let B := E 0 ∪ E 1 ∪ E 3
  let J := E 0 \ (E 1 ∪ E 2 ∪ E 3)
  obtain ⟨uA, uB, uANonzero, _, uADegree, uBDegree, relation⟩ :=
    P.exists_weighted_locator_relation_of_four_exactSupports L γ E injective f bound
      exactSupport privateAnchor
  let aCount := P.degreeBound - (Finset.univ \ A).card
  let bCount := P.degreeBound - (Finset.univ \ B).card
  have aDegree : uA.natDegree < aCount := by dsimp [aCount, A]; omega
  have bDegree : uB.natDegree < bCount := by dsimp [bCount, B]; omega
  let weight : Fin aCount ⊕ Fin bCount → F :=
    Sum.elim (fun j => uA.coeff j.val) (fun j => uB.coeff j.val)
  have kernel : (P.weightedLocatorMatrix A B J).mulVec weight = 0 := by
    funext i
    let x := P.domain.point i.val
    have vanish := (P.modByMonic_capacityVanishingPolynomial_eq_zero_iff J _).mp
      relation i.val i.property
    simp only [eval_sub, eval_mul, sub_eq_zero] at vanish
    have weightEval {u : Polynomial F} {m : ℕ} (degree : u.natDegree < m) (g : F) :
        ∑ j : Fin m, (x ^ j.val * g) * u.coeff j.val = u.eval x * g := by
      rw [Polynomial.eval_eq_sum_range' degree, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    change (∑ j, (P.weightedLocatorMatrix A B J) i j * weight j) = 0
    rw [Fintype.sum_sum_type]
    change
      (∑ j : Fin aCount, (x ^ j.val * (P.capacityVanishingPolynomial (B \ A)).eval x) *
        uA.coeff j.val) +
      (∑ j : Fin bCount, -(x ^ j.val * (P.capacityVanishingPolynomial (A \ B)).eval x) *
        uB.coeff j.val) = 0
    simp only [neg_mul, Finset.sum_neg_distrib, weightEval aDegree, weightEval bDegree,
      ← sub_eq_add_neg]
    exact sub_eq_zero.mpr vanish
  have zeroWeight : weight = 0 :=
    fullRank (kernel.trans (Matrix.mulVec_zero _).symm)
  apply uANonzero
  ext j
  by_cases bounded : j < aCount
  · exact congrFun zeroWeight (Sum.inl ⟨j, bounded⟩)
  · rw [Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end ProximityCoding.ReedSolomon.Parameters
