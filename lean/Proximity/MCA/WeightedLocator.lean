module

public import Proximity.Core.PlanePair
public import Proximity.ListDecoding.Capacity

@[expose] public section

/-! # Weighted locator relations for overlapping error supports -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Polynomial

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A polynomial vanishes on a set of evaluation sites exactly when its
remainder modulo their monic locator is zero. -/
theorem modByMonic_capacityVanishingPolynomial_eq_zero_iff
    (P : Parameters F ι) (S : Finset ι) (f : Polynomial F) :
    f %ₘ P.capacityVanishingPolynomial S = 0 ↔
      ∀ i ∈ S, f.eval (P.domain.point i) = 0 := by
  have monic : (P.capacityVanishingPolynomial S).Monic :=
    monic_prod_X_sub_C P.domain.point S
  have sameEval (i : ι) (hi : i ∈ S) :
      (f %ₘ P.capacityVanishingPolynomial S).eval (P.domain.point i) =
        f.eval (P.domain.point i) := by
    have vanishes := (P.eval_capacityVanishingPolynomial_eq_zero_iff S i).mpr hi
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, vanishes, zero_mul, sub_zero]
  constructor
  · intro remainder i hi
    rw [← sameEval i hi, remainder, eval_zero]
  · intro vanishes
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero S P.domain.injective_point.injOn
    · have degree := degree_modByMonic_lt f monic
      rw [degree_eq_natDegree monic.ne_zero, P.capacityVanishingPolynomial_natDegree] at degree
      exact degree
    · intro i hi
      exact (sameEval i hi).trans (vanishes i hi)

private theorem exists_locator_factor_of_eval_eq_zero
    (P : Parameters F ι) (S : Finset ι) (f : Polynomial F) (nonzero : f ≠ 0)
    (vanishes : ∀ i ∈ S, f.eval (P.domain.point i) = 0) :
    ∃ u : Polynomial F, u ≠ 0 ∧ u.natDegree + S.card = f.natDegree ∧
      f = P.capacityVanishingPolynomial S * u := by
  have monic : (P.capacityVanishingPolynomial S).Monic :=
    monic_prod_X_sub_C P.domain.point S
  obtain ⟨u, factor⟩ := (modByMonic_eq_zero_iff_dvd monic).mp
    ((P.modByMonic_capacityVanishingPolynomial_eq_zero_iff S f).mpr vanishes)
  have uNonzero : u ≠ 0 := by
    intro zero
    exact nonzero (by rw [factor, zero, mul_zero])
  have degree := congrArg natDegree factor
  rw [natDegree_mul monic.ne_zero uNonzero, P.capacityVanishingPolynomial_natDegree] at degree
  exact ⟨u, uNonzero, (Nat.add_comm _ _).trans degree.symm, factor⟩

variable [DecidableEq ι]

private theorem locator_complement_factor (P : Parameters F ι) (A B : Finset ι) :
    P.capacityVanishingPolynomial (Finset.univ \ A) =
      P.capacityVanishingPolynomial (Finset.univ \ (A ∪ B)) *
        P.capacityVanishingPolynomial (B \ A) := by
  have split : Finset.univ \ A = (Finset.univ \ (A ∪ B)) ∪ (B \ A) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have disjoint : Disjoint (Finset.univ \ (A ∪ B)) (B \ A) := by
    exact Finset.disjoint_left.mpr fun i outside inside =>
      (Finset.mem_sdiff.mp outside).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp inside).1)
  rw [split]
  simp only [capacityVanishingPolynomial, Finset.prod_union disjoint]

/-- Two bounded-degree polynomials that agree on a common anchor and vanish
outside their respective unions give a weighted locator congruence. -/
private theorem exists_weighted_locator_relation_of_evals
    (P : Parameters F ι) (A B J : Finset ι) (anchor : J ⊆ A ∪ B)
    (pA pB : Polynomial F) (nonzeroA : pA ≠ 0) (nonzeroB : pB ≠ 0)
    (degreeA : pA.natDegree < P.degreeBound) (degreeB : pB.natDegree < P.degreeBound)
    (outsideA : ∀ i ∉ A, pA.eval (P.domain.point i) = 0)
    (outsideB : ∀ i ∉ B, pB.eval (P.domain.point i) = 0)
    (onAnchor : ∀ i ∈ J, pA.eval (P.domain.point i) = pB.eval (P.domain.point i)) :
    ∃ uA uB : Polynomial F, uA ≠ 0 ∧ uB ≠ 0 ∧
      uA.natDegree + (Finset.univ \ A).card < P.degreeBound ∧
      uB.natDegree + (Finset.univ \ B).card < P.degreeBound ∧
      (uA * P.capacityVanishingPolynomial (B \ A) -
        uB * P.capacityVanishingPolynomial (A \ B)) %ₘ P.capacityVanishingPolynomial J = 0 := by
  obtain ⟨uA, uANonzero, uADegree, factorA⟩ := P.exists_locator_factor_of_eval_eq_zero
    (Finset.univ \ A) pA nonzeroA (fun i hi => outsideA i (Finset.mem_sdiff.mp hi).2)
  obtain ⟨uB, uBNonzero, uBDegree, factorB⟩ := P.exists_locator_factor_of_eval_eq_zero
    (Finset.univ \ B) pB nonzeroB (fun i hi => outsideB i (Finset.mem_sdiff.mp hi).2)
  let common := P.capacityVanishingPolynomial (Finset.univ \ (A ∪ B))
  have factorA' : pA = common * (uA * P.capacityVanishingPolynomial (B \ A)) := by
    rw [factorA, P.locator_complement_factor A B, mul_assoc, mul_comm uA]
  have factorB' : pB = common * (uB * P.capacityVanishingPolynomial (A \ B)) := by
    rw [factorB, P.locator_complement_factor B A, Finset.union_comm B A, mul_assoc, mul_comm uB]
  refine ⟨uA, uB, uANonzero, uBNonzero, uADegree.trans_lt degreeA, uBDegree.trans_lt degreeB,
    (P.modByMonic_capacityVanishingPolynomial_eq_zero_iff J _).mpr ?_⟩
  intro i hi
  have commonNonzero : common.eval (P.domain.point i) ≠ 0 := by
    intro zero
    have member := (P.eval_capacityVanishingPolynomial_eq_zero_iff (Finset.univ \ (A ∪ B)) i).mp zero
    exact (Finset.mem_sdiff.mp member).2 (anchor hi)
  rw [eval_sub, sub_eq_zero]
  apply mul_left_cancel₀ commonNonzero
  calc
    _ = pA.eval (P.domain.point i) := by simp only [factorA', eval_mul]
    _ = pB.eval (P.domain.point i) := onAnchor i hi
    _ = _ := by simp only [factorB', eval_mul]

/-- Four exact error supports of degree-bounded approximants on a line
force a nonzero weighted locator relation on the first support's private sites.
The weights have the remaining degrees after the complementary locators have
been removed from the two three-challenge relations. -/
theorem exists_weighted_locator_relation_of_four_exactSupports
    (P : Parameters F ι) (L : AffineLine ι F) (γ : Fin 4 → F) (E : Fin 4 → Finset ι)
    (injective : Function.Injective γ) (f : Fin 4 → Polynomial F)
    (bound : ∀ a, (f a).natDegree < P.degreeBound)
    (exactSupport : ∀ a i, i ∈ E a ↔ (f a).eval (P.domain.point i) ≠ (L.point (γ a)) i)
    (privateAnchor : (E 0 \ (E 1 ∪ E 2 ∪ E 3)).Nonempty) :
    let A := E 0 ∪ E 1 ∪ E 2
    let B := E 0 ∪ E 1 ∪ E 3
    let J := E 0 \ (E 1 ∪ E 2 ∪ E 3)
    ∃ uA uB : Polynomial F, uA ≠ 0 ∧ uB ≠ 0 ∧
      uA.natDegree + (Finset.univ \ A).card < P.degreeBound ∧
      uB.natDegree + (Finset.univ \ B).card < P.degreeBound ∧
      (uA * P.capacityVanishingPolynomial (B \ A) -
        uB * P.capacityVanishingPolynomial (A \ B)) %ₘ P.capacityVanishingPolynomial J = 0 := by
  let A := E 0 ∪ E 1 ∪ E 2
  let B := E 0 ∪ E 1 ∪ E 3
  let J := E 0 \ (E 1 ∪ E 2 ∪ E 3)
  let error (a : Fin 4) (i : ι) := (f a).eval (P.domain.point i) - (L.point (γ a)) i
  have errorZero (a : Fin 4) (i : ι) (outside : i ∉ E a) : error a i = 0 := by
    by_contra different
    exact outside ((exactSupport a i).mpr (sub_ne_zero.mp different))
  let relation (a : Fin 4) :=
    (γ 1 - γ a) • f 0 + (γ a - γ 0) • f 1 - (γ 1 - γ 0) • f a
  have degree (a : Fin 4) : (relation a).natDegree < P.degreeBound :=
    (natDegree_sub_le _ _).trans_lt (max_lt
      ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_smul_le _ _).trans_lt (bound 0)) ((natDegree_smul_le _ _).trans_lt (bound 1))))
      ((natDegree_smul_le _ _).trans_lt (bound a)))
  have evalRelation (a : Fin 4) (i : ι) : (relation a).eval (P.domain.point i) =
      (γ 1 - γ a) * error 0 i + (γ a - γ 0) * error 1 i - (γ 1 - γ 0) * error a i := by
    simp only [relation, error, eval_sub, eval_add, eval_smul, smul_eq_mul, AffineLine.point_apply]
    ring
  have outside (a : Fin 4) (i : ι) (hi : i ∉ E 0 ∪ E 1 ∪ E a) :
      (relation a).eval (P.domain.point i) = 0 := by
    simp only [Finset.mem_union, not_or] at hi
    simp [evalRelation, errorZero 0 i hi.1.1, errorZero 1 i hi.1.2, errorZero a i hi.2]
  have onAnchor (a : Fin 4) (i : ι) (hi : i ∈ J) (ha : a = 2 ∨ a = 3) :
      (relation a).eval (P.domain.point i) = (γ 1 - γ a) * error 0 i := by
    have other := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_union, not_or] at other
    have outsideA : i ∉ E a := by
      rcases ha with rfl | rfl
      · exact other.1.2
      · exact other.2
    simp [evalRelation, errorZero 1 i other.1.1, errorZero a i outsideA]
  let pA := (γ 1 - γ 3) • relation 2
  let pB := (γ 1 - γ 2) • relation 3
  have agreeA (i : ι) (hi : i ∈ J) :
      pA.eval (P.domain.point i) = (γ 1 - γ 3) * (γ 1 - γ 2) * error 0 i := by
    rw [show pA = (γ 1 - γ 3) • relation 2 from rfl, eval_smul,
      onAnchor 2 i hi (Or.inl rfl), smul_eq_mul, mul_assoc]
  have agreeB (i : ι) (hi : i ∈ J) :
      pB.eval (P.domain.point i) = (γ 1 - γ 3) * (γ 1 - γ 2) * error 0 i := by
    rw [show pB = (γ 1 - γ 2) • relation 3 from rfl, eval_smul,
      onAnchor 3 i hi (Or.inr rfl), smul_eq_mul, mul_comm (γ 1 - γ 3) (γ 1 - γ 2), mul_assoc]
  obtain ⟨i, hi⟩ := privateAnchor
  have errorNonzero : error 0 i ≠ 0 :=
    sub_ne_zero.mpr ((exactSupport 0 i).mp (Finset.mem_sdiff.mp hi).1)
  have anchorNonzero : (γ 1 - γ 3) * (γ 1 - γ 2) * error 0 i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (injective.ne (by decide)))
      (sub_ne_zero.mpr (injective.ne (by decide)))) errorNonzero
  have nonzeroA : pA ≠ 0 := by
    intro zero
    exact anchorNonzero (by rw [← agreeA i hi, zero, eval_zero])
  have nonzeroB : pB ≠ 0 := by
    intro zero
    exact anchorNonzero (by rw [← agreeB i hi, zero, eval_zero])
  exact P.exists_weighted_locator_relation_of_evals A B J
    (fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hj).1)))
    pA pB nonzeroA nonzeroB
    ((natDegree_smul_le _ _).trans_lt (degree 2)) ((natDegree_smul_le _ _).trans_lt (degree 3))
    (fun j hj => by simp [pA, eval_smul, outside 2 j hj])
    (fun j hj => by simp [pB, eval_smul, outside 3 j hj])
    (fun j hj => (agreeA j hj).trans (agreeB j hj).symm)

end ProximityCoding.ReedSolomon.Parameters
