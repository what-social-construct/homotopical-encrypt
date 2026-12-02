module

public import Proximity.Capacity.ProductClass
public import Proximity.Capacity.ShellPacking
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Locator coefficients on multiplicative cosets

Fix the product and the leading nonconstant coefficient data of a family of
equal-size subsets. Subtracting any two of their monic locators cancels the
leading terms and the constant, giving low-degree approximants after division
by X. We count the coefficient data in the field of the normalized domain.
-/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open Polynomial CapacityList BlockCode

variable {K F ι : Type*} [Field K] [Field F] [Fintype ι]

private theorem locatorDifference_degree (Q : Parameters K ι) (j : ℕ)
    {S T : Finset ι} (hk : 0 < Q.degreeBound)
    (hS : S.card = Q.degreeBound + 1 + j) (hT : T.card = Q.degreeBound + 1 + j)
    (hsame : ∀ u : Fin j, (Q.capacityVanishingPolynomial T).coeff (Q.degreeBound + 1 + u) =
      (Q.capacityVanishingPolynomial S).coeff (Q.degreeBound + 1 + u)) :
    (Q.capacityVanishingPolynomial T - Q.capacityVanishingPolynomial S).divX.natDegree <
      Q.degreeBound := by
  let k := Q.degreeBound
  let D := k + 1 + j
  have degree {A : Finset ι} (ha : A.card = D) :
      (Q.capacityVanishingPolynomial A).natDegree = D :=
    (Q.capacityVanishingPolynomial_natDegree A).trans ha
  have top {A : Finset ι} (ha : A.card = D) : (Q.capacityVanishingPolynomial A).coeff D = 1 := by
    rw [← degree ha]
    exact (Polynomial.monic_prod_X_sub_C Q.domain.point A).coeff_natDegree
  have small : (Q.capacityVanishingPolynomial T - Q.capacityVanishingPolynomial S).natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro d hd
    rw [coeff_sub, sub_eq_zero]
    rcases lt_trichotomy d D with h | h | h
    · let u : Fin j := ⟨d - (k+1), by dsimp [D] at h; omega⟩
      have eqn : k+1+u.val = d := by simp [u]; omega
      simpa only [← eqn] using hsame u
    · rw [h, top hT, top hS]
    · rw [coeff_eq_zero_of_natDegree_lt ((degree hT).trans_lt h),
        coeff_eq_zero_of_natDegree_lt ((degree hS).trans_lt h)]
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  change 0 < k at hk
  change _ < k
  omega

private theorem scaledPolynomial_codeword (P : Parameters F ι) (φ : K →+* F)
    (a : Fˣ) (x : ι → K) (hpoint : ∀ i, P.domain.point i = (a : F) * φ (x i))
    (p : Polynomial K) (hp : p.natDegree < P.degreeBound) :
    P.Codeword (fun i => φ (p.eval (x i))) := by
  refine ⟨(p.map φ).comp (C ((a : F)⁻¹) * X), ?_, ?_⟩
  · apply lt_of_le_of_lt natDegree_comp_le
    rw [natDegree_C_mul_X _ (inv_ne_zero a.ne_zero), Nat.mul_one]
    exact natDegree_map_le.trans_lt hp
  · intro i
    rw [eval_comp, eval_mul, eval_C, eval_X, hpoint, inv_mul_cancel_left₀ a.ne_zero,
      eval_map, eval₂_hom]

/-- With a normalized subgroup over K and a possibly larger alphabet F, a budget B
fails at k+1+j agreements whenever it is smaller than the average product-and-prefix
fiber. The denominator is n times |K|^j, independent of the extension field. -/
theorem not_vectorListSizeBound_locatorPrefix (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F] [Fintype K]
    (hk : 0 < P.degreeBound) (φ : K →+* F) (H : Subgroup Kˣ) (a : Fˣ)
    (index : ι ≃ H) (hpoint : ∀ i, P.domain.point i = (a : F) * φ ((index i : H) : Kˣ))
    (j B : ℕ) (hbudget : P.length * (Fintype.card K)^j * B <
      P.length.choose (P.degreeBound + 1 + j)) :
    ¬ (P.vectorBlockCode σ).ListSizeBound (P.length - (P.degreeBound + 1 + j)) B := by
  classical
  let x (i : ι) : K := (index i : Kˣ)
  let Q : Parameters K ι :=
    ⟨⟨x, Units.val_injective.comp (Subtype.val_injective.comp index.injective)⟩, P.degreeBound⟩
  let D := P.degreeBound + 1 + j
  let products (A : Finset ι) : H := ∏ i ∈ A, index i
  let label (A : Finset ι) : H × (Fin j → K) :=
    (products A, fun u => (Q.capacityVanishingPolynomial A).coeff (P.degreeBound + 1 + u))
  let : Fintype H := Fintype.ofEquiv ι index
  let subsets := (Finset.univ : Finset ι).powersetCard D
  have count : (Finset.univ : Finset (H × (Fin j → K))).card * B < subsets.card := by
    simpa [subsets, Fintype.card_prod, ← Fintype.card_congr index, D, length] using hbudget
  obtain ⟨y, _, large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := label) (fun _ _ => Finset.mem_univ _) count
  let family := subsets.filter fun A => label A = y
  change B < family.card at large
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < family.card)
  have size {A : Finset ι} (hA : A ∈ family) : A.card = D :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  have same {A : Finset ι} (hA : A ∈ family) : label T = label A :=
    (Finset.mem_filter.mp hT).2.trans (Finset.mem_filter.mp hA).2.symm
  let locator := Q.capacityVanishingPolynomial
  let approximant (A : Finset ι) := (locator T - locator A).divX
  have degree {A : Finset ι} (hA : A ∈ family) : (approximant A).natDegree < P.degreeBound :=
    locatorDifference_degree Q j hk (size hA) (size hT)
      (fun u => congrFun (congrArg Prod.snd (same hA)) u)
  have constant {A : Finset ι} (hA : A ∈ family) :
      (locator A).eval 0 = (-1 : K)^D * ((products A : Kˣ) : K) := by
    change (Q.capacityVanishingPolynomial A).eval 0 = _
    simp only [capacityVanishingPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    change (∏ i ∈ A, -x i) = _
    simp [Finset.prod_neg, products, x, size hA]
  have agree {A : Finset ι} (hA : A ∈ family) (i : ι) :
      (approximant A).eval (x i) = (locator T).eval (x i) / x i ↔ i ∈ A := by
    have productsEq : products T = products A := congrArg Prod.fst (same hA)
    have hc : (locator T - locator A).coeff 0 = 0 := by
      rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, constant hT,
        constant hA, productsEq, sub_self]
    have h := congrArg (Polynomial.eval (x i)) (Polynomial.divX_mul_X_add (locator T - locator A))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, hc, add_zero] at h
    rw [eq_div_iff (show x i ≠ 0 from (index i : Kˣ).ne_zero),
      ← Q.eval_capacityVanishingPolynomial_eq_zero_iff A i]
    change _ ↔ (locator A).eval (x i) = 0
    change (approximant A).eval (x i) * x i = _ at h
    rw [h, sub_eq_self]
  let w : VectorWord ι F σ := fun i _ => φ ((locator T).eval (x i) / x i)
  let word (A : Finset ι) : VectorWord ι F σ := fun i _ => φ ((approximant A).eval (x i))
  have agreements {A : Finset ι} (hA : A ∈ family) : agreementSet (word A) w = A := by
    ext i
    simp only [agreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (agree hA i).mp (φ.injective (congrFun h (Classical.arbitrary σ))),
      fun hi => funext fun _ => congrArg φ ((agree hA i).mpr hi)⟩
  let ball := (P.vectorBlockCode σ).Ball (P.length-D) w
  have member (A : ↥family) : word A.1 ∈ ball := by
    constructor
    · intro u
      exact scaledPolynomial_codeword P φ a x hpoint (approximant A.1) (degree A.2)
    · have partition := agreement_card_add_hammingDistance (word A.1) w
      rw [agreements A.2, size A.2] at partition
      change _ ≤ Fintype.card ι - D
      omega
  let encode (A : ↥family) : ↥ball := ⟨word A.1, member A⟩
  have faithful : Function.Injective encode := by
    intro A C e
    apply Subtype.ext
    rw [← agreements A.2, ← agreements C.2]
    exact congrArg (agreementSet · w) (congrArg Subtype.val e)
  let : Fintype ball := Fintype.ofFinite _
  have enough : family.card ≤ (P.vectorBlockCode σ).ballCard (P.length-D) w := by
    simpa [BlockCode.ballCard, Nat.card_eq_fintype_card, ball] using
      Fintype.card_le_of_injective encode faithful
  exact fun bounded => (not_lt_of_ge (enough.trans (bounded w))) large

/-- On a coset of a subgroup of the coefficient field, give one center
attaining the locator-label lower bound and the packing estimate for every
center, at every positive width. The factor uses the actual subgroup index. -/
theorem vectorList_cosetShell_estimate (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F] [Fintype K]
    (hk : 0 < P.degreeBound) (φ : K →+* F) (H : Subgroup Kˣ) (a : Fˣ)
    (index : ι ≃ H) (hpoint : ∀ i, P.domain.point i = (a : F) * φ ((index i : H) : Kˣ))
    (s : ℕ) (hs : 0 < s) (room : P.degreeBound + 2*s ≤ P.length) :
    let n := P.length
    let k := P.degreeBound
    let r := n-(k+s)
    let N := n.choose (k+s)
    let labels := n*(Fintype.card K)^(s-1)
    let packing := (max (n-k) (k+2*s)).choose s
    let factor := 2^s * s.factorial * H.index^(s-1)
    (∃ w : VectorWord ι F σ, N ≤ labels * (P.vectorBlockCode σ).ballCard r w) ∧
    ∀ w : VectorWord ι F σ, let size := (P.vectorBlockCode σ).ballCard r w
      size * packing ≤ N ∧ labels * size < factor * N := by
  classical
  let n := P.length
  let k := P.degreeBound
  let N := n.choose (k+s)
  let labels := n*(Fintype.card K)^(s-1)
  let packing := (max (n-k) (k+2*s)).choose s
  let factor := 2^s * s.factorial * H.index^(s-1)
  let size (w : VectorWord ι F σ) := (P.vectorBlockCode σ).ballCard (n-(k+s)) w
  change k+2*s ≤ n at room
  have hN : 0 < N := Nat.choose_pos (by omega)
  have hlabels : 0 < labels := Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
  constructor
  · by_contra! fail
    let B := (N-1)/labels
    have budget : labels * B < N := by
      have h := Nat.div_mul_le_self (N-1) labels
      change labels*((N-1)/labels) < N
      rw [Nat.mul_comm]
      omega
    have hsize : P.degreeBound+1+(s-1) = k+s := by dsimp [k]; omega
    have impossible := P.not_vectorListSizeBound_locatorPrefix σ hk φ H a index hpoint (s-1) B
      (by simpa only [hsize] using budget)
    apply impossible
    intro w
    rw [hsize]
    apply (Nat.le_div_iff_mul_le hlabels).mpr
    have h := fail w
    change labels * size w < N at h
    change size w * labels ≤ N-1
    rw [Nat.mul_comm]
    omega
  · intro w
    have bound : size w * packing ≤ N := ballCard_mul_choose_shell_le
      (P.vectorBlockCode σ) (P.vectorDeterminedBy_degreeBound σ) room w
    have hindex : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
    have cardK : Fintype.card K = H.index*n+1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_eq_card_units_add_one K, ← H.index_mul_card,
        ← Nat.card_congr index, Nat.card_eq_fintype_card]
      rfl
    have compare : labels < factor * packing := by
      dsimp [labels, factor, packing]
      rw [cardK]
      exact shellLabelCount_lt_packingFactor room hs hindex
    refine ⟨bound, ?_⟩
    change labels * size w < factor * N
    rcases Nat.eq_zero_or_pos (size w) with zero | pos
    · have hfactor : 0 < factor := by dsimp [factor]; positivity
      simpa [zero] using Nat.mul_pos hfactor hN
    calc
      labels * size w < (factor * packing) * size w :=
        Nat.mul_lt_mul_of_pos_right compare pos
      _ = factor * (size w * packing) := by ac_rfl
      _ ≤ factor * N := Nat.mul_le_mul_left _ bound

end ProximityCoding.ReedSolomon.Parameters
