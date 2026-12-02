module

public import Proximity.Capacity.ErrorSupportPacking
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# A product class one shell below the covering radius

On a multiplicative coset, locators of sets of `k+1` sites have at most
`n` distinct constant terms. All locators in one such fiber give low-degree
approximations to the same received word, with distinct exact agreement sets.
-/

set_option autoImplicit false

namespace ProximityCoding.CapacityList

open BlockCode

/-- A safe grid count followed by an unsafe one determines the half-open
interval of safe real radii for the same list budget. -/
theorem safeRelativeRadii_eq_Ico_of_gridCertificate
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (C : BlockCode ι α)
    {r : ℕ} {ε : ℝ} {q : ℕ}
    (cert : FiniteThreshold.ExactGridCertificate (Fintype.card ι)
      (fun j => FractionalListSizeBoundAt C (relativeRadius (ι := ι) j) ε q) r) :
    safeRelativeRadii C ε q = Set.Ico 0 (relativeRadius (ι := ι) (r+1)) := by
  have positive : 0 < Fintype.card ι := Nat.zero_lt_of_lt cert.radius_lt
  ext δ
  constructor
  · rintro ⟨nonneg, safe⟩
    refine ⟨nonneg, ?_⟩
    by_contra late
    exact cert.next_unsafe (fractionalListSizeBoundAt_antitone C ε q (le_of_not_gt late) safe)
  · rintro ⟨nonneg, early⟩
    refine ⟨nonneg, fun w => ?_⟩
    have safe := cert.good w
    rw [C.ballCardAt_relativeRadius_eq_ballCard positive] at safe
    exact (by exact_mod_cast C.ballCardAt_le_ballCard_of_lt_succ positive early w :
      (C.ballCardAt δ w : ℝ) ≤ C.ballCard r w).trans safe

end ProximityCoding.CapacityList

namespace ProximityCoding.ReedSolomon.Parameters

open Polynomial CapacityList BlockCode

variable {F ι : Type*} [Field F] [Fintype ι]

private noncomputable def productNumerator (P : Parameters F ι) (S : Finset ι) :
    Polynomial F :=
  X ^ (P.degreeBound + 1) - P.capacityVanishingPolynomial S

private theorem productInterpolant_degree (P : Parameters F ι) (hk : 0 < P.degreeBound)
    {S : Finset ι} (hS : S.card = P.degreeBound + 1) :
    (productNumerator P S).divX.natDegree < P.degreeBound := by
  have monicDegree : IsMonicOfDegree (P.capacityVanishingPolynomial S) (P.degreeBound + 1) :=
    ⟨(P.capacityVanishingPolynomial_natDegree S).trans hS,
      Polynomial.monic_prod_X_sub_C P.domain.point S⟩
  have h := (Polynomial.isMonicOfDegree_X_pow F (P.degreeBound + 1)).natDegree_sub_lt
    (Nat.succ_ne_zero _) monicDegree
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  unfold productNumerator
  omega

private theorem productInterpolant_agrees (P : Parameters F ι) (S : Finset ι) (c : F)
    (hc : (P.capacityVanishingPolynomial S).eval 0 = c)
    (i : ι) (hne : P.domain.point i ≠ 0) :
    (productNumerator P S).divX.eval (P.domain.point i) =
      P.domain.point i ^ P.degreeBound + c / P.domain.point i ↔ i ∈ S := by
  let p := productNumerator P S
  have h := congrArg (Polynomial.eval (P.domain.point i)) (Polynomial.divX_mul_X_add p)
  have hc0 : p.coeff 0 = -c := by
    rw [coeff_zero_eq_eval_zero]
    simp [p, productNumerator, hc]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hc0] at h
  change p.divX.eval _ = _ ↔ _
  rw [← P.eval_capacityVanishingPolynomial_eq_zero_iff S i]
  have heval : p.eval (P.domain.point i) = P.domain.point i ^ (P.degreeBound + 1) -
      (P.capacityVanishingPolynomial S).eval (P.domain.point i) := by
    simp [p, productNumerator]
  rw [heval, pow_succ] at h
  constructor
  · intro ha
    rw [ha, add_mul, div_mul_cancel₀ _ hne] at h
    linear_combination h
  · intro ha
    apply mul_right_cancel₀ hne
    rw [add_mul, div_mul_cancel₀ _ hne]
    rw [ha] at h
    linear_combination h

/-- Each collection of `k+1`-subsets with the same locator constant term
injects into a single list at `n-k-1` errors. Repeat the scalar column to
obtain a witness at every positive interleaving width. -/
theorem exists_ballCard_ge_productFiber (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F]
    (hk : 0 < P.degreeBound) (hnz : ∀ i, P.domain.point i ≠ 0)
    (c : F) (family : Finset (Finset ι))
    (hcard : ∀ S ∈ family, S.card = P.degreeBound + 1)
    (hconstant : ∀ S ∈ family, (P.capacityVanishingPolynomial S).eval 0 = c) :
    ∃ w : VectorWord ι F σ,
      family.card ≤ (P.vectorBlockCode σ).ballCard (P.length - P.degreeBound - 1) w := by
  classical
  let w : VectorWord ι F σ := fun i _ => P.domain.point i ^ P.degreeBound + c / P.domain.point i
  let word (S : Finset ι) : VectorWord ι F σ :=
    fun i _ => (productNumerator P S).divX.eval (P.domain.point i)
  have agreements {S : Finset ι} (hS : S ∈ family) : agreementSet (word S) w = S := by
    ext i
    simp only [agreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have criterion := productInterpolant_agrees P S c (hconstant S hS) i (hnz i)
    exact ⟨fun h => criterion.mp (congrFun h (Classical.arbitrary σ)),
      fun hi => funext (fun _ => criterion.mpr hi)⟩
  let ball := (P.vectorBlockCode σ).Ball (P.length - P.degreeBound - 1) w
  have memBall (S : ↥family) : word S.1 ∈ ball := by
    constructor
    · intro j
      exact ⟨_, productInterpolant_degree P hk (hcard S.1 S.2), fun _ => rfl⟩
    · have partition := agreement_card_add_hammingDistance (word S.1) w
      rw [agreements S.2, hcard S.1 S.2] at partition
      unfold length
      omega
  let encode (S : ↥family) : ↥ball := ⟨word S.1, memBall S⟩
  have faithful : Function.Injective encode := by
    intro S T h
    apply Subtype.ext
    rw [← agreements S.2, ← agreements T.2]
    exact congrArg (agreementSet · w) (congrArg Subtype.val h)
  refine ⟨w, ?_⟩
  let : Fintype ball := Fintype.ofFinite _
  simpa [BlockCode.ballCard, Nat.card_eq_fintype_card, ball] using
    Fintype.card_le_of_injective encode faithful

/-- On a coset of an order-`n` subgroup, products of `k+1` evaluation
points lie in one coset of the same size. Consequently, a budget `B`
with `n * B < choose n (k+1)` fails at count `n-k-1`. -/
theorem not_vectorListSizeBound_productClass (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F]
    (hk : 0 < P.degreeBound) (H : Subgroup Fˣ) (a : Fˣ)
    (index : ι ≃ H) (hpoint : ∀ i, P.domain.point i = (a : F) * ((index i : H) : Fˣ))
    (B : ℕ) (hbudget : P.length * B < P.length.choose (P.degreeBound + 1)) :
    ¬ (P.vectorBlockCode σ).ListSizeBound (P.length - P.degreeBound - 1) B := by
  classical
  let : Fintype H := Fintype.ofEquiv ι index
  let products (S : Finset ι) : H := ∏ i ∈ S, index i
  let subsets := (Finset.univ : Finset ι).powersetCard (P.degreeBound + 1)
  have holeCount : (Finset.univ : Finset H).card * B < subsets.card := by
    simpa [subsets, ← Fintype.card_congr index, length] using hbudget
  obtain ⟨y, _, large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := products) (fun _ _ => Finset.mem_univ _) holeCount
  let family := subsets.filter fun S => products S = y
  have size (S) (hS : S ∈ family) : S.card = P.degreeBound + 1 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  let c := (-(a : F)) ^ (P.degreeBound + 1) * ((y : Fˣ) : F)
  have constant (S) (hS : S ∈ family) : (P.capacityVanishingPolynomial S).eval 0 = c := by
    have hy := (Finset.mem_filter.mp hS).2
    change products S = y at hy
    rw [show c = (-(a : F)) ^ S.card * (((products S : H) : Fˣ) : F) by rw [size S hS, hy]]
    simp only [capacityVanishingPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, hpoint, ← neg_mul,
      Finset.prod_mul_distrib, Finset.prod_const, products]
    simp
  have hnz (i : ι) : P.domain.point i ≠ 0 := by
    rw [hpoint]
    exact mul_ne_zero a.ne_zero (index i : Fˣ).ne_zero
  obtain ⟨w, hw⟩ := P.exists_ballCard_ge_productFiber σ hk hnz c family size constant
  exact fun bounded => (not_lt_of_ge (hw.trans (bounded w))) large

/-- Combine the product-class obstruction with agreement packing one count
earlier. Under these two integer budget tests the greatest safe count is
`n-k-2` and the first unsafe count is `n-k-1`. -/
theorem vectorFractionalListGridCertificate_productClass (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F]
    (hk : 0 < P.degreeBound) (hlen : P.degreeBound + 2 ≤ P.length)
    (H : Subgroup Fˣ) (a : Fˣ) (index : ι ≃ H)
    (hpoint : ∀ i, P.domain.point i = (a : F) * ((index i : H) : Fˣ))
    (ε : ℝ) (B : ℕ)
    (budget : (B : ℝ) ≤ ε * Fintype.card F)
    (budgetNext : ε * Fintype.card F < (B + 1 : ℕ))
    (hsafe : P.length.choose P.degreeBound /
      (P.degreeBound + 2).choose P.degreeBound ≤ B)
    (hunsafe : P.length * B < P.length.choose (P.degreeBound + 1)) :
    FiniteThreshold.ExactGridCertificate P.length
      (fun r => FractionalListSizeBoundAt (P.vectorBlockCode σ)
        (relativeRadius (ι := ι) r) ε (Fintype.card F))
      (P.length - P.degreeBound - 2) := by
  classical
  have hn : 0 < P.length := by omega
  have agreements : Fintype.card ι - (P.length - P.degreeBound - 2) = P.degreeBound + 2 := by
    change P.length - _ = _
    omega
  refine ⟨by omega, fun _ _ hrs =>
    fractionalListSizeBoundAt_antitone _ _ _ (relativeRadius_mono hrs), ?_, ?_⟩
  · intro w
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn]
    have packed := P.vectorListSizeBound_packing σ (P.length - P.degreeBound - 2)
      (by rw [agreements]; omega) w
    rw [agreements] at packed
    exact (by exact_mod_cast packed.trans hsafe :
      ((P.vectorBlockCode σ).ballCard (P.length - P.degreeBound - 2) w : ℝ) ≤ B).trans budget
  · rw [show P.length - P.degreeBound - 2 + 1 = P.length - P.degreeBound - 1 by omega]
    intro bounded
    apply P.not_vectorListSizeBound_productClass σ hk H a index hpoint B hunsafe
    intro w
    have h := (bounded w).trans_lt budgetNext
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn] at h
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

private theorem transferPackingFactor {size x y z N : ℕ}
    (bound : size * x ≤ y) (eqn : y * z = N * x) (pos : 0 < x) :
    size * z ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    size * z * x = size * x * z := by ac_rfl
    _ ≤ y * z := Nat.mul_le_mul_right z bound
    _ = N * x := eqn

/-- On a multiplicative coset, one shell below the covering radius, a
product-fiber list attains at least `choose n (k+1) / n`. Agreement and
error-support packing bound every list by `choose n (k+1) / max (n-k) (k+2)`.
The resulting upper bound is strictly below twice the unrounded lower bound. -/
theorem vectorList_productClass_oneShell_estimate (P : Parameters F ι)
    (σ : Type*) [Fintype σ] [Nonempty σ] [Fintype F] [DecidableEq F]
    (hk : 0 < P.degreeBound) (hlen : P.degreeBound + 2 ≤ P.length)
    (H : Subgroup Fˣ) (a : Fˣ) (index : ι ≃ H)
    (hpoint : ∀ i, P.domain.point i = (a : F) * ((index i : H) : Fˣ)) :
    (∃ w : VectorWord ι F σ, P.length.choose (P.degreeBound + 1) ≤
      P.length * (P.vectorBlockCode σ).ballCard (P.length - P.degreeBound - 1) w) ∧
    ∀ w : VectorWord ι F σ,
      let size := (P.vectorBlockCode σ).ballCard (P.length - P.degreeBound - 1) w
      size * max (P.length - P.degreeBound) (P.degreeBound + 2) ≤
        P.length.choose (P.degreeBound + 1) ∧
      P.length * size < 2 * P.length.choose (P.degreeBound + 1) := by
  classical
  let n := P.length
  let k := P.degreeBound
  let r := n-k-1
  let N := n.choose (k+1)
  change k+2 ≤ n at hlen
  have hn : 0 < n := by omega
  have hN : 0 < N := Nat.choose_pos (by omega)
  constructor
  · by_contra! fail
    let B := (N-1)/n
    have budget : n*B < N := by
      have h := Nat.div_mul_le_self (N-1) n
      change n*((N-1)/n) < N
      rw [Nat.mul_comm]
      omega
    apply P.not_vectorListSizeBound_productClass σ hk H a index hpoint B budget
    intro w
    apply (Nat.le_div_iff_mul_le hn).mpr
    have small := fail w
    change n * (P.vectorBlockCode σ).ballCard r w < N at small
    rw [Nat.mul_comm] at small
    change (P.vectorBlockCode σ).ballCard r w * n ≤ N-1
    omega
  · intro w
    let size := (P.vectorBlockCode σ).ballCard r w
    change size * max (n-k) (k+2) ≤ N ∧ n * size < 2*N
    have agree := P.vectorListSizeBound_mul_choose_agreement_le σ r w
    change size * (n-r).choose k ≤ n.choose k at agree
    rw [show n-r = k+1 by dsimp [r]; omega, Nat.choose_succ_self_right] at agree
    have first : size * (n-k) ≤ N := transferPackingFactor agree
      (Nat.choose_succ_right_eq n k).symm (by omega)
    have hprec : 1 ≤ r := by dsimp [r]; omega
    have error := ballCard_mul_choose_errorSupport_le (P.vectorBlockCode σ)
      (r := r) (t := r-1) (P.vectorDeterminedBy_degreeBound σ)
      (by change r ≤ n; dsimp [r]; omega)
      (by change k + 2*r ≤ n + (r-1); dsimp [r]; omega) w
    change size * r.choose (r-1) ≤ n.choose (r-1) at error
    rw [Nat.choose_symm_of_eq_add (n := r) (a := r-1) (b := 1) (by omega),
      Nat.choose_one_right, Nat.choose_symm_of_eq_add (n := n) (a := r-1) (b := k+2)
      (by dsimp [r]; omega)] at error
    have eqn := Nat.choose_succ_right_eq n (k+1)
    rw [show n-(k+1) = r by dsimp [r]; omega] at eqn
    have second : size * (k+2) ≤ N := transferPackingFactor error eqn hprec
    have both : size * max (n-k) (k+2) ≤ N := by
      rcases le_total (n-k) (k+2) with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    refine ⟨both, ?_⟩
    by_cases empty : size = 0
    · simpa [empty] using hN
    have hmax₁ := le_max_left (n-k) (k+2)
    have hmax₂ := le_max_right (n-k) (k+2)
    have strict : n < 2 * max (n-k) (k+2) := by omega
    calc
      n * size < (2 * max (n-k) (k+2)) * size :=
        Nat.mul_lt_mul_of_pos_right strict (Nat.pos_of_ne_zero empty)
      _ = 2 * (size * max (n-k) (k+2)) := by ac_rfl
      _ ≤ 2*N := Nat.mul_le_mul_left 2 both

end ProximityCoding.ReedSolomon.Parameters
