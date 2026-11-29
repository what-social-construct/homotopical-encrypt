module

public import Proximity.MCA.Syndrome
public import Proximity.MCA.Syndrome.Seventeen.Domain
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A rank obstruction on overlapping length-sixteen supports -/

set_option autoImplicit false

namespace ProximityCoding.MCA.LengthSixteenOverlap

open scoped BigOperators Matrix

abbrev K := ZMod 17

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

/-- The evaluation sites in consecutive order of the powers of (3). -/
def site : Fin 16 → K := ![1, 3, 9, 10, 13, 5, 15, 11, 16, 14, 8, 7, 4, 12, 2, 6]

theorem site_eq_pow (i : Fin 16) : site i = (3 : K) ^ i.val := by
  revert i
  decide

theorem generator_pow_length : (3 : K) ^ 16 = 1 := by decide

theorem site_injective : Function.Injective site := by
  have checked : ∀ i j : Fin 16, site i = site j → i = j := by decide
  exact fun _ _ h => checked _ _ h

def domain : ReedSolomon.SmoothEvaluationDomain K (Fin 16) where
  point := site
  injective_point := site_injective
  smooth := 16 ∣ Fintype.card K - 1

theorem domain_smooth : domain.smooth := by
  change 16 ∣ Fintype.card K - 1
  decide

def parameters : ReedSolomon.Parameters K (Fin 16) where
  domain := domain.toEvaluationDomain
  degreeBound := 8

/-- The fourth support differs between the excluded pattern and the survivor. -/
def supportIndex (survivor : Bool) : Fin 4 → Fin 4 → Fin 16 :=
  ![![0, 1, 2, 3], ![3, 4, 5, 6], ![6, 7, 8, 9],
    if survivor then ![0, 9, 11, 13] else ![0, 9, 10, 11]]

def support (survivor : Bool) (mark : Fin 4) : Finset (Fin 16) :=
  Finset.univ.image (supportIndex survivor mark)

/-- Both support patterns pass the same pair and triple occupancy tests. -/
theorem occupancy :
    ∀ survivor : Bool, (∀ a : Fin 4, (support survivor a).card = 4) ∧
      (∀ a b : Fin 4, a ≠ b → 7 ≤ (support survivor a ∪ support survivor b).card ∧
        (support survivor a ∪ support survivor b).card ≤ 8) ∧
      (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        (support survivor a ∪ support survivor b ∪ support survivor c).card = 10) ∧
      (Finset.univ.biUnion (support survivor)).card = 12 := by
  decide

/-- These are the syndrome columns with each nonzero site factor removed. -/
def supportMatrix (survivor : Bool) (mark : Fin 4) : Matrix (Fin 8) (Fin 4) K :=
  fun j i => site (supportIndex survivor mark i) ^ j.val

private def chooseBlock (b : Fin 3) : Matrix (Fin 4) (Fin 12) K :=
  fun j i => if i.val = 4 * b.val + j.val then 1 else 0

private theorem selectBlock (a b : Fin 3) :
    chooseBlock a * (chooseBlock b)ᵀ = if a = b then 1 else 0 := by
  revert a b
  decide +kernel

private def constantPart : Matrix (Fin 8) (Fin 12) K :=
  supportMatrix false 0 * chooseBlock 0

private def linearPart : Matrix (Fin 8) (Fin 12) K :=
  supportMatrix false 1 * chooseBlock 1

private def firstConstraint : Matrix (Fin 8) (Fin 12) K :=
  constantPart + linearPart - supportMatrix false 2 * chooseBlock 2

private def basis : Matrix (Fin 12) (Fin 4) K := !![
  0, 0, 13, 4;
  0, 0, 12, 1;
  0, 0, 16, 13;
  16, 0, 9, 7;
  1, 0, 0, 0;
  0, 0, 5, 4;
  0, 0, 7, 15;
  0, 1, 8, 16;
  0, 1, 0, 0;
  0, 0, 1, 8;
  0, 0, 1, 0;
  0, 0, 0, 1]

private def projection : Matrix (Fin 4) (Fin 12) K :=
  fun i j => if j = (![4, 8, 10, 11] : Fin 4 → Fin 12) i then 1 else 0

private def elimination : Matrix (Fin 12) (Fin 8) K := !![
  12, 10, 13, 3, 5, 1, 11, 14;
  10, 13, 4, 10, 5, 4, 4, 1;
  13, 4, 7, 6, 0, 7, 5, 9;
  3, 10, 6, 10, 10, 0, 11, 1;
  0, 0, 0, 0, 0, 0, 0, 0;
  5, 5, 0, 10, 4, 3, 2, 5;
  1, 4, 7, 0, 3, 15, 1, 3;
  11, 4, 5, 11, 2, 1, 3, 14;
  0, 0, 0, 0, 0, 0, 0, 0;
  3, 16, 8, 16, 12, 14, 3, 13;
  0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0]

private theorem kernel_certificate :
    projection * basis = 1 ∧ firstConstraint * basis = 0 ∧
      basis * projection = 1 - elimination * firstConstraint := by
  decide +kernel

/-- Rows are the coefficients of (X^j g(X)), where (g) vanishes exactly
on the sites of the fourth support. -/
private def fourthChecks (survivor : Bool) : Matrix (Fin 4) (Fin 8) K :=
  if survivor then !![
    3, 4, 9, 0, 1, 0, 0, 0;
    0, 3, 4, 9, 0, 1, 0, 0;
    0, 0, 3, 4, 9, 0, 1, 0;
    0, 0, 0, 3, 4, 9, 0, 1]
  else !![
    2, 4, 6, 4, 1, 0, 0, 0;
    0, 2, 4, 6, 4, 1, 0, 0;
    0, 0, 2, 4, 6, 4, 1, 0;
    0, 0, 0, 2, 4, 6, 4, 1]

private theorem fourthChecks_zero (survivor : Bool) :
    fourthChecks survivor * supportMatrix survivor 3 = 0 := by
  revert survivor
  decide +kernel

def reducedConstant (survivor : Bool) : Matrix (Fin 4) (Fin 4) K :=
  if survivor then !![5, 0, 3, 15; 16, 0, 5, 7; 7, 0, 4, 12; 2, 0, 10, 4]
  else !![12, 0, 13, 0; 1, 0, 1, 6; 10, 0, 10, 11; 15, 0, 13, 6]

def reducedLinear (survivor : Bool) : Matrix (Fin 4) (Fin 4) K :=
  if survivor then !![12, 13, 7, 10; 1, 8, 14, 13; 10, 1, 7, 4; 15, 15, 3, 2]
  else !![5, 2, 2, 10; 16, 13, 16, 2; 7, 8, 2, 9; 2, 1, 5, 10]

def reduced (survivor : Bool) (r : K) : Matrix (Fin 4) (Fin 4) K :=
  reducedConstant survivor + r • reducedLinear survivor

private theorem reduced_certificate (survivor : Bool) :
    fourthChecks survivor * constantPart * basis = reducedConstant survivor ∧
      fourthChecks survivor * linearPart * basis = reducedLinear survivor := by
  revert survivor
  decide +kernel

/-- The excluded chart has a quadratic residual after the two degenerate
challenge factors are removed. -/
theorem excluded_det (r : K) :
    (reduced false r).det = r * (r - 1) * (7 * r ^ 2 + 5 * r + 12) := by
  revert r
  decide +kernel

theorem survivor_det (r : K) :
    (reduced true r).det = 2 * r * (r - 1) * (r - 4) * (r - 11) := by
  revert r
  decide +kernel

open Polynomial in
/-- The monic normalization of the quadratic residual. -/
noncomputable def residualPolynomial : Polynomial K := X ^ 2 + 8 * X + 9

open Polynomial in
noncomputable def fieldQuotient : Polynomial K :=
  16 + X + 3 * X ^ 2 + X ^ 3 + 12 * X ^ 4 + 10 * X ^ 5 + 3 * X ^ 6 +
    11 * X ^ 8 + 11 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 6 * X ^ 12 +
    4 * X ^ 13 + 9 * X ^ 14 + X ^ 15

private theorem polynomial_char_seventeen : (17 : Polynomial K) = 0 := by
  rw [← Polynomial.C_ofNat 17, show (17 : K) = 0 by decide, Polynomial.C_0]

open Polynomial in
private theorem field_remainder :
    (X ^ 17 - X : Polynomial K) = 9 - 2 * X + residualPolynomial * fieldQuotient := by
  unfold residualPolynomial fieldQuotient
  linear_combination (-9 - 8 * X - 3 * X ^ 2 - 2 * X ^ 3 - 7 * X ^ 4 - 11 * X ^ 5 -
    7 * X ^ 6 - 2 * X ^ 7 - 6 * X ^ 8 - 11 * X ^ 9 - 9 * X ^ 10 -
    4 * X ^ 11 - 4 * X ^ 12 - 5 * X ^ 13 - 7 * X ^ 14 - 5 * X ^ 15 - X ^ 16) *
      polynomial_char_seventeen

open Polynomial in
/-- The residual and the base-field equation generate the unit ideal.
The two degenerate challenge factors have already been removed. -/
theorem residual_field_unit :
    (12 - 6 * (X + 4) * fieldQuotient) * residualPolynomial +
      6 * (X + 4) * (X ^ 17 - X) = (1 : Polynomial K) := by
  rw [field_remainder]
  unfold residualPolynomial
  linear_combination (6 * X + 19) * polynomial_char_seventeen

/-- The unit identity rules out a root over the challenge field. -/
theorem residual_ne_zero (r : K) : 7 * r ^ 2 + 5 * r + 12 ≠ 0 := by
  intro h
  have normal : residualPolynomial.eval r = 0 := by
    simp only [residualPolynomial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_ofNat]
    have char_seventeen : (17 : K) = 0 := by decide
    linear_combination (5 : K) * h - (2 * r ^ 2 + r + 3) * char_seventeen
  have pow_card : r ^ 17 - r = 0 := by
    exact sub_eq_zero.mpr (ZMod.pow_card r)
  have unit := congrArg (fun p : Polynomial K => p.eval r) residual_field_unit
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, normal, pow_card,
    mul_zero, add_zero] at unit
  exact zero_ne_one unit

theorem excluded_det_ne_zero (r : K) (h₀ : r ≠ 0) (h₁ : r ≠ 1) :
    (reduced false r).det ≠ 0 := by
  rw [excluded_det]
  exact mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)) (residual_ne_zero r)

/-- The four coefficient vectors exhibiting the surviving overlapping chart. -/
def witness : Fin 4 → Fin 4 → K :=
  ![![14, 8, 15, 4], ![11, 6, 15, 9], ![14, 3, 1, 13], ![15, 14, 5, 1]]

theorem witness_nonzero : ∀ i j, witness i j ≠ 0 := by decide

theorem witness_first :
    supportMatrix true 0 *ᵥ witness 0 + supportMatrix true 1 *ᵥ witness 1 =
      supportMatrix true 2 *ᵥ witness 2 := by
  decide +kernel

theorem witness_second :
    supportMatrix true 0 *ᵥ witness 0 + (4 : K) • (supportMatrix true 1 *ᵥ witness 1) =
      supportMatrix true 3 *ᵥ witness 3 := by
  decide +kernel

/-- The Fourier parity-check columns include the nonzero site factor. -/
def parityMatrix : Matrix (Fin 8) (Fin 16) K := fun j i => site i ^ (j.val + 1)

def parityCheck : (Fin 16 → K) →ₗ[K] (Fin 8 → K) :=
  parityMatrix.mulVecLin

private def evaluationMatrix : Matrix (Fin 16) (Fin 8) K :=
  fun i d => site i ^ d.val

private def coefficients : Matrix (Fin 8) (Fin 16) K :=
  fun d i => 16 * site i ^ (16 - d.val)

private def correction : Matrix (Fin 16) (Fin 8) K :=
  fun i j => 16 * site i ^ (15 - j.val)

private theorem parity_mul_evaluation : parityMatrix * evaluationMatrix = 0 := by
  decide +kernel

private theorem reconstruction : evaluationMatrix * coefficients + correction * parityMatrix = 1 := by
  decide +kernel

private theorem supportIndex_injective (survivor : Bool) (mark : Fin 4) :
    Function.Injective (supportIndex survivor mark) := by
  have checked : ∀ (a : Bool) (m i j : Fin 4),
      supportIndex a m i = supportIndex a m j → i = j := by decide
  exact fun _ _ h => checked _ _ _ _ h

private theorem site_nonzero (i : Fin 16) : site i ≠ 0 := by
  revert i
  decide

/-- Expand support coefficients to full error words, restoring the site factor. -/
def errorMatrix (survivor : Bool) (mark : Fin 4) : Matrix (Fin 16) (Fin 4) K :=
  fun i j => if i = supportIndex survivor mark j then (site i)⁻¹ else 0

private theorem parity_mul_error (survivor : Bool) (mark : Fin 4) :
    parityMatrix * errorMatrix survivor mark = supportMatrix survivor mark := by
  revert survivor mark
  decide +kernel

section Extension

variable (L : Type*) [Field L] [Algebra K L]

private abbrev liftMatrix {m n : Type*} (M : Matrix m n K) : Matrix m n L :=
  M.map (algebraMap K L)

/-- The same order-sixteen evaluation subgroup and degree bound over an
extension of the base field. -/
def parametersOver : ReedSolomon.Parameters L (Fin 16) where
  domain := ⟨fun i => algebraMap K L (site i), (algebraMap K L).injective.comp site_injective⟩
  degreeBound := 8

def parityCheckOver : (Fin 16 → L) →ₗ[L] (Fin 8 → L) :=
  (parityMatrix.map (algebraMap K L)).mulVecLin

def supportMatrixOver (survivor : Bool) (mark : Fin 4) : Matrix (Fin 8) (Fin 4) L :=
  (supportMatrix survivor mark).map (algebraMap K L)

def errorMatrixOver (survivor : Bool) (mark : Fin 4) : Matrix (Fin 16) (Fin 4) L :=
  (errorMatrix survivor mark).map (algebraMap K L)

private theorem codewordOver_iff_evaluation (w : Fin 16 → L) :
    (parametersOver L).Codeword w ↔ ∃ c : Fin 8 → L, liftMatrix L evaluationMatrix *ᵥ c = w := by
  constructor
  · rintro ⟨p, small, eval⟩
    refine ⟨fun d => p.coeff d.val, ?_⟩
    funext i
    rw [eval i]
    change (∑ d : Fin 8, algebraMap K L (site i ^ d.val) * p.coeff d.val) =
      p.eval (algebraMap K L (site i))
    rw [Polynomial.eval_eq_sum_range' (n := 8) small, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun _ _ => by rw [map_pow, mul_comm])
  · rintro ⟨c, rfl⟩
    refine ⟨∑ d : Fin 8, Polynomial.C (c d) * Polynomial.X ^ d.val, ?_, ?_⟩
    · have bounded : (∑ d : Fin 8, Polynomial.C (c d) * Polynomial.X ^ d.val).natDegree ≤ 7 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro d _
        exact (Polynomial.natDegree_C_mul_X_pow_le (c d) d.val).trans (Nat.le_of_lt_succ d.isLt)
      exact Nat.lt_succ_of_le bounded
    · intro i
      change (∑ d : Fin 8, algebraMap K L (site i ^ d.val) * c d) =
        (∑ d : Fin 8, Polynomial.C (c d) * Polynomial.X ^ d.val).eval (algebraMap K L (site i))
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl (fun _ _ => by rw [map_pow, mul_comm])

/-- The same Fourier parity check detects exactly the extension-field codewords. -/
theorem parityCheckOver_zero_iff (w : Fin 16 → L) :
    parityCheckOver L w = 0 ↔ (parametersOver L).toBlockCode.Codeword w := by
  let P := liftMatrix L parityMatrix
  let V := liftMatrix L evaluationMatrix
  let C := liftMatrix L coefficients
  let D := liftMatrix L correction
  have annihilates : P * V = 0 := by
    simpa only [P, V, liftMatrix, Matrix.map_mul, Matrix.map_zero _ (map_zero _)] using
      congrArg (fun M : Matrix (Fin 8) (Fin 8) K => liftMatrix L M) parity_mul_evaluation
  have reconstructs : V * C + D * P = 1 := by
    simpa only [V, C, D, P, liftMatrix, Matrix.map_mul, Matrix.map_add _ (map_add _),
      Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (fun M : Matrix (Fin 16) (Fin 16) K => liftMatrix L M) reconstruction
  change P *ᵥ w = 0 ↔ (parametersOver L).Codeword w
  rw [codewordOver_iff_evaluation]
  change P *ᵥ w = 0 ↔ ∃ c : Fin 8 → L, V *ᵥ c = w
  constructor
  · intro zero
    refine ⟨C *ᵥ w, ?_⟩
    have assembled := congrArg (fun M : Matrix (Fin 16) (Fin 16) L => M *ᵥ w) reconstructs
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, zero, Matrix.mulVec_zero,
      add_zero, Matrix.one_mulVec] using assembled
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_mulVec, annihilates, Matrix.zero_mulVec]

theorem parityCheckOver_errorMatrixOver (survivor : Bool) (mark : Fin 4) (a : Fin 4 → L) :
    parityCheckOver L (errorMatrixOver L survivor mark *ᵥ a) =
      supportMatrixOver L survivor mark *ᵥ a := by
  change liftMatrix L parityMatrix *ᵥ (errorMatrixOver L survivor mark *ᵥ a) = _
  rw [Matrix.mulVec_mulVec]
  congr 1
  rw [errorMatrixOver, supportMatrixOver, ← Matrix.map_mul, parity_mul_error]

private theorem errorMatrixOver_apply (survivor : Bool) (mark : Fin 4) (i : Fin 16) (j : Fin 4) :
    errorMatrixOver L survivor mark i j =
      if i = supportIndex survivor mark j then (algebraMap K L (site i))⁻¹ else 0 := by
  by_cases h : i = supportIndex survivor mark j <;> simp [errorMatrixOver, errorMatrix, h]

private theorem errorMatrixOver_outside (survivor : Bool) (mark : Fin 4) (a : Fin 4 → L)
    (i : Fin 16) (outside : i ∉ support survivor mark) :
    (errorMatrixOver L survivor mark *ᵥ a) i = 0 := by
  have unequal (j : Fin 4) : i ≠ supportIndex survivor mark j := by
    intro eq
    exact outside (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq.symm⟩)
  simp [Matrix.mulVec, dotProduct, errorMatrixOver_apply, unequal]

private theorem errorMatrixOver_represents (survivor : Bool) (mark : Fin 4) (e : Fin 16 → L)
    (outside : ∀ i, i ∉ support survivor mark → e i = 0) :
    ∃ a : Fin 4 → L, errorMatrixOver L survivor mark *ᵥ a = e := by
  refine ⟨fun j => algebraMap K L (site (supportIndex survivor mark j)) *
    e (supportIndex survivor mark j), ?_⟩
  funext i
  by_cases hi : i ∈ support survivor mark
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · have nonzero := (algebraMap K L).injective.ne (site_nonzero (supportIndex survivor mark j))
      simp [errorMatrixOver_apply, show algebraMap K L (site (supportIndex survivor mark j)) ≠ 0
        by simpa only [map_zero] using nonzero]
    · intro l _ unequal
      simp [errorMatrixOver_apply, (supportIndex_injective survivor mark).ne unequal.symm]
    · simp
  · exact (errorMatrixOver_outside L survivor mark _ i hi).trans (outside i hi).symm

/-- The support spans after extending the scalars describe exactly the
syndromes of errors on the four specified supports. -/
theorem errorSyndromesOver_iff (survivor : Bool) (mark : Fin 4) (y : Fin 8 → L) :
    y ∈ BlockCode.Syndrome.errorSyndromes (parityCheckOver L) (support survivor mark) ↔
      ∃ a : Fin 4 → L, supportMatrixOver L survivor mark *ᵥ a = y := by
  rw [BlockCode.Syndrome.mem_errorSyndromes]
  constructor
  · rintro ⟨e, outside, syndrome⟩
    obtain ⟨a, rfl⟩ := errorMatrixOver_represents L survivor mark e outside
    exact ⟨a, (parityCheckOver_errorMatrixOver L survivor mark a).symm.trans syndrome⟩
  · rintro ⟨a, rfl⟩
    exact ⟨errorMatrixOver L survivor mark *ᵥ a, errorMatrixOver_outside L survivor mark a,
      parityCheckOver_errorMatrixOver L survivor mark a⟩

def reducedOver (survivor : Bool) (r : L) : Matrix (Fin 4) (Fin 4) L :=
  (reducedConstant survivor).map (algebraMap K L) + r • (reducedLinear survivor).map (algebraMap K L)

end Extension

open Polynomial in
private noncomputable def reducedPolynomial : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
  fun i j => C (reducedConstant false i j) + X * C (reducedLinear false i j)

open Polynomial in
private noncomputable def determinantTarget : Polynomial K :=
  X * (X - 1) * (7 * X ^ 2 + 5 * X + 12)

open Polynomial in
private theorem reducedPolynomial_det_degree : reducedPolynomial.det.natDegree ≤ 4 := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, 1 := by
      apply Finset.sum_le_sum
      intro i _
      unfold reducedPolynomial
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by simp)
    _ = 4 := by simp

open Polynomial in
private theorem determinantTarget_degree : determinantTarget.natDegree ≤ 4 := by
  unfold determinantTarget
  have degreeLinear : (X - 1 : Polynomial K).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (X : Polynomial K) 1
  have degreeQuadratic : (7 * X ^ 2 + 5 * X + 12 : Polynomial K).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simp [natDegree_pow])
    · exact natDegree_mul_le.trans (by simp)
  have degreeProduct : (X * (X - 1) : Polynomial K).natDegree ≤ 2 := by
    exact natDegree_mul_le.trans (by rw [natDegree_X]; exact Nat.add_le_add_left degreeLinear 1)
  exact natDegree_mul_le.trans (add_le_add degreeProduct degreeQuadratic)

open Polynomial in
private theorem map_reducedPolynomial {L : Type*} [Field L] [Algebra K L] (r : L) :
    (eval₂RingHom (algebraMap K L) r).mapMatrix reducedPolynomial = reducedOver L false r := by
  ext i j
  change (reducedPolynomial i j).eval₂ (algebraMap K L) r = _
  simp only [reducedPolynomial, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, reducedOver,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

open Polynomial in
private theorem reducedPolynomial_det : reducedPolynomial.det = determinantTarget := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
  · intro r
    have h := (eval₂RingHom (algebraMap K K) r).map_det reducedPolynomial
    rw [map_reducedPolynomial] at h
    change reducedPolynomial.det.eval r = (reducedOver K false r).det at h
    have same : reducedOver K false r = reduced false r := rfl
    simp only [id, h, same, excluded_det, determinantTarget, eval_mul, eval_sub, eval_add, eval_pow,
      eval_X, eval_one, eval_ofNat]
  · exact lt_of_le_of_lt (max_le reducedPolynomial_det_degree determinantTarget_degree) (by decide)

/-- The determinant factorization is preserved in every extension
of the base field. -/
theorem excluded_det_over (L : Type*) [Field L] [Algebra K L] (r : L) :
    (reducedOver L false r).det = r * (r - 1) * (7 * r ^ 2 + 5 * r + 12) := by
  have h := (Polynomial.eval₂RingHom (algebraMap K L) r).map_det reducedPolynomial
  rw [map_reducedPolynomial, reducedPolynomial_det] at h
  rw [← h]
  change determinantTarget.eval₂ (algebraMap K L) r = _
  simp [determinantTarget]

section Extension

variable (L : Type*) [Field L] [Algebra K L]

private def blockVectorOver (a b c : Fin 4 → L) : Fin 12 → L :=
  (liftMatrix L (chooseBlock 0))ᵀ *ᵥ a + (liftMatrix L (chooseBlock 1))ᵀ *ᵥ b +
    (liftMatrix L (chooseBlock 2))ᵀ *ᵥ c

private theorem selectBlockOver (a b : Fin 3) :
    liftMatrix L (chooseBlock a) * (liftMatrix L (chooseBlock b))ᵀ =
      if a = b then 1 else 0 := by
  change (chooseBlock a).map (algebraMap K L) * ((chooseBlock b).map (algebraMap K L))ᵀ = _
  rw [← Matrix.transpose_map, ← Matrix.map_mul, selectBlock]
  split <;> simp [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]

private theorem select_first_over (a b c : Fin 4 → L) :
    liftMatrix L (chooseBlock 0) *ᵥ blockVectorOver L a b c = a := by
  simp [blockVectorOver, Matrix.mulVec_add, Matrix.mulVec_mulVec, selectBlockOver]

private theorem select_second_over (a b c : Fin 4 → L) :
    liftMatrix L (chooseBlock 1) *ᵥ blockVectorOver L a b c = b := by
  simp [blockVectorOver, Matrix.mulVec_add, Matrix.mulVec_mulVec, selectBlockOver]

private theorem select_third_over (a b c : Fin 4 → L) :
    liftMatrix L (chooseBlock 2) *ᵥ blockVectorOver L a b c = c := by
  simp [blockVectorOver, Matrix.mulVec_add, Matrix.mulVec_mulVec, selectBlockOver]

private theorem constantPart_over :
    liftMatrix L constantPart = supportMatrixOver L false 0 * liftMatrix L (chooseBlock 0) :=
  Matrix.map_mul

private theorem linearPart_over :
    liftMatrix L linearPart = supportMatrixOver L false 1 * liftMatrix L (chooseBlock 1) :=
  Matrix.map_mul

private theorem firstConstraint_apply_over (a b c : Fin 4 → L) :
    liftMatrix L firstConstraint *ᵥ blockVectorOver L a b c =
      supportMatrixOver L false 0 *ᵥ a + supportMatrixOver L false 1 *ᵥ b -
        supportMatrixOver L false 2 *ᵥ c := by
  have h : liftMatrix L firstConstraint = liftMatrix L constantPart + liftMatrix L linearPart -
      supportMatrixOver L false 2 * liftMatrix L (chooseBlock 2) := by
    simp only [firstConstraint, supportMatrixOver, liftMatrix, Matrix.map_add _ (map_add _),
      Matrix.map_sub _ (map_sub _), Matrix.map_mul]
  simp only [h, constantPart_over, linearPart_over, Matrix.sub_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, select_first_over, select_second_over, select_third_over]

private theorem reconstruct_over (v : Fin 12 → L) (h : liftMatrix L firstConstraint *ᵥ v = 0) :
    liftMatrix L basis *ᵥ (liftMatrix L projection *ᵥ v) = v := by
  have kernel : liftMatrix L basis * liftMatrix L projection =
      1 - liftMatrix L elimination * liftMatrix L firstConstraint := by
    simpa only [liftMatrix, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_sub _ (map_sub _)] using
      congrArg (fun M : Matrix (Fin 12) (Fin 12) K => liftMatrix L M) kernel_certificate.2.2
  rw [Matrix.mulVec_mulVec, kernel, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, sub_zero]

private theorem fourthChecks_zero_over :
    liftMatrix L (fourthChecks false) * supportMatrixOver L false 3 = 0 := by
  simpa only [supportMatrixOver, liftMatrix, Matrix.map_mul, Matrix.map_zero _ (map_zero _)] using
    congrArg (fun M : Matrix (Fin 4) (Fin 4) K => liftMatrix L M) (fourthChecks_zero false)

private theorem reduced_certificate_over :
    liftMatrix L (fourthChecks false) * liftMatrix L constantPart * liftMatrix L basis =
      liftMatrix L (reducedConstant false) ∧
    liftMatrix L (fourthChecks false) * liftMatrix L linearPart * liftMatrix L basis =
      liftMatrix L (reducedLinear false) := by
  constructor
  · simpa only [liftMatrix, Matrix.map_mul] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) K => liftMatrix L M) (reduced_certificate false).1
  · simpa only [liftMatrix, Matrix.map_mul] using
      congrArg (fun M : Matrix (Fin 4) (Fin 4) K => liftMatrix L M) (reduced_certificate false).2

private theorem normalized_zero_over (r : L) (det_ne : (reducedOver L false r).det ≠ 0)
    (a b c d : Fin 4 → L)
    (first : supportMatrixOver L false 0 *ᵥ a + supportMatrixOver L false 1 *ᵥ b =
      supportMatrixOver L false 2 *ᵥ c)
    (second : supportMatrixOver L false 0 *ᵥ a + r • (supportMatrixOver L false 1 *ᵥ b) =
      supportMatrixOver L false 3 *ᵥ d) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let w := blockVectorOver L a b c
  have hw : liftMatrix L firstConstraint *ᵥ w = 0 := by
    rw [firstConstraint_apply_over, first, sub_self]
  let z := liftMatrix L projection *ᵥ w
  let Q := liftMatrix L (fourthChecks false)
  let A := liftMatrix L constantPart
  let B := liftMatrix L linearPart
  let U := liftMatrix L basis
  have hz : U *ᵥ z = w := reconstruct_over L w hw
  have hCheck : (Q * A) *ᵥ w + r • ((Q * B) *ᵥ w) = 0 := by
    rw [← Matrix.mulVec_mulVec w Q A, ← Matrix.mulVec_mulVec w Q B, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_add]
    simp only [A, B, w, constantPart_over, linearPart_over, ← Matrix.mulVec_mulVec,
      select_first_over, select_second_over]
    rw [second, Matrix.mulVec_mulVec, show Q * supportMatrixOver L false 3 = 0 from
      fourthChecks_zero_over L, Matrix.zero_mulVec]
  have hReduced : reducedOver L false r *ᵥ z = 0 := by
    change (liftMatrix L (reducedConstant false) + r • liftMatrix L (reducedLinear false)) *ᵥ z = 0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec,
      ← (reduced_certificate_over L).1, ← (reduced_certificate_over L).2,
      ← Matrix.mulVec_mulVec z (Q * A) U, ← Matrix.mulVec_mulVec z (Q * B) U, hz]
    exact hCheck
  have hzZero : z = 0 := Matrix.eq_zero_of_mulVec_eq_zero det_ne hReduced
  have hwZero : w = 0 := hz.symm.trans (by rw [hzZero, Matrix.mulVec_zero])
  refine ⟨(select_first_over L a b c).symm.trans ?_, (select_second_over L a b c).symm.trans ?_,
    (select_third_over L a b c).symm.trans ?_⟩
  all_goals change liftMatrix L (chooseBlock _) *ᵥ w = 0; rw [hwZero, Matrix.mulVec_zero]

/-- Four distinct bad challenges on the first overlap pattern over an
extension field force a zero of the monic quadratic residual. -/
theorem exists_residual_root_of_badOnSupports (line : AffineLine (Fin 16) L)
    (γ : Fin 4 → L) (injective : Function.Injective γ)
    (bad : ∀ mark, (parametersOver L).toBlockCode.BadOnSet line (γ mark)
      (Finset.univ \ support false mark)) :
    ∃ r : L, r ^ 2 + 8 * r + 9 = 0 := by
  let y (t : L) := parityCheckOver L line.base + t • parityCheckOver L line.direction
  have conditions (m : Fin 4) :=
    (BlockCode.Syndrome.badOnSet_iff (parametersOver L).toBlockCode (parityCheckOver L)
      (parityCheckOver_zero_iff L) line (γ m) (support false m)).mp (bad m)
  choose h matrix_h using fun m => (errorSyndromesOver_iff L false m (y (γ m))).mp (conditions m).1
  let diff := γ 1 - γ 0
  have diff_ne : diff ≠ 0 := sub_ne_zero.mpr (injective.ne (by decide))
  have eta₂ : γ 1 - γ 2 ≠ 0 := sub_ne_zero.mpr (injective.ne (by decide))
  have eta₃ : γ 1 - γ 3 ≠ 0 := sub_ne_zero.mpr (injective.ne (by decide))
  have theta₂ : γ 2 - γ 0 ≠ 0 := sub_ne_zero.mpr (injective.ne (by decide))
  have theta₃ : γ 3 - γ 0 ≠ 0 := sub_ne_zero.mpr (injective.ne (by decide))
  let r := (γ 1 - γ 2) * (γ 3 - γ 0) / ((γ 1 - γ 3) * (γ 2 - γ 0))
  have r₀ : r ≠ 0 := div_ne_zero (mul_ne_zero eta₂ theta₃) (mul_ne_zero eta₃ theta₂)
  have r₁ : r ≠ 1 := by
    intro eq
    have equal : (γ 1 - γ 2) * (γ 3 - γ 0) = (γ 1 - γ 3) * (γ 2 - γ 0) := by
      simpa only [one_mul] using (div_eq_iff (mul_ne_zero eta₃ theta₂)).mp eq
    have crossed : (γ 1 - γ 2) * (γ 3 - γ 0) - (γ 1 - γ 3) * (γ 2 - γ 0) =
          diff * (γ 3 - γ 2) := by dsimp [diff]; ring
    rw [equal, sub_self] at crossed
    exact (mul_ne_zero diff_ne (sub_ne_zero.mpr (injective.ne (by decide)))) crossed.symm
  have interpolate (t : L) : (γ 1 - t) • y (γ 0) + (t - γ 0) • y (γ 1) = diff • y t := by
    funext j
    simp only [diff, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let a := (γ 1 - γ 2) • h 0
  let b := (γ 2 - γ 0) • h 1
  let c := diff • h 2
  let ratio := (γ 1 - γ 2) / (γ 1 - γ 3)
  let d := (ratio * diff) • h 3
  have first : supportMatrixOver L false 0 *ᵥ a + supportMatrixOver L false 1 *ᵥ b =
      supportMatrixOver L false 2 *ᵥ c := by
    simpa only [a, b, c, Matrix.mulVec_smul, matrix_h] using interpolate (γ 2)
  have scaleEta : ratio * (γ 1 - γ 3) = γ 1 - γ 2 := div_mul_cancel₀ _ eta₃
  have scaleTheta : r * (γ 2 - γ 0) = ratio * (γ 3 - γ 0) := by
    dsimp [r, ratio]
    field_simp
  have second : supportMatrixOver L false 0 *ᵥ a + r • (supportMatrixOver L false 1 *ᵥ b) =
      supportMatrixOver L false 3 *ᵥ d := by
    simp only [a, b, d, Matrix.mulVec_smul, matrix_h, smul_smul, scaleTheta]
    simpa only [smul_add, smul_smul, scaleEta] using
      congrArg (fun t : Fin 8 → L => ratio • t) (interpolate (γ 3))
  have det_zero : (reducedOver L false r).det = 0 := by
    by_contra det_ne
    obtain ⟨aZero, bZero, _⟩ := normalized_zero_over L r det_ne a b c d first second
    have zero₀ : y (γ 0) = 0 := by
      have scaled : (γ 1 - γ 2) • y (γ 0) = 0 := by
        rw [← matrix_h, ← Matrix.mulVec_smul, ← show a = (γ 1 - γ 2) • h 0 from rfl,
          aZero, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp scaled).resolve_left eta₂
    have zero₁ : y (γ 1) = 0 := by
      have scaled : (γ 2 - γ 0) • y (γ 1) = 0 := by
        rw [← matrix_h, ← Matrix.mulVec_smul, ← show b = (γ 2 - γ 0) • h 1 from rfl,
          bZero, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp scaled).resolve_left theta₂
    have allZero (t : L) : y t = 0 := by
      have equation := (interpolate t).symm
      rw [zero₀, zero₁, smul_zero, smul_zero, add_zero] at equation
      exact (smul_eq_zero.mp equation).resolve_left diff_ne
    have baseZero : parityCheckOver L line.base = 0 := by simpa [y] using allZero 0
    have directionZero : parityCheckOver L line.direction = 0 := by
      simpa [y, baseZero] using allZero 1
    apply (conditions 0).2
    rw [baseZero, directionZero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  rw [excluded_det_over] at det_zero
  have root := (mul_eq_zero.mp det_zero).resolve_left (mul_ne_zero r₀ (sub_ne_zero.mpr r₁))
  have char_seventeen : (17 : L) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap K L) (show (17 : K) = 0 by decide)
  refine ⟨r, ?_⟩
  linear_combination (5 : L) * root - (2 * r ^ 2 + r + 3) * char_seventeen

end Extension

/-- The base-field instance of the parity-check kernel statement. -/
theorem parityCheck_zero_iff (w : Fin 16 → K) :
    parityCheck w = 0 ↔ parameters.toBlockCode.Codeword w :=
  parityCheckOver_zero_iff K w

/-- The base-field support matrices give exactly the error-syndrome spaces. -/
theorem errorSyndromes_iff (survivor : Bool) (mark : Fin 4) (y : Fin 8 → K) :
    y ∈ BlockCode.Syndrome.errorSyndromes parityCheck (support survivor mark) ↔
      ∃ a : Fin 4 → K, supportMatrix survivor mark *ᵥ a = y :=
  errorSyndromesOver_iff K survivor mark y

/-- The exclusion acts on the original four syndrome spans, before any
elimination coordinates are chosen. -/
theorem normalized_exclusion (r : K) (h₀ : r ≠ 0) (h₁ : r ≠ 1)
    (a b c d : Fin 4 → K)
    (first : supportMatrix false 0 *ᵥ a + supportMatrix false 1 *ᵥ b =
      supportMatrix false 2 *ᵥ c)
    (second : supportMatrix false 0 *ᵥ a + r • (supportMatrix false 1 *ᵥ b) =
      supportMatrix false 3 *ᵥ d) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  normalized_zero_over K r (excluded_det_ne_zero r h₀ h₁) a b c d first second

/-- No line is bad on the excluded four supports at four distinct challenges. -/
theorem excluded_chart (L : AffineLine (Fin 16) K) (γ : Fin 4 → K)
    (injective : Function.Injective γ) :
    ¬ ∀ mark, parameters.toBlockCode.BadOnSet L (γ mark)
      (Finset.univ \ support false mark) := by
  intro bad
  obtain ⟨r, root⟩ := exists_residual_root_of_badOnSupports K L γ injective bad
  apply residual_ne_zero r
  have char_seventeen : (17 : K) = 0 := by decide
  linear_combination (7 : K) * root - (3 * r + 3) * char_seventeen

/-- A received line witnessing the surviving support chart. -/
def witnessLine : AffineLine (Fin 16) K :=
  let a := errorMatrix true 0 *ᵥ witness 0
  let b := errorMatrix true 1 *ᵥ witness 1
  ⟨a, a + (2 : K) • b⟩

def witnessChallenge : Fin 4 → K := ![0, 16, 1, 15]

theorem witnessChallenge_injective : Function.Injective witnessChallenge := by
  have check : ∀ i j : Fin 4, witnessChallenge i = witnessChallenge j → i = j := by decide
  exact fun _ _ h => check _ _ h

private def witnessScale : Fin 4 → K := ![1, 15, 2, 16]

private theorem witness_hit (m : Fin 4) :
    parityCheck witnessLine.base + witnessChallenge m • parityCheck witnessLine.direction =
      supportMatrix true m *ᵥ (witnessScale m • witness m) := by
  revert m
  decide +kernel

private def witnessCheck (m : Fin 4) : Matrix (Fin 1) (Fin 8) K := fun _ =>
  (![![15, 8, 16, 11, 1, 0, 0, 0], ![9, 10, 2, 8, 1, 0, 0, 0],
    ![2, 4, 13, 12, 1, 0, 0, 0], ![3, 4, 9, 0, 1, 0, 0, 0]] : Fin 4 → Fin 8 → K) m

private theorem witnessCheck_annihilates (m : Fin 4) :
    witnessCheck m * supportMatrix true m = 0 := by
  revert m
  decide +kernel

private theorem witnessCheck_detects (m : Fin 4) :
    witnessCheck m *ᵥ (if m = 0 then parityCheck witnessLine.direction
      else parityCheck witnessLine.base) ≠ 0 := by
  revert m
  decide +kernel

/-- The survivor has four bad challenges on the four prescribed supports. -/
theorem survivor_chart (m : Fin 4) :
    parameters.toBlockCode.BadOnSet witnessLine (witnessChallenge m)
      (Finset.univ \ support true m) := by
  apply (BlockCode.Syndrome.badOnSet_iff parameters.toBlockCode parityCheck
    parityCheck_zero_iff witnessLine (witnessChallenge m) (support true m)).mpr
  constructor
  · rw [witness_hit]
    exact (errorSyndromes_iff true m _).mpr ⟨_, rfl⟩
  · intro both
    have inSpace : (if m = 0 then parityCheck witnessLine.direction else parityCheck witnessLine.base)
        ∈ BlockCode.Syndrome.errorSyndromes parityCheck (support true m) := by
      split
      · exact both.2
      · exact both.1
    obtain ⟨a, ha⟩ := (errorSyndromes_iff true m _).mp inSpace
    exact witnessCheck_detects m (by rw [← ha, Matrix.mulVec_mulVec,
      witnessCheck_annihilates, Matrix.zero_mulVec])

end ProximityCoding.MCA.LengthSixteenOverlap
