module

public import Proximity.MCA.LengthSixteenOverlap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A same-set witness on the quadratic support chart -/

set_option autoImplicit false

namespace ProximityCoding.MCA.LengthSixteenOverlap

open scoped Matrix

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

variable {L : Type*} [Field L] [Algebra K L]

private def combine {ι : Type*} (t : L) (u v : ι → K) : ι → L :=
  (algebraMap K L ∘ u) + t • (algebraMap K L ∘ v)

private theorem combine_mulVec {ι κ : Type*} [Fintype κ] (M : Matrix ι κ K)
    (t : L) (u v : κ → K) :
    M.map (algebraMap K L) *ᵥ combine t u v = combine t (M *ᵥ u) (M *ᵥ v) := by
  have mapped (w : κ → K) : M.map (algebraMap K L) *ᵥ (algebraMap K L ∘ w) =
      algebraMap K L ∘ (M *ᵥ w) := by
    funext i
    exact (RingHom.map_mulVec (algebraMap K L) M w i).symm
  simp only [combine, Matrix.mulVec_add, Matrix.mulVec_smul, mapped]

private theorem combine_add {ι : Type*} (t : L) (a b c d : ι → K) :
    combine t a b + combine t c d = combine t (a + c) (b + d) := by
  funext i
  simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_add]
  ring

private theorem combine_smul {ι : Type*} {t : L} (square : t ^ 2 = 12)
    (a b : K) (u v : ι → K) :
    (algebraMap K L a + t * algebraMap K L b) • combine t u v =
      combine t (a • u + (b * 12) • v) (a • v + b • u) := by
  funext i
  simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_add,
    map_mul, map_ofNat]
  linear_combination (algebraMap K L b * algebraMap K L (v i)) * square

private theorem combine_two_smul {ι : Type*} {t : L} (square : t ^ 2 = 12)
    (u v : ι → K) : (2 : L) • combine t u v = combine t ((2 : K) • u) ((2 : K) • v) := by
  simpa only [map_ofNat, map_zero, mul_zero, add_zero, zero_mul, zero_smul] using
    combine_smul square (2 : K) 0 u v

private theorem quadratic_coordinate_ne_zero {t : L} (square : t ^ 2 = 12)
    (a b : K) (nonzero : b ≠ 0) : algebraMap K L a + t * algebraMap K L b ≠ 0 := by
  have noSquare : ∀ x : K, x ^ 2 ≠ 12 := by decide
  intro zero
  have mapNonzero : algebraMap K L b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr nonzero
  have coordinate : t = algebraMap K L (-a / b) := by
    rw [map_div₀, map_neg]
    apply (eq_div_iff mapNonzero).mpr
    linear_combination zero
  apply noSquare (-a / b)
  apply (algebraMap K L).injective
  simpa only [map_pow, map_ofNat, ← coordinate] using square

private def constantCoefficients : Fin 4 → Fin 4 → K :=
  ![![12, 15, 3, 14], ![10, 2, 13, 4], ![11, 14, 14, 0], ![3, 4, 15, 1]]

private def linearCoefficients : Fin 4 → Fin 4 → K :=
  ![![6, 3, 15, 6], ![7, 9, 10, 14], ![16, 15, 6, 16], ![5, 2, 12, 0]]

private def constantSyndrome (m : Fin 4) : Fin 8 → K :=
  supportMatrix false m *ᵥ constantCoefficients m

private def linearSyndrome (m : Fin 4) : Fin 8 → K :=
  supportMatrix false m *ᵥ linearCoefficients m

private def liftedCoefficients (t : L) (m : Fin 4) : Fin 4 → L :=
  combine t (constantCoefficients m) (linearCoefficients m)

private def liftedSyndrome (t : L) (m : Fin 4) : Fin 8 → L :=
  combine t (constantSyndrome m) (linearSyndrome m)

private theorem liftedSyndrome_eq (t : L) (m : Fin 4) :
    supportMatrixOver L false m *ᵥ liftedCoefficients t m = liftedSyndrome t m :=
  combine_mulVec _ _ _ _

private theorem chart_coefficients :
    (constantSyndrome 0 + constantSyndrome 1 = constantSyndrome 2) ∧
      (linearSyndrome 0 + linearSyndrome 1 = linearSyndrome 2) ∧
      (constantSyndrome 0 + ((13 : K) • constantSyndrome 1 + (11 * 12 : K) • linearSyndrome 1) =
        constantSyndrome 3) ∧
      (linearSyndrome 0 + ((13 : K) • linearSyndrome 1 + (11 : K) • constantSyndrome 1) =
        linearSyndrome 3) := by
  decide +kernel

private theorem first_hit (t : L) : liftedSyndrome t 0 + liftedSyndrome t 1 = liftedSyndrome t 2 := by
  simp only [liftedSyndrome, combine_add, chart_coefficients.1, chart_coefficients.2.1]

private theorem fourth_hit {t r : L} (square : t ^ 2 = 12) (normalized : r = 13 + 11 * t) :
    liftedSyndrome t 0 + r • liftedSyndrome t 1 = liftedSyndrome t 3 := by
  have scalar : r = algebraMap K L (13 : K) + t * algebraMap K L (11 : K) := by
    simpa only [map_ofNat, mul_comm t] using normalized
  simp only [liftedSyndrome, scalar, combine_smul square, combine_add,
    chart_coefficients.2.2.1, chart_coefficients.2.2.2]

private def detector (m : Fin 4) : Matrix (Fin 1) (Fin 8) K := fun _ =>
  (![![15, 8, 16, 11, 1, 0, 0, 0], ![9, 10, 2, 8, 1, 0, 0, 0],
    ![2, 4, 13, 12, 1, 0, 0, 0], ![2, 4, 6, 4, 1, 0, 0, 0]] : Fin 4 → Fin 8 → K) m

private def detectorConstant : Fin 4 → K := ![5, 10, 8, 13]

private def detectorLinear : Fin 4 → K := ![2, 6, 14, 9]

private theorem detector_certificate (m : Fin 4) :
    detector m * supportMatrix false m = 0 ∧
      detector m *ᵥ (if m = 0 then constantSyndrome 0 + (2 : K) • constantSyndrome 1
        else constantSyndrome 0) = (fun _ => detectorConstant m) ∧
      detector m *ᵥ (if m = 0 then linearSyndrome 0 + (2 : K) • linearSyndrome 1
        else linearSyndrome 0) = (fun _ => detectorLinear m) := by
  revert m
  decide +kernel

private theorem detector_linear_ne_zero (m : Fin 4) : detectorLinear m ≠ 0 := by
  revert m
  decide

private theorem detector_in_extension {t : L} (square : t ^ 2 = 12) (m : Fin 4) :
    (detector m).map (algebraMap K L) *ᵥ
      (if m = 0 then liftedSyndrome t 0 + (2 : L) • liftedSyndrome t 1
        else liftedSyndrome t 0) ≠ 0 := by
  have combined : (if m = 0 then liftedSyndrome t 0 + (2 : L) • liftedSyndrome t 1
        else liftedSyndrome t 0) = combine t
      (if m = 0 then constantSyndrome 0 + (2 : K) • constantSyndrome 1 else constantSyndrome 0)
      (if m = 0 then linearSyndrome 0 + (2 : K) • linearSyndrome 1 else linearSyndrome 0) := by
    by_cases zero : m = 0
    · simp only [zero, ite_true, liftedSyndrome, combine_two_smul square, combine_add]
    · simp only [zero, ite_false, liftedSyndrome]
  rw [combined, combine_mulVec, (detector_certificate m).2.1, (detector_certificate m).2.2]
  intro vanishes
  exact quadratic_coordinate_ne_zero square _ _ (detector_linear_ne_zero m)
    (by simpa only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.zero_apply] using congrFun vanishes 0)

private theorem detector_annihilates_in_extension (m : Fin 4) :
    (detector m).map (algebraMap K L) * supportMatrixOver L false m = 0 := by
  change (detector m).map (algebraMap K L) * (supportMatrix false m).map (algebraMap K L) = 0
  rw [← Matrix.map_mul, (detector_certificate m).1, Matrix.map_zero _ (map_zero _)]

private theorem root_not_in_base {r : L} (root : r ^ 2 + 8 * r + 9 = 0) (a : K) :
    r ≠ algebraMap K L a := by
  have noRoot : ∀ x : K, x ^ 2 + 8 * x + 9 ≠ 0 := by decide
  intro equal
  apply noRoot a
  apply (algebraMap K L).injective
  simpa only [equal, map_add, map_mul, map_pow, map_ofNat, map_zero] using root

private def extensionChallenge (r : L) : Fin 4 → L := ![0, -1, 1, r / (2 - r)]

/-- Every root of the residual over a challenge field gives a received line
and four distinct challenges that are bad on the specified agreement sets. -/
theorem exists_badOnSupports_of_residual_root (L : Type*) [Field L] [Algebra K L]
    (r : L) (root : r ^ 2 + 8 * r + 9 = 0) :
    ∃ (line : AffineLine (Fin 16) L) (γ : Fin 4 → L), Function.Injective γ ∧
      ∀ m, (parametersOver L).toBlockCode.BadOnSet line (γ m)
        (Finset.univ \ support false m) := by
  have charSeventeen : (17 : L) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap K L) (show (17 : K) = 0 by decide)
  let t := 14 * r + 5
  have square : t ^ 2 = 12 := by
    dsimp only [t]
    linear_combination (9 : L) * root + (11 * r ^ 2 + 4 * r - 4) * charSeventeen
  have normalized : r = 13 + 11 * t := by
    dsimp only [t]
    linear_combination -(4 + 9 * r) * charSeventeen
  have rZero : r ≠ 0 := by simpa only [map_zero] using root_not_in_base root 0
  have rOne : r ≠ 1 := by simpa only [map_one] using root_not_in_base root 1
  have rTwo : r ≠ 2 := by simpa only [map_ofNat] using root_not_in_base root 2
  have twoNonzero : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      (show (2 : K) ≠ 0 by decide)
  have denom : (2 : L) - r ≠ 0 := sub_ne_zero.mpr rTwo.symm
  have thirdZero : r / (2 - r) ≠ 0 := div_ne_zero rZero denom
  have thirdOne : r / (2 - r) ≠ 1 := by
    intro equal
    have crossed := (div_eq_iff denom).mp equal
    have scaled : (2 : L) * (r - 1) = 0 := by linear_combination 1 * crossed
    exact (mul_ne_zero twoNonzero (sub_ne_zero.mpr rOne)) scaled
  have thirdNegativeOne : r / (2 - r) ≠ -1 := by
    intro equal
    have crossed := (div_eq_iff denom).mp equal
    exact twoNonzero (by linear_combination crossed)
  have negativeOneNeOne : (-1 : L) ≠ 1 := by
    intro equal
    exact twoNonzero (by linear_combination -equal)
  have negativeOneNeZero : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have distinct : Function.Injective (extensionChallenge r) := by
    intro i j same
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact zero_ne_one same
      | exact one_ne_zero same
      | exact negativeOneNeZero same
      | exact negativeOneNeZero same.symm
      | exact negativeOneNeOne same
      | exact negativeOneNeOne same.symm
      | exact thirdZero same
      | exact thirdZero same.symm
      | exact thirdOne same
      | exact thirdOne same.symm
      | exact thirdNegativeOne same
      | exact thirdNegativeOne same.symm
  let a := errorMatrixOver L false 0 *ᵥ liftedCoefficients t 0
  let b := errorMatrixOver L false 1 *ᵥ liftedCoefficients t 1
  let line : AffineLine (Fin 16) L := ⟨a, a + (2 : L) • b⟩
  let S := liftedSyndrome t
  let scale : Fin 4 → L := ![1, -2, 2, 1 + r / (2 - r)]
  have base : parityCheckOver L line.base = S 0 :=
    (parityCheckOver_errorMatrixOver L false 0 _).trans (liftedSyndrome_eq t 0)
  have direction : parityCheckOver L line.direction = S 0 + (2 : L) • S 1 := by
    change parityCheckOver L (a + (2 : L) • b) = _
    rw [map_add, map_smul, show parityCheckOver L a = S 0 from base]
    rw [show parityCheckOver L b = S 1 from
      (parityCheckOver_errorMatrixOver L false 1 _).trans (liftedSyndrome_eq t 1)]
  have hits (m : Fin 4) :
      parityCheckOver L line.base + extensionChallenge r m • parityCheckOver L line.direction =
        scale m • S m := by
    rw [base, direction]
    fin_cases m
    · change S 0 + (0 : L) • (S 0 + (2 : L) • S 1) = (1 : L) • S 0
      simp
    · change S 0 + (-1 : L) • (S 0 + (2 : L) • S 1) = (-2 : L) • S 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · change S 0 + (1 : L) • (S 0 + (2 : L) • S 1) = (2 : L) • S 2
      rw [← show S 0 + S 1 = S 2 from first_hit t]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · change S 0 + (r / (2 - r)) • (S 0 + (2 : L) • S 1) = (1 + r / (2 - r)) • S 3
      rw [← show S 0 + r • S 1 = S 3 from fourth_hit square normalized]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [denom]
      ring
  refine ⟨line, extensionChallenge r, distinct, ?_⟩
  intro m
  apply (BlockCode.Syndrome.badOnSet_iff (parametersOver L).toBlockCode (parityCheckOver L)
    (parityCheckOver_zero_iff L) line (extensionChallenge r m) (support false m)).mpr
  constructor
  · rw [hits m]
    exact (errorSyndromesOver_iff L false m _).mpr
      ⟨scale m • liftedCoefficients t m, by rw [Matrix.mulVec_smul, liftedSyndrome_eq]⟩
  · intro both
    have inSpace : (if m = 0 then parityCheckOver L line.direction else parityCheckOver L line.base)
        ∈ BlockCode.Syndrome.errorSyndromes (parityCheckOver L) (support false m) := by
      split
      · exact both.2
      · exact both.1
    obtain ⟨v, image⟩ := (errorSyndromesOver_iff L false m _).mp inSpace
    rw [base, direction] at image
    exact detector_in_extension square m (by rw [← image, Matrix.mulVec_mulVec,
      detector_annihilates_in_extension, Matrix.zero_mulVec])

end ProximityCoding.MCA.LengthSixteenOverlap
