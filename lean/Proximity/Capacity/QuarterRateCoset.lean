module

public import Proximity.Capacity.LocatorPrefix
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! # The 93-to-94 list threshold on the order-128 subgroup over 257^27 -/

set_option autoImplicit false

namespace ProximityCoding.Capacity.QuarterRateCoset

open BlockCode CapacityList
open scoped Classical

noncomputable section

abbrev BaseField := ZMod 257

instance basePrime : Fact (Nat.Prime 257) := ⟨by norm_num⟩

abbrev RSField := GaloisField 257 27

instance fieldFintype : Fintype RSField := Fintype.ofFinite _

def generator : BaseFieldˣ := Units.mk0 9 (by decide)

theorem generator_order : orderOf generator = 128 := by
  rw [← orderOf_units]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 6)
  · change (9 : BaseField)^64 ≠ 1
    decide
  · change (9 : BaseField)^128 = 1
    decide

abbrev subgroup := Subgroup.zpowers generator

def index : Fin 128 ≃ subgroup :=
  (finCongr generator_order.symm).trans (finEquivZPowers (isOfFinOrder_of_finite generator))

def parameters : ReedSolomon.Parameters RSField (Fin 128) where
  domain := ⟨fun i => algebraMap BaseField RSField ((index i : BaseFieldˣ) : BaseField),
    (algebraMap BaseField RSField).injective.comp
      (Units.val_injective.comp (Subtype.val_injective.comp index.injective))⟩
  degreeBound := 32

theorem card_RSField : Fintype.card RSField = 257^27 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 257 27 (by decide)

private def budget : ℕ := 257^27 / 2^128

/-- The integer 128-bit budget lies between the all-centers bound at 93
errors and a sum-and-product class at 94 errors. -/
theorem list_128_certificate (σ : Type*) [Fintype σ] [Nonempty σ] :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 128))
      (fun r => FractionalListSizeBoundAt (parameters.vectorBlockCode σ)
        (relativeRadius (ι := Fin 128) r) (1/2^128) (Fintype.card RSField)) 93 := by
  classical
  have hk : parameters.degreeBound = 32 := rfl
  have hn : parameters.length = 128 := Fintype.card_fin _
  have positive : 0 < Fintype.card (Fin 128) := by rw [Fintype.card_fin]; decide
  have hb : budget = 343838801976411190589077691 := by decide
  have safe : (Nat.choose 128 32) / (Nat.choose 35 32) ≤ budget := by
    rw [hb]
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have obstruction : 128 * 257 ^ 1 * budget < Nat.choose 128 34 := by
    rw [hb]
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have bounds : (budget : ℝ) ≤ (1/2^128 : ℝ) * Fintype.card RSField ∧
      (1/2^128 : ℝ) * Fintype.card RSField < (budget : ℝ) + 1 := by
    rw [hb, card_RSField]
    norm_num
  refine ⟨by rw [Fintype.card_fin]; decide, fun _ _ hrs =>
    fractionalListSizeBoundAt_antitone _ _ _ (relativeRadius_mono hrs), ?_, ?_⟩
  · intro w
    have packed := parameters.vectorListSizeBound_packing σ 93
      (by rw [hk, Fintype.card_fin]; decide) w
    rw [hk, Fintype.card_fin, show (128 : ℕ) - 93 = 35 by decide] at packed
    have withinBudget := packed.trans safe
    rw [(parameters.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard positive]
    exact (by exact_mod_cast withinBudget :
      ((parameters.vectorBlockCode σ).ballCard 93 w : ℝ) ≤ budget).trans bounds.1
  · intro bounded
    apply parameters.not_vectorListSizeBound_locatorPrefix σ (by rw [hk]; decide)
      (algebraMap BaseField RSField) subgroup 1 index (by intro i; simp [parameters]) 1 budget
      (by simpa only [hn, hk, ZMod.card] using obstruction)
    intro w
    have hw := (bounded w).trans_lt bounds.2
    rw [(parameters.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard positive] at hw
    rw [hn, hk]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hw)

/-- The excluded right endpoint is the normalized first unsafe count. -/
theorem list_128_safeRelativeRadii_eq_Ico (σ : Type*) [Fintype σ] [Nonempty σ] :
    safeRelativeRadii (parameters.vectorBlockCode σ) (1/2^128) (Fintype.card RSField) =
      Set.Ico 0 (94/128 : ℝ) := by
  simpa [relativeRadius] using
    safeRelativeRadii_eq_Ico_of_gridCertificate (parameters.vectorBlockCode σ) (list_128_certificate σ)

end
end ProximityCoding.Capacity.QuarterRateCoset
