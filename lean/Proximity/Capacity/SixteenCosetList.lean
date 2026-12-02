module

public import Proximity.Capacity.ErrorSupportPacking
public import Proximity.Capacity.ProductClass
public import Proximity.MCA.LengthSixteenOverlap
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! # The six-to-seven list crossing on half-rate order-sixteen cosets -/

set_option autoImplicit false

namespace ProximityCoding

open BlockCode CapacityList

namespace ReedSolomon.Parameters

/-- Every half-rate length-sixteen multiplicative coset has greatest safe
count six for any fractional target whose integer budget lies in `[112,715)`. -/
theorem vectorFractionalListGridCertificate_sixteen_coset
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (P : Parameters F ι) (σ : Type*) [Fintype σ] [Nonempty σ]
    (hlen : P.length = 16) (hdeg : P.degreeBound = 8)
    (H : Subgroup Fˣ) (a : Fˣ) (index : ι ≃ H)
    (hpoint : ∀ i, P.domain.point i = (a : F) * ((index i : H) : Fˣ))
    (ε : ℝ) (lo : (112 : ℝ) ≤ ε * Fintype.card F)
    (hi : ε * Fintype.card F < 715) :
    FiniteThreshold.ExactGridCertificate P.length
      (fun r => FractionalListSizeBoundAt (P.vectorBlockCode σ)
        (relativeRadius (ι := ι) r) ε (Fintype.card F)) 6 := by
  classical
  have hn : 0 < Fintype.card ι := by change 0 < P.length; omega
  refine ⟨by omega, fun _ _ hrs =>
    fractionalListSizeBoundAt_antitone _ _ _ (relativeRadius_mono hrs), ?_, ?_⟩
  · intro w
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn]
    exact (by exact_mod_cast P.vectorListSizeBound_sixteen_six σ hlen hdeg w :
      ((P.vectorBlockCode σ).ballCard 6 w : ℝ) ≤ 112).trans lo
  · intro bounded
    apply P.not_vectorListSizeBound_productClass σ (by omega) H a index hpoint 714
      (by rw [hlen, hdeg]; decide)
    intro w
    have h := (bounded w).trans_lt hi
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn] at h
    rw [hlen, hdeg]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

end ReedSolomon.Parameters

namespace Capacity.SixteenCosetList

open scoped Classical

noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev RSField := GaloisField 17 33

instance fieldFintype : Fintype RSField := Fintype.ofFinite _

noncomputable abbrev parameters := MCA.LengthSixteenOverlap.parametersOver RSField

theorem card_RSField : Fintype.card RSField = 17 ^ 33 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 17 33 (by decide)

theorem budget_eq_118 : Fintype.card RSField / 2 ^ 128 = 118 := by
  rw [card_RSField]
  decide

/-- The published powers-of-three ordering enumerates all prime-field units. -/
private def siteUnit (i : Fin 16) : (ZMod 17)ˣ :=
  Units.mk0 (MCA.LengthSixteenOverlap.site i)
    (by rw [MCA.LengthSixteenOverlap.site_eq_pow]; exact pow_ne_zero _ (by decide))

private def siteEquiv : Fin 16 ≃ (ZMod 17)ˣ :=
  Equiv.ofBijective siteUnit ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => MCA.LengthSixteenOverlap.site_injective (congrArg Units.val h),
      by rw [Fintype.card_fin, ZMod.card_units]⟩)

/-- Reuse the same sixteen evaluation sites as the half-rate MCA example,
now over the degree-33 extension, with the same ordering. -/
theorem list_128_certificate (σ : Type*) [Fintype σ] [Nonempty σ] :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (fun r => FractionalListSizeBoundAt (parameters.vectorBlockCode σ)
        (relativeRadius (ι := Fin 16) r) (1/2^128) (Fintype.card RSField)) 6 := by
  classical
  let embed : (ZMod 17)ˣ →* RSFieldˣ := Units.map (algebraMap (ZMod 17) RSField).toMonoidHom
  have faithful : Function.Injective embed := by
    intro x y h
    exact Units.ext ((algebraMap (ZMod 17) RSField).injective (congrArg Units.val h))
  let index := siteEquiv.trans (MonoidHom.ofInjective faithful).toEquiv
  apply parameters.vectorFractionalListGridCertificate_sixteen_coset σ rfl rfl embed.range 1 index
  · intro i
    rw [Units.val_one, one_mul]
    rfl
  · rw [card_RSField]
    norm_num
  · rw [card_RSField]
    norm_num

/-- At every positive width the real safe radii at 128 bits form the
half-open interval ending at the first unsafe shell. -/
theorem list_128_safeRelativeRadii_eq_Ico (σ : Type*) [Fintype σ] [Nonempty σ] :
    safeRelativeRadii (parameters.vectorBlockCode σ) (1 / 2^128)
      (Fintype.card RSField) = Set.Ico 0 (7/16 : ℝ) := by
  simpa [relativeRadius] using
    safeRelativeRadii_eq_Ico_of_gridCertificate _ (list_128_certificate σ)

end

end Capacity.SixteenCosetList

end ProximityCoding
