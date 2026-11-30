module

public import ProximityCoding

@[expose] public section
set_option autoImplicit false

/-!
# Canonical proofs for the Paper 3 coding statements

The imported development supplies the actual fields, domains, codes and
proofs. The entry gives two equivalence-law wrappers and identifies the
sixteen powers of three with the sites used in the half-rate threshold proof.
Challenge is not imported by this module.
-/

namespace HomotopicalEncryption.Palomar.PaperThree
open ProximityCoding
theorem planePairEquiv_inverse_laws {ι F : Type*} :
    (∀ p : PlaneWord ι F, (planePairEquiv ι F).symm (planePairEquiv ι F p) = p) ∧
    (∀ w : PairWord ι F, planePairEquiv ι F ((planePairEquiv ι F).symm w) = w) := by
  exact ⟨(planePairEquiv ι F).left_inv, (planePairEquiv ι F).right_inv⟩
theorem planeLineEquiv_inverse_laws {ι F : Type*} :
    (∀ p : PlaneWord ι F, (planeLineEquiv ι F).symm (planeLineEquiv ι F p) = p) ∧
    (∀ L : AffineLine ι F, planeLineEquiv ι F ((planeLineEquiv ι F).symm L) = L) := by
  exact ⟨(planeLineEquiv ι F).left_inv, (planeLineEquiv ι F).right_inv⟩
end HomotopicalEncryption.Palomar.PaperThree

namespace HomotopicalEncryption.Palomar.PaperThree.SixteenSite

open ProximityCoding

attribute [local instance] MCA.LengthSixteenOverlap.instFactPrimeOfNatNat_proximity

abbrev F := MCA.LengthSixteenQuarter.RSField

/-- Take the first sixteen powers of three and reduce them modulo seventeen. -/
def site (i : Fin 16) : ZMod 17 := ((3 ^ i.val : ℕ) : ZMod 17)

private theorem site_eq (i : Fin 16) : site i = MCA.LengthSixteenOverlap.site i := by
  simp [site, MCA.LengthSixteenOverlap.site_eq_pow]

/-- The powers give distinct evaluation sites. -/
theorem site_injective : Function.Injective site := by
  intro i j hij
  apply MCA.LengthSixteenOverlap.site_injective
  simpa only [← site_eq] using hij

/-- The degree-below-eight code on these sites over an extension of the base field. -/
noncomputable def parametersOver (L : Type*) [Field L] [Algebra (ZMod 17) L] :
    ReedSolomon.Parameters L (Fin 16) where
  domain := ⟨fun i => algebraMap (ZMod 17) L (site i), (algebraMap (ZMod 17) L).injective.comp site_injective⟩
  degreeBound := 8

noncomputable abbrev parameters := parametersOver F

private theorem parameters_eq (L : Type*) [Field L] [Algebra (ZMod 17) L] :
    parametersOver L = MCA.LengthSixteenOverlap.parametersOver L := by
  simp only [parametersOver, MCA.LengthSixteenOverlap.parametersOver,
    ReedSolomon.Parameters.mk.injEq, ReedSolomon.EvaluationDomain.mk.injEq, and_true]
  funext i
  exact congrArg (algebraMap (ZMod 17) L) (site_eq i)

/-- The 128-bit target allows six bad challenges per received line. -/
theorem budget_eq_six : Fintype.card F / 2 ^ 128 = 6 := by
  exact MCA.LengthSixteenQuarter.budget_eq_six

/-- Three is the last safe count and four the first unsafe count. -/
theorem pairMCA_exact_128_bit_threshold :
    parameters.toBlockCode.pairMCAGreatestSafe 128 = (3 : WithBot ℕ) ∧
      parameters.toBlockCode.pairMCAFirstUnsafe 128 = (4 : WithTop ℕ) := by
  rw [parameters, parameters_eq F]
  exact MCA.SixteenHalfBoundary.pairMCA_exact_128_bit_threshold

/-- The real safe radii form the half-open interval from zero to one quarter. -/
theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((1 : ℝ) / 4) := by
  rw [parameters, parameters_eq F]
  exact MCA.SixteenHalfBoundary.pairMCA_safeRelativeRadii_128_eq_Ico

end HomotopicalEncryption.Palomar.PaperThree.SixteenSite
