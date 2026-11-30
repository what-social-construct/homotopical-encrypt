module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! # Residue degrees of finite witness charts -/

set_option autoImplicit false

namespace ProximityCoding.MCA.FiniteChartResidues

open MvPolynomial

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def solutionEquiv (system : Set (MvPolynomial σ K)) :
    {x : σ → L // ∀ p ∈ system, aeval x p = 0} ≃
      ((MvPolynomial σ K ⧸ (Ideal.span system).radical) →ₐ[K] L) := by
  let I := (Ideal.span system).radical
  let mk := Ideal.Quotient.mkₐ K I
  let point (f : (MvPolynomial σ K ⧸ I) →ₐ[K] L) : σ → L := fun i => f (mk (X i))
  have evaluate (f : (MvPolynomial σ K ⧸ I) →ₐ[K] L) :
      aeval (point f) = f.comp mk := (aeval_unique (f.comp mk)).symm
  let lift (x : {x : σ → L // ∀ p ∈ system, aeval x p = 0}) :
      (MvPolynomial σ K ⧸ I) →ₐ[K] L :=
    Ideal.Quotient.liftₐ I (aeval x.val)
      ((RingHom.ker_isPrime (aeval x.val).toRingHom).radical_le_iff.mpr
        (Ideal.span_le.mpr x.property))
  refine ⟨lift, fun f => ⟨point f, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [evaluate, AlgHom.comp_apply]
    have zero : mk p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.subset_span hp))
    rw [zero, map_zero]
  · intro x
    apply Subtype.ext
    funext i
    change lift x (mk (X i)) = x.val i
    have identity : (lift x).comp mk = aeval x.val := Ideal.Quotient.liftₐ_comp I _ _
    exact (congrFun (congrArg DFunLike.coe identity) (X i)).trans (aeval_X _ _)
  · intro f
    apply Ideal.Quotient.algHom_ext K
    exact (Ideal.Quotient.liftₐ_comp I _ _).trans (evaluate f)

variable [Fintype ι] {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra K (E i)]

private noncomputable def factorEquiv :
    (Σ i, E i →ₐ[K] L) ≃ ((∀ i, E i) →ₐ[K] L) := by
  classical
  let project (f : Σ i, E i →ₐ[K] L) : (∀ i, E i) →ₐ[K] L :=
    f.2.comp (Pi.evalAlgHom K E f.1)
  apply Equiv.ofBijective project
  constructor
  · rintro ⟨i, f⟩ ⟨j, g⟩ equal
    have same : i = j := by
      by_contra different
      have atIdempotent := congrArg (fun h : (∀ i, E i) →ₐ[K] L => h (Pi.single i 1)) equal
      change f (Pi.single i 1 i) = g (Pi.single i 1 j) at atIdempotent
      simp [Ne.symm different] at atIdempotent
    subst j
    apply congrArg (Sigma.mk i)
    ext x
    have atSingle := congrArg (fun h : (∀ i, E i) →ₐ[K] L => h (Pi.single i x)) equal
    change f (Pi.single i x i) = g (Pi.single i x i) at atSingle
    simpa only [Pi.single_eq_same] using atSingle
  · intro f
    obtain ⟨i, hi⟩ : ∃ i, f (Pi.single i 1) = 1 := by
      by_contra! absent
      have zero (i : ι) : f (Pi.single i 1) = 0 := by
        apply eq_zero_of_mul_eq_self_right (absent i)
        rw [← map_mul, ← Pi.single_mul, mul_one]
      have sum := congrArg f (LinearMap.sum_single_apply E (fun _ => 1 : ∀ i, E i))
      simp only [map_sum, zero, Finset.sum_const_zero] at sum
      change 0 = f 1 at sum
      simp at sum
    have factor (x : ∀ j, E j) : x * Pi.single i 1 = Pi.single i (x i) := by
      ext j
      by_cases equal : j = i
      · subst j
        simp
      · simp [equal]
    let fᵢ : E i →ₐ[K] L :=
      { toFun := fun x => f (Pi.single i x)
        map_one' := hi
        map_zero' := by simp
        map_add' := fun x y => by rw [Pi.single_add, map_add]
        map_mul' := fun x y => by rw [Pi.single_mul, map_mul]
        commutes' := fun c => by
          rw [← show _ = Pi.single i (algebraMap K (E i) c) from
            factor (algebraMap K (∀ j, E j) c), map_mul, hi, mul_one, AlgHom.commutes] }
    use ⟨i, fᵢ⟩
    ext x
    change f (Pi.single i (x i)) = f x
    rw [← factor x, map_mul, hi, mul_one]

/-- A supplied residue-field decomposition determines the exact number of
solutions over a finite extension. Each factor contributes its residue degree
when that degree divides the extension degree. -/
theorem natCard_solutions_eq_sum_of_residue_fields [Finite L] [∀ i, Finite (E i)]
    (system : Set (MvPolynomial σ K))
    (decomposition : (MvPolynomial σ K ⧸ (Ideal.span system).radical) ≃ₐ[K] (∀ i, E i)) :
    Nat.card {x : σ → L // ∀ p ∈ system, aeval x p = 0} =
      ∑ i, if Module.finrank K (E i) ∣ Module.finrank K L then Module.finrank K (E i) else 0 := by
  classical
  let transport : ((MvPolynomial σ K ⧸ (Ideal.span system).radical) →ₐ[K] L) ≃
      ((∀ i, E i) →ₐ[K] L) :=
    ⟨fun f => f.comp decomposition.symm.toAlgHom,
      fun f => f.comp decomposition.toAlgHom, by intro f; ext x; simp,
      by intro f; ext x; simp⟩
  let _ (i : ι) : Finite (E i →ₐ[K] L) :=
    Finite.of_injective (fun f : E i →ₐ[K] L => (f : E i → L)) DFunLike.coe_injective
  rw [Nat.card_congr ((solutionEquiv system).trans (transport.trans factorEquiv.symm)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with divides
  · exact FiniteField.natCard_algHom_of_finrank_dvd divides
  · let _ : IsEmpty (E i →ₐ[K] L) :=
      ⟨fun f => divides (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

section Anchor

variable {A : Type*} [Field A] [Algebra K A] [Algebra A L] [IsScalarTower K A L]

/-- Convert the degree over the chosen anchor to absolute residue degrees.
Both absolute tower degrees contain the same positive factor `[A:K]`. -/
private theorem relative_residue_contribution {D : Type*} [Field D]
    [Algebra K D] [Algebra A D] [IsScalarTower K A D] [Finite L] :
    (if Module.finrank A D ∣ Module.finrank A L then Module.finrank A D else 0) =
      if Module.finrank K D ∣ Module.finrank K L
      then Module.finrank K D / Module.finrank K A else 0 := by
  let _ : Finite A := Finite.of_injective _ (algebraMap A L).injective
  have degreePositive : 0 < Module.finrank K A := Module.finrank_pos
  simp only [← Module.finrank_mul_finrank K A D, ← Module.finrank_mul_finrank K A L,
    Nat.mul_dvd_mul_iff_left degreePositive, Nat.mul_div_cancel_left _ degreePositive]

/-- An anchor with residue field `A` is fixed by its embedding into `L`.
An absolute residue degree `e` over an anchor of degree `d` contributes
`e/d` extensions of that embedding when `e` divides the target degree. -/
theorem natCard_residueEmbeddings_over_anchor {D : Type*} [Field D]
    [Algebra K D] [Algebra A D] [IsScalarTower K A D] [Finite L] [Finite D] :
    Nat.card (D →ₐ[A] L) =
      if Module.finrank K D ∣ Module.finrank K L
      then Module.finrank K D / Module.finrank K A else 0 := by
  rw [← relative_residue_contribution (A := A)]
  split_ifs with divides
  · exact FiniteField.natCard_algHom_of_finrank_dvd divides
  · let _ : IsEmpty (D →ₐ[A] L) :=
      ⟨fun f => divides (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

/-- Rational points of a finite reduced chart over a fixed anchor embedding,
counted using the absolute residue degrees of the factors above that anchor. -/
theorem natCard_solutions_over_anchor_eq_sum [Finite L] [∀ i, Finite (E i)]
    [∀ i, Algebra A (E i)] [∀ i, IsScalarTower K A (E i)]
    (system : Set (MvPolynomial σ A))
    (decomposition : (MvPolynomial σ A ⧸ (Ideal.span system).radical) ≃ₐ[A] (∀ i, E i)) :
    Nat.card {x : σ → L // ∀ p ∈ system, aeval x p = 0} =
      ∑ i, if Module.finrank K (E i) ∣ Module.finrank K L
        then Module.finrank K (E i) / Module.finrank K A else 0 := by
  rw [natCard_solutions_eq_sum_of_residue_fields system decomposition]
  exact Finset.sum_congr rfl fun _ _ => relative_residue_contribution

end Anchor

end ProximityCoding.MCA.FiniteChartResidues
