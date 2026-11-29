module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-! # Extension degrees for irreducible chart polynomials -/

set_option autoImplicit false

namespace ProximityCoding.MCA.ResidueDegree

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]

/-- An irreducible chart polynomial has a root in a finite extension exactly
when its residue degree divides the extension degree. -/
theorem exists_aeval_eq_zero_iff_natDegree_dvd (p : K[X]) (hp : Irreducible p) :
    (∃ x : L, aeval x p = 0) ↔ p.natDegree ∣ Module.finrank K L := by
  let _ : Fact (Irreducible p) := ⟨hp⟩
  have degree : Module.finrank K (AdjoinRoot p) = p.natDegree :=
    finrank_quotient_span_eq_natDegree
  have embedding : Nonempty (AdjoinRoot p →ₐ[K] L) ↔ p.natDegree ∣ Module.finrank K L := by
    simpa only [degree] using
      (FiniteField.nonempty_algHom_iff_finrank_dvd (F := K) (K := AdjoinRoot p) (L := L))
  constructor
  · rintro ⟨x, hx⟩
    exact embedding.mp ⟨AdjoinRoot.liftAlgHom p (Algebra.ofId K L) x hx⟩
  · intro divides
    obtain ⟨f⟩ := embedding.mpr divides
    exact ⟨f (AdjoinRoot.root p), AdjoinRoot.aeval_algHom_eq_zero p f⟩

end ProximityCoding.MCA.ResidueDegree
