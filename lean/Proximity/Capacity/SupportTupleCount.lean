module

public import Proximity.Capacity.ListSyndrome
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-! # Exact support counts at arbitrary field size and interleaving width -/

set_option autoImplicit false

namespace ProximityCoding.BlockCode.Syndrome

open scoped BigOperators

variable {F V δ : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Count width-`m` tuples which escape each forbidden subspace in at least one
component. The empty intersection in the sum is the ambient space. -/
noncomputable def tupleAvoidanceCount [Fintype δ] (m : ℕ) (U : δ → Submodule F V) : ℤ := by
  classical
  exact ∑ J ∈ (Finset.univ : Finset δ).powerset, (-1 : ℤ) ^ J.card *
    (Fintype.card F : ℤ) ^ (m * Module.finrank F ↥(J.inf U))

theorem tupleAvoidanceCount_pos_iff [Fintype δ] [Finite V] (σ : Type*) [Fintype σ]
    (U : δ → Submodule F V) :
    0 < tupleAvoidanceCount (Fintype.card σ) U ↔
      ∃ s : σ → V, ∀ d, ∃ j, s j ∉ U d := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let bad (d : δ) := Finset.univ.filter fun s : σ → V => ∀ j, s j ∈ U d
  have member (J : Finset δ) (s : σ → V) :
      s ∈ J.inf bad ↔ ∀ j, s j ∈ J.inf U := by
    simp only [Finset.mem_inf, bad, Finset.mem_filter, Finset.mem_univ, true_and,
      Submodule.mem_finsetInf]
    exact ⟨fun h j d hd => h d hd j, fun h d hd j => h j d hd⟩
  have count (J : Finset δ) :
      (J.inf bad).card = Fintype.card F ^ (Fintype.card σ * Module.finrank F ↥(J.inf U)) := by
    let e : ↥(J.inf bad) ≃ (σ → ↥(J.inf U)) :=
      { toFun := fun s j => ⟨s.val j, (member J s.val).mp s.property j⟩
        invFun := fun s => ⟨fun j => (s j).val, (member J _).mpr fun j => (s j).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun,
      Module.card_eq_pow_finrank (K := F), ← pow_mul, Nat.mul_comm]
  let good := (Finset.univ : Finset δ).inf fun d => (bad d)ᶜ
  have card : (good.card : ℤ) = tupleAvoidanceCount (Fintype.card σ) U := by
    dsimp only [good]
    rw [tupleAvoidanceCount, Finset.inclusion_exclusion_card_inf_compl]
    exact Finset.sum_congr rfl fun J _ => by simp only [count, Nat.cast_pow]
  rw [← card, Int.natCast_pos, Finset.card_pos]
  simp [good, Finset.Nonempty, Finset.mem_inf, bad]

variable {ι : Type*} [DecidableEq ι]

/-- Count all syndrome tuples simultaneously realizing the indexed exact supports. -/
noncomputable def exactSupportTupleCount {α : Type*} [Fintype α]
    (H : (ι → F) →ₗ[F] V) (E : α → Finset ι) (m : ℕ) : ℤ := by
  classical
  let X := ⨅ a, errorSyndromes H (E a)
  exact tupleAvoidanceCount m fun d : Σ a, ↥(E a) =>
    (errorSyndromes H ((E d.1).erase d.2.val)).comap X.subtype

theorem exactSupportTupleCount_pos_iff {α : Type*} [Fintype α] [Finite V]
    (σ : Type*) [Fintype σ] (H : (ι → F) →ₗ[F] V) (E : α → Finset ι) :
    0 < exactSupportTupleCount H E (Fintype.card σ) ↔
      ∃ s : σ → V, ∀ a, exactErrorSupport H (E a) s := by
  classical
  let X := ⨅ a, errorSyndromes H (E a)
  let D (d : Σ a, ↥(E a)) := (errorSyndromes H ((E d.1).erase d.2.val)).comap X.subtype
  change 0 < tupleAvoidanceCount (Fintype.card σ) D ↔ _
  rw [tupleAvoidanceCount_pos_iff]
  constructor
  · rintro ⟨s, avoid⟩
    exact ⟨fun j => (s j).val, fun a =>
      ⟨fun j => (Submodule.mem_iInf _).mp (s j).property a,
        fun i hi => avoid ⟨a, ⟨i, hi⟩⟩⟩⟩
  · rintro ⟨s, hits⟩
    exact ⟨fun j => ⟨s j, (Submodule.mem_iInf _).mpr fun a => (hits a).1 j⟩,
      fun d => (hits d.1).2 d.2.val d.2.property⟩

end ProximityCoding.BlockCode.Syndrome
