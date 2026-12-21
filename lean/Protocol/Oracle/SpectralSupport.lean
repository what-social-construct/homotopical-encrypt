module

public import Axioms.SpectralV1
public import Mathlib.Topology.Sets.Opens

@[expose] public section

/-!
# Local evidence for the V1 spectral check

There are two questions about one fixed reading. Does it pass the strict
admission test? Can it at least be kept for review? Every admission witness
also supports review, so the possible supports are opens of a two-point
space. This is a site for the two checks only. Neither point represents a
validator, a payload cell, or a claim that the reading was measured correctly.
-/

namespace HomotopicalEncryption.Protocol.Oracle.SpectralSupport

open Axioms TopologicalSpace

inductive Check
  | admit
  | review
  deriving DecidableEq

instance : TopologicalSpace Check where
  IsOpen U := Check.admit ∈ U → Check.review ∈ U
  isOpen_univ := fun _ => trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ h := by
    rintro ⟨U, hU, ha⟩
    exact ⟨U, hU, h U hU ha⟩

/-- Primitive checks on the calibrated integer, before assigning a judgment. -/
def passes (ticks : ℕ) : Check → Prop
  | .admit => 100 ≤ ticks ∧ ticks ≤ 400
  | .review => 99 ≤ ticks ∧ ticks ≤ 401

def support (ticks : ℕ) : Opens Check where
  carrier := { c | passes ticks c }
  is_open' := by
    change (100 ≤ ticks ∧ ticks ≤ 400) → (99 ≤ ticks ∧ ticks ≤ 401)
    omega

/-- Evidence over a region is a proof that the same pinned reading passes
    every test there. Restriction forgets tests. -/
def Evidence (ticks : ℕ) (U : Opens Check) : Prop := U ≤ support ticks

theorem restrict {ticks : ℕ} {U V : Opens Check} (h : V ≤ U)
    (e : Evidence ticks U) : Evidence ticks V :=
  h.trans e

/-- For a fixed reading compatible local proofs glue uniquely by proof irrelevance. -/
theorem glue_iff (ticks : ℕ) (U V : Opens Check) :
    Evidence ticks (U ⊔ V) ↔ Evidence ticks U ∧ Evidence ticks V :=
  sup_le_iff

/-- Implication is the largest open W with U ∩ W contained in V. -/
def openHeyting : AbstractHeyting (Opens Check) where
  le := (· ≤ ·)
  top := ⊤
  bot := ⊥
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  imp := (· ⇨ ·)
  residuation _ _ _ := le_himp_iff'

noncomputable def project (U : Opens Check) : Heyting3 := by
  classical
  exact if .admit ∈ U then .Valid else if .review ∈ U then .Undetermined else .Invalid

private def region : Heyting3 → Opens Check
  | .Valid => ⊤
  | .Undetermined => ⟨{Check.review}, by intro h; cases h⟩
  | .Invalid => ⊥

private theorem admit_mem (j : Heyting3) : Check.admit ∈ region j ↔ j = .Valid := by
  cases j <;> simp [region]
  intro h
  cases h

private theorem review_mem (j : Heyting3) : Check.review ∈ region j ↔ j ≠ .Invalid := by
  cases j <;> simp [region]
  rfl

private theorem check_ext {U V : Opens Check} (ha : Check.admit ∈ U ↔ Check.admit ∈ V)
    (hr : Check.review ∈ U ↔ Check.review ∈ V) : U = V := by
  apply SetLike.ext
  rintro (_ | _)
  · exact ha
  · exact hr

private theorem region_project (U : Opens Check) : region (project U) = U := by
  have h : Check.admit ∈ U → Check.review ∈ U := U.isOpen
  apply check_ext <;> rw [project] <;> simp only [admit_mem, review_mem] <;>
    split_ifs <;> simp_all

private theorem project_region (j : Heyting3) : project (region j) = j := by
  cases j <;> simp [project, admit_mem, review_mem]

private theorem region_le (a b : Heyting3) : region a ≤ region b ↔ a ≤ b := by
  have byCheck (U V : Opens Check) : U ≤ V ↔
      (Check.admit ∈ U → Check.admit ∈ V) ∧ (Check.review ∈ U → Check.review ∈ V) := by
    refine ⟨fun h => ⟨fun ha => h ha, fun hr => h hr⟩, ?_⟩
    rintro ⟨ha, hr⟩ (_ | _)
    · exact ha
    · exact hr
  rw [byCheck]
  simp only [admit_mem, review_mem]
  cases a <;> cases b <;> decide

private theorem region_inf (a b : Heyting3) :
    region (meet a b) = region a ⊓ region b := by
  apply check_ext <;> simp only [Opens.mem_inf, admit_mem, review_mem] <;>
    cases a <;> cases b <;> decide

private theorem region_sup (a b : Heyting3) :
    region (join a b) = region a ⊔ region b := by
  apply check_ext <;> simp only [Opens.mem_sup, admit_mem, review_mem] <;>
    cases a <;> cases b <;> decide

private theorem region_imp (a b : Heyting3) :
    region (himp a b) = region a ⇨ region b := by
  apply eq_of_forall_le_iff
  intro W
  rw [← region_project W, le_himp_iff', ← region_inf, region_le, region_le, himp_residuation]

/-- This particular observation space has exactly three opens. Projection
    preserves all the Heyting operations, including implication. -/
noncomputable def collapse : HeytingCollapse openHeyting where
  π := project
  mapTop := by exact project_region .Valid
  mapBot := by exact project_region .Invalid
  mapInf U V := by
    change project (U ⊓ V) = _
    rw [← region_project U, ← region_project V, ← region_inf, project_region,
      project_region, project_region]
  mapSup U V := by
    change project (U ⊔ V) = _
    rw [← region_project U, ← region_project V, ← region_sup, project_region,
      project_region, project_region]
  mapImp U V := by
    change project (U ⇨ V) = _
    rw [← region_project U, ← region_project V, ← region_imp, project_region,
      project_region, project_region]

/-- Direct integer evaluation computes the collapse of the actual support. -/
theorem collapse_support (ticks : ℕ) :
    collapse.π (support ticks) = SpectralV1.judgment ticks := by
  change project (support ticks) = _
  unfold project SpectralV1.judgment
  have ha : Check.admit ∈ support ticks ↔ 100 ≤ ticks ∧ ticks ≤ 400 := Iff.rfl
  have hr : Check.review ∈ support ticks ↔ 99 ≤ ticks ∧ ticks ≤ 401 := Iff.rfl
  simp only [ha, hr]
  split_ifs <;> first | rfl | omega

end HomotopicalEncryption.Protocol.Oracle.SpectralSupport
