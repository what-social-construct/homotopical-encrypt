module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

@[expose] public section

/-! # Counting agreement sets through a site of small multiplicity -/

set_option autoImplicit false

namespace ProximityCoding.MCA

/-- Agreement sets through one site have disjoint parts outside its color class.
Here the color records the received base and direction at a site. -/
theorem agreementSetsThroughSite_bound {ι κ α : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq α]
    (color : ι → α) (E : κ → Finset ι) (x : ι) (h : ℕ)
    (large : ∀ i, h ≤ (E i).card)
    (pairUnique : ∀ {i j : κ}, i ≠ j → ∀ {u v : ι},
      u ∈ E i → v ∈ E i → u ∈ E j → v ∈ E j → color u = color v) :
    let fiber := Finset.univ.filter (fun y => color y = color x)
    let owners := Finset.univ.filter (fun i => x ∈ E i)
    owners.card * (h - fiber.card) ≤ Fintype.card ι - fiber.card := by
  classical
  dsimp only
  let fiber := Finset.univ.filter (fun y => color y = color x)
  let owners := Finset.univ.filter (fun i => x ∈ E i)
  let outside := fun i => E i \ fiber
  have separate : (owners : Set κ).PairwiseDisjoint outside := by
    intro i hi j hj different
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    have equal := pairUnique different (Finset.mem_filter.mp hi).2
      (Finset.mem_sdiff.mp hyi).1 (Finset.mem_filter.mp hj).2 (Finset.mem_sdiff.mp hyj).1
    exact (Finset.mem_sdiff.mp hyi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, equal.symm⟩)
  have fits : owners.biUnion outside ⊆ Finset.univ \ fiber := by
    intro y hy
    obtain ⟨i, _, member⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp member).2⟩
  calc
    owners.card * (h - fiber.card) = ∑ _ ∈ owners, (h - fiber.card) := by simp
    _ ≤ ∑ i ∈ owners, (outside i).card := Finset.sum_le_sum fun i _ =>
      (Nat.sub_le_sub_right (large i) _).trans (Finset.le_card_sdiff _ _)
    _ = (owners.biUnion outside).card := (Finset.card_biUnion separate).symm
    _ ≤ (Finset.univ \ fiber).card := Finset.card_le_card fits
    _ = Fintype.card ι - fiber.card := by rw [Finset.card_sdiff_of_subset fiber.subset_univ, Finset.card_univ]

/-- Seven four-site agreements are impossible when every received pair occurs
at most twice and two distinct agreements share sites of at most one color. -/
theorem eightPoint_light_impossible {α : Type*} [DecidableEq α]
    (color : Fin 8 → α) (E : Fin 7 → Finset (Fin 8))
    (large : ∀ i, 4 ≤ (E i).card)
    (pairUnique : ∀ {i j : Fin 7}, i ≠ j → ∀ {x y : Fin 8},
      x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → color x = color y)
    (light : ∀ a, (Finset.univ.filter (fun x => color x = a)).card ≤ 2) : False := by
  classical
  have column (x : Fin 8) : (Finset.univ.filter (fun i => x ∈ E i)).card ≤ 3 := by
    have through := agreementSetsThroughSite_bound color E x 4 large pairUnique
    dsimp only at through
    rw [Fintype.card_fin] at through
    have limit := light (color x)
    interval_cases m : (Finset.univ.filter (fun y => color y = color x)).card <;>
      simp_all <;> omega
  have lower : 28 ≤ ∑ i, (E i).card := by
    calc
      28 = ∑ _ : Fin 7, 4 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => large i
  have upper : (∑ i, (E i).card) ≤ 24 := by
    calc
      (∑ i, (E i).card) = ∑ i, ∑ x : Fin 8, if x ∈ E i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.card_filter]
        simp
      _ = ∑ x : Fin 8, ∑ i, if x ∈ E i then 1 else 0 := Finset.sum_comm
      _ = ∑ x : Fin 8, (Finset.univ.filter (fun i => x ∈ E i)).card := by
        simp only [Finset.card_filter]
      _ ≤ ∑ _ : Fin 8, 3 := Finset.sum_le_sum fun x _ => column x
      _ = 24 := by simp
  omega

end ProximityCoding.MCA
