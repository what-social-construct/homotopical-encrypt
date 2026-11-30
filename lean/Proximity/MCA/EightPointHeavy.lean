module

public import Proximity.MCA.LocalObstructions

@[expose] public section

/-! # Rich secants through a repeated coordinate pair at length eight -/

set_option autoImplicit false

namespace ProximityCoding.MCA

open Finset

variable {α : Type*} [DecidableEq α]

/-- Seven secants cannot be determined by four types: two different types
on a secant determine it uniquely. -/
private theorem impossible_of_four_types (color : Fin 8 → α) (E : Fin 7 → Finset (Fin 8))
    (multiple : ∀ i, ∃ x ∈ E i, ∃ y ∈ E i, color x ≠ color y)
    (saturated : ∀ i x y, x ∈ E i → color x = color y → y ∈ E i)
    (unique : ∀ {i j}, i ≠ j → ∀ {x y}, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j →
      color x = color y)
    (few : (univ.image color).card ≤ 4) : False := by
  classical
  choose x hx y hy distinct using multiple
  let pair (i : Fin 7) : Finset α := {color (x i), color (y i)}
  have legal (i) : pair i ∈ (univ.image color).powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_image_of_mem _ (mem_univ _)
      · rw [mem_singleton.mp ha]
        exact mem_image_of_mem _ (mem_univ _)
    · simp [pair, distinct i]
  have hits (i : Fin 7) (a : Fin 8) (ha : color a ∈ pair i) : a ∈ E i := by
    rcases mem_insert.mp ha with h | h
    · exact saturated i _ _ (hx i) h.symm
    · exact saturated i _ _ (hy i) (mem_singleton.mp h).symm
  have inj : Function.Injective pair := by
    intro i j h
    by_contra ne
    apply distinct i
    apply unique ne (hx i) (hy i)
    · apply hits j
      rw [← h]
      exact mem_insert_self _ _
    · apply hits j
      rw [← h]
      exact mem_insert_of_mem (mem_singleton_self _)
  have upper := card_le_card (show univ.image pair ⊆ (univ.image color).powersetCard 2 by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact legal i)
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, card_powersetCard] at upper
  have bound := Nat.choose_le_choose 2 few
  exact (by decide : ¬ 7 ≤ Nat.choose 4 2) (upper.trans bound)

/-- A coordinate pair occurring at least three times prevents seven distinct
bad challenges at radius four. A rich secant through the heavy type uses an
outside site. Two rich secants avoiding it force a second heavy type. -/
theorem eightPoint_heavy_impossible (color : Fin 8 → α) (E : Fin 7 → Finset (Fin 8))
    (large : ∀ i, 4 ≤ (E i).card)
    (multiple : ∀ i, ∃ x ∈ E i, ∃ y ∈ E i, color x ≠ color y)
    (saturated : ∀ i x y, x ∈ E i → color x = color y → y ∈ E i)
    (unique : ∀ {i j}, i ≠ j → ∀ {x y}, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j →
      color x = color y)
    (a : α) (heavy : 3 ≤ (univ.filter fun x => color x = a).card) : False := by
  classical
  let H := univ.filter fun x => color x = a
  let O := univ \ H
  have isHeavy (x : Fin 8) : x ∈ H ↔ color x = a := by simp [H]
  have outside (x : Fin 8) : x ∈ O ↔ color x ≠ a := by simp [O, H]
  have sizeO : O.card ≤ 5 := by
    have partition := card_sdiff_add_card_eq_card H.subset_univ
    change O.card + H.card = (univ : Finset (Fin 8)).card at partition
    simp only [card_univ, Fintype.card_fin] at partition
    change 3 ≤ H.card at heavy
    omega
  obtain ⟨anchor, ha⟩ : H.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) heavy)
  let through := univ.filter fun i => anchor ∈ E i
  let away := univ \ through
  have missing (i) (hi : i ∈ away) : E i ⊆ O := by
    intro x hx
    apply (outside x).mpr
    intro eq
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,
      saturated i x anchor hx (eq.trans ((isHeavy anchor).mp ha).symm)⟩)
  have numThrough : through.card ≤ O.card := by
    have other (i : ↥through) : ∃ x ∈ E i.val, x ∈ O := by
      obtain ⟨u, hu, v, hv, different⟩ := multiple i.val
      by_cases h : color u = a
      · exact ⟨v, hv, (outside _).mpr (fun e => different (h.trans e.symm))⟩
      · exact ⟨u, hu, (outside _).mpr h⟩
    choose other memE memO using other
    let mark (i : ↥through) : ↥O := ⟨other i, memO i⟩
    have inj : Function.Injective mark := by
      intro i j same
      apply Subtype.ext
      by_contra ne
      have eq : other i = other j := congrArg Subtype.val same
      have equalColor := unique ne (mem_filter.mp i.property).2 (memE i)
        (mem_filter.mp j.property).2 (eq ▸ memE j)
      exact (outside _).mp (memO i) (equalColor.symm.trans ((isHeavy _).mp ha))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mark inj
  have hasTwo : 1 < away.card := by
    have partition := card_sdiff_add_card_eq_card through.subset_univ
    change away.card + through.card = (univ : Finset (Fin 7)).card at partition
    simp only [card_univ, Fintype.card_fin] at partition
    omega
  obtain ⟨i, hi, j, hj, different⟩ := one_lt_card.mp hasTwo
  let shared := E i ∩ E j
  have smallUnion := (card_le_card (union_subset (missing i hi) (missing j hj))).trans sizeO
  have sharedSize : 3 ≤ shared.card := by
    have sum := card_union_add_card_inter (E i) (E j)
    have li := large i
    have lj := large j
    change 3 ≤ (E i ∩ E j).card
    omega
  obtain ⟨b, hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) sharedSize)
  have same (x : Fin 8) (hx : x ∈ shared) : color x = color b :=
    unique different (mem_inter.mp hx).1 (mem_inter.mp hb).1
      (mem_inter.mp hx).2 (mem_inter.mp hb).2
  let rest := O \ shared
  have restSize : rest.card ≤ 2 := by
    have sub : shared ⊆ O := fun x hx => missing i hi (mem_inter.mp hx).1
    have count := card_sdiff_add_card_eq_card sub
    change rest.card + shared.card = O.card at count
    omega
  apply impossible_of_four_types color E multiple saturated unique
  have subset : univ.image color ⊆ insert a (insert (color b) (rest.image color)) := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := mem_image.mp hc
    by_cases ha : color x = a
    · exact mem_insert.mpr (Or.inl ha)
    by_cases hs : x ∈ shared
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (same x hs)))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem color
      (mem_sdiff.mpr ⟨(outside x).mpr ha, hs⟩)))
  have first := card_le_card subset
  have second := card_insert_le a (insert (color b) (rest.image color))
  have third := card_insert_le (color b) (rest.image color)
  have fourth : (rest.image color).card ≤ rest.card := card_image_le
  omega

end ProximityCoding.MCA
