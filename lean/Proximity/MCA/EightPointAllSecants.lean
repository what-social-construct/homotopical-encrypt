module

public import Proximity.MCA.RepeatedDirections

@[expose] public section

/-! # All twenty-eight secant directions on eight repetition coordinates -/

set_option autoImplicit false

namespace ProximityCoding.MCA.RepeatedDirections

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Adjoin a label whose new pair sums avoid the earlier ones. With at
most seven labels already present, at most 154 field elements are excluded. -/
private theorem chooseSecantLabels (size : 155 ≤ Fintype.card F) (j : ℕ) (small : j ≤ 8) :
    ∃ S M : Finset F, S.card = j ∧ M.card = j.choose 2 ∧
      ∀ m ∈ M, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ m = x+y := by
  induction j with
  | zero => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨S,M,hS,hM,witness⟩ := ih (by omega)
    let forbidden := S ∪ (M ×ˢ S).image (fun xy : F × F => xy.1-xy.2)
    have room : forbidden.card < (univ : Finset F).card := by
      have prev : j.choose 2 ≤ 21 := Nat.choose_le_choose 2 (show j ≤ 7 by omega)
      have image : ((M ×ˢ S).image (fun xy : F × F => xy.1-xy.2)).card ≤ M.card * S.card :=
        card_image_le.trans_eq (card_product M S)
      have union := card_union_le S ((M ×ˢ S).image (fun xy : F × F => xy.1-xy.2))
      have product : M.card * S.card ≤ 21*7 := Nat.mul_le_mul (hM.le.trans prev) (by omega)
      dsimp only [forbidden]
      rw [card_univ]
      omega
    obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card room
    obtain ⟨new, outside⟩ := not_or.mp (fun h => fresh (mem_union.mpr h))
    let extra := S.image (fun x => z+x)
    have sep : Disjoint M extra := by
      apply disjoint_left.mpr
      intro m hm hm'
      obtain ⟨x,hx,eq⟩ := mem_image.mp hm'
      apply outside
      exact mem_image.mpr ⟨(m,x), mem_product.mpr ⟨hm,hx⟩, by simp [← eq]⟩
    refine ⟨insert z S, M ∪ extra, by rw [card_insert_of_notMem new, hS], ?_, ?_⟩
    · rw [card_union_of_disjoint sep, show extra.card = S.card from
        card_image_of_injective _ (fun _ _ eq => add_left_cancel eq), hS, hM,
        Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    · intro m hm
      rcases mem_union.mp hm with left | right
      · obtain ⟨x,hx,y,hy,ne,eq⟩ := witness m left
        exact ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, ne, eq⟩
      · obtain ⟨x,hx,eq⟩ := mem_image.mp right
        exact ⟨z, mem_insert_self _ _, x, mem_insert_of_mem hx,
          fun equal => new (equal ▸ hx), eq.symm⟩

end ProximityCoding.MCA.RepeatedDirections

namespace ProximityCoding.ReedSolomon.Parameters

open Finset BlockCode MCA.RepeatedDirections

/-- All twenty-eight unordered pairs of eight distinct labels give
different bad challenges against one received line at six errors. -/
theorem twentyEight_le_worstBadCount_six_of_card {F : Type*} [Field F] [Fintype F]
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) (size : 155 ≤ Fintype.card F) :
    28 ≤ P.toBlockCode.worstBadCount 6 := by
  classical
  obtain ⟨S,M,hS,hM,witness⟩ := chooseSecantLabels size 8 le_rfl
  let e : Fin 8 ≃ ↥S := (S.equivFinOfCardEq hS).symm
  let label (i : Fin 8) : F := (e i).val
  let L := parabolaLine (RingHom.id F) label
  have subset : M ⊆ P.toBlockCode.badChallengeSet 6 L := by
    intro m hm
    obtain ⟨x,hx,y,hy,apart,rfl⟩ := witness m hm
    obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨b,hb⟩ := e.surjective ⟨y,hy⟩
    have xeq : label a = x := congrArg Subtype.val ha
    have yeq : label b = y := congrArg Subtype.val hb
    have diff : label a ≠ label b := by rwa [xeq, yeq]
    have pair : ({a,b} : Finset (Fin 8)) ⊆ pairSites label a b := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · simp [pairSites]
      · simp [mem_singleton.mp h, pairSites]
    have ab : a ≠ b := fun h => diff (congrArg label h)
    have count : 2 ≤ (pairSites label a b).card := by
      simpa [ab] using card_le_card pair
    have large : LargeAgreementSet 6 (pairSites label a b) := by
      unfold LargeAgreementSet
      rw [Fintype.card_fin]
      omega
    simpa only [RingHom.id_apply, xeq, yeq] using
      pair_sum_mem_bad P degreeOne (RingHom.id F) label a b diff large
  have count : M.card = 28 := hM
  exact count ▸ (card_le_card subset).trans (P.toBlockCode.badChallengeSet_card_le_worstBadCount _ _)

/-- The universal two-site certificate bound is attained from six
errors onward, for every field satisfying the greedy label bound. -/
theorem worstBadCount_eq_twentyEight_of_six_le {F : Type*} [Field F] [Fintype F]
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1)
    (size : 155 ≤ Fintype.card F) {r : ℕ} (late : 6 ≤ r) :
    P.toBlockCode.worstBadCount r = 28 := by
  classical
  apply le_antisymm _ ((P.twentyEight_le_worstBadCount_six_of_card degreeOne size).trans
    (P.toBlockCode.worstBadCount_mono late))
  apply (P.toBlockCode.worstBadCount_le_iff r _).mpr
  intro L
  simpa only [degreeOne, Fintype.card_fin, show (8 : ℕ).choose (1+1) = 28 by decide] using
    P.badChallengeSet_card_le_choose_succ (by omega) (by rw [degreeOne, Fintype.card_fin]; decide) r L

end ProximityCoding.ReedSolomon.Parameters
