module

public import Proximity.MCA.RepeatedDirections

@[expose] public section

/-! # Nine bad challenges at radius five on eight repetition coordinates -/

set_option autoImplicit false

namespace ProximityCoding.MCA.RepeatedDirections

open BlockCode Finset

variable {F : Type*} [Field F] [Fintype F]

private def secants [DecidableEq F] (s : Finset F) : Finset F :=
  insert 1 (s ∪ s.image (· + 1))

/-- Greedily add pairs of challenges z, z+1 disjoint from all previous
marks, starting with the mark 1. At the last step at most fourteen
choices of z are forbidden. -/
private theorem choose_singles [DecidableEq F] (size : 15 ≤ Fintype.card F)
    (t : ℕ) (small : t ≤ 4) : ∃ s : Finset F, s.card = t ∧
      (∀ z ∈ s, z ≠ 0 ∧ z ≠ 1) ∧ (secants s).card = 2 * t + 1 := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp, by simp [secants]⟩
  | succ t ih =>
    obtain ⟨s, card, labels, marks⟩ := ih (by omega)
    let M := secants s
    let forbidden := M ∪ M.image (· - 1)
    have few : forbidden.card < (univ : Finset F).card := by
      have image : (M.image (· - 1)).card ≤ M.card := card_image_le
      have union := card_union_le M (M.image (· - 1))
      change M.card = 2 * t + 1 at marks
      simp only [card_univ]
      dsimp only [forbidden]
      omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card few
    obtain ⟨fresh, shifted⟩ := (not_or.mp (fun h => hz (mem_union.mpr h)))
    have freshPlus : z + 1 ∉ M := by
      intro h
      exact shifted (mem_image.mpr ⟨z + 1, h, add_sub_cancel_right _ _⟩)
    have oneMark : (1 : F) ∈ M := mem_insert_self _ _
    have nz : z ≠ 0 := fun h => freshPlus (by simpa [h] using oneMark)
    have n1 : z ≠ 1 := fun h => fresh (h ▸ oneMark)
    have apart : z ≠ z + 1 := by simp
    have znew : z ∉ s := fun h => fresh (mem_insert_of_mem (mem_union_left _ h))
    have more : secants (insert z s) = insert z (insert (z + 1) M) := by
      ext x
      simp only [secants, M, mem_insert, mem_union, image_insert]
      tauto
    refine ⟨insert z s, by rw [card_insert_of_notMem znew, card], ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | old
      · exact ⟨nz, n1⟩
      · exact labels x old
    · rw [more, card_insert_of_notMem (by simpa using And.intro apart fresh),
        card_insert_of_notMem freshPlus]
      change M.card = 2 * t + 1 at marks
      omega

private def classes : Fin 8 → Fin 6 := ![0, 0, 1, 1, 2, 3, 4, 5]

private def singleSite (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

/-- A two-fold coordinate type and any other type have a three-site witness. -/
private theorem enough_class_sites (a b : Fin 8) (ha : a = 0 ∨ a = 2)
    (hb : classes a ≠ classes b) : 3 ≤ (pairSites classes a b).card := by
  have checked : ∀ a b : Fin 8, a = 0 ∨ a = 2 → classes a ≠ classes b →
      3 ≤ (pairSites classes a b).card := by decide
  exact checked a b ha hb

end ProximityCoding.MCA.RepeatedDirections

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Finset MCA.RepeatedDirections

/-- Four singleton labels and two doubled labels on the parabola give nine
distinct bad challenges at radius five on one line, on any prescribed
length-eight degree-one RS domain over a field of order at least fifteen. -/
theorem nine_le_worstBadCount_five_of_card {F : Type*} [Field F] [Fintype F]
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1)
    (size : 15 ≤ Fintype.card F) : 9 ≤ P.toBlockCode.worstBadCount 5 := by
  classical
  obtain ⟨s, card, conditions, count⟩ := choose_singles size 4 le_rfl
  let enumerate : Fin 4 ≃ ↥s := (Finset.equivFinOfCardEq card).symm
  let typeValue := Fin.append (![0, 1] : Fin 2 → F) (fun i => (enumerate i : F))
  let label := typeValue ∘ classes
  let line := parabolaLine (RingHom.id F) label
  have zero : label 0 = 0 := rfl
  have one : label 2 = 1 := rfl
  have singled (i : Fin 4) : label (singleSite i) = (enumerate i : F) := by
    have e : ∀ j : Fin 4, classes (singleSite j) = Fin.natAdd 2 j := by decide
    exact congrArg typeValue (e i) |>.trans (Fin.append_right _ _ _)
  have mark (a b : Fin 8) (ha : a = 0 ∨ a = 2) (ne : label a ≠ label b) :
      label a + label b ∈ P.toBlockCode.badChallengeSet 5 line := by
    apply pair_sum_mem_bad P degreeOne (RingHom.id F) label a b ne
    have contained : pairSites classes a b ⊆ pairSites label a b := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      exact ((mem_filter.mp hx).2).imp (congrArg typeValue) (congrArg typeValue)
    have lower := (enough_class_sites a b ha (fun eq => ne (congrArg typeValue eq))).trans
      (card_le_card contained)
    unfold LargeAgreementSet
    simpa only [Fintype.card_fin] using (show 8 ≤ (pairSites label a b).card + 5 by omega)
  have witness (z : F) (hz : z ∈ s) :
      z ∈ P.toBlockCode.badChallengeSet 5 line ∧ z + 1 ∈ P.toBlockCode.badChallengeSet 5 line := by
    obtain ⟨i, hi⟩ := enumerate.surjective ⟨z, hz⟩
    have value := (singled i).trans (congrArg Subtype.val hi)
    have neq := conditions z hz
    have zeroHit := mark 0 (singleSite i) (Or.inl rfl) (by rw [zero, value]; exact neq.1.symm)
    have oneHit := mark 2 (singleSite i) (Or.inr rfl) (by rw [one, value]; exact neq.2.symm)
    simpa only [zero, one, value, zero_add, add_comm 1 z] using And.intro zeroHit oneHit
  have allMarks : secants s ⊆ P.toBlockCode.badChallengeSet 5 line := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · simpa only [zero, one, zero_add] using mark 0 2 (Or.inl rfl) (by rw [zero, one]; exact zero_ne_one)
    rcases mem_union.mp ht with h | h
    · exact (witness t h).1
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact (witness z hz).2
  exact (show (9 : ℕ) = (secants s).card from count.symm).trans_le
    ((card_le_card allMarks).trans (P.toBlockCode.badChallengeSet_card_le_worstBadCount _ _))

end ProximityCoding.ReedSolomon.Parameters
