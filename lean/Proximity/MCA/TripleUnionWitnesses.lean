module

public import Proximity.MCA.SparsePencil

@[expose] public section

/-! # Pair and triple union bounds for exact error witnesses -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- At `k+3r=n+2`, a line with more than `r+1` bad challenges admits exact
error supports whose pair unions have size at least `2r-1` and whose triple
unions have size at least `3r-1`. -/
theorem exists_triple_union_witnesses
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r t : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2)
    (L : AffineLine ι F) (overBudget : r + 1 < (P.toBlockCode.badChallengeSet r L).card)
    (enough : t ≤ (P.toBlockCode.badChallengeSet r L).card) :
    ∃ E : Fin t → Finset ι, (∀ i, (E i).card ≤ r) ∧
      (∀ {i j}, i ≠ j → 2 * r - 1 ≤ (E i ∪ E j).card) ∧
      (∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → 3 * r - 1 ≤ (E i ∪ E j ∪ E l).card) := by
  classical
  let B := P.toBlockCode.badChallengeSet r L
  have enoughLabels : Fintype.card (Fin t) ≤ Fintype.card ↥B := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using enough
  obtain ⟨labels⟩ := Function.Embedding.nonempty_of_card_le enoughLabels
  let γ (i : Fin t) : F := (labels i).val
  have γInjective : Function.Injective γ := Subtype.val_injective.comp labels.injective
  have witnesses (i : Fin t) : ∃ S : Finset ι, ∃ c : Word ι F,
      LargeAgreementSet r S ∧ P.Codeword c ∧ AgreesOn (L.point (γ i)) c S := by
    obtain ⟨S, large, ⟨c, valid, agrees⟩, _⟩ :=
      (P.toBlockCode.mem_badChallengeSet r L (γ i)).mp (labels i).property
    exact ⟨S, c, large, valid, agrees⟩
  choose S c large valid agrees using witnesses
  let E (i : Fin t) := Finset.univ.filter (fun x => (L.point (γ i)) x ≠ c i x)
  have mismatch (i : Fin t) (x : ι) : x ∈ E i ↔ (L.point (γ i)) x ≠ c i x := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  have agreesOutside (i : Fin t) (x : ι) (outside : x ∉ E i) : (L.point (γ i)) x = c i x := by
    by_contra different
    exact outside ((mismatch i x).mpr different)
  have size (i : Fin t) : (E i).card ≤ r := by
    have contained : E i ⊆ Finset.univ \ S i := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hi => (mismatch i x).mp hx (agrees i x hi)⟩
    have partition := (Finset.card_sdiff_add_card_eq_card (S i).subset_univ).trans Finset.card_univ
    have largeSet := large i
    unfold LargeAgreementSet at largeSet
    have upper := Finset.card_le_card contained
    omega
  have close (i : Fin t) : P.toBlockCode.CloseOnSet (L.point (γ i)) (Finset.univ \ E i) :=
    ⟨c i, valid i, fun x hx => agreesOutside i x (Finset.mem_sdiff.mp hx).2⟩
  have pair {i j : Fin t} (different : i ≠ j) : 2 * r - 1 ≤ (E i ∪ E j).card := by
    let T := (Finset.univ \ E i) ∩ (Finset.univ \ E j)
    have smallOverlap : T.card < P.degreeBound + r := by
      by_contra! overlap
      exact (not_le_of_gt overBudget) (P.badChallengeSet_card_le_succ_of_overlap degreePositive
        L (γInjective.ne different) overlap (close i) (close j))
    have clean : Finset.univ \ (E i ∪ E j) = T := by
      ext x
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter]
      tauto
    have partition := (Finset.card_sdiff_add_card_eq_card (E i ∪ E j).subset_univ).trans
      Finset.card_univ
    rw [clean] at partition
    omega
  refine ⟨E, size, @pair, ?_⟩
  intro i j l ij il jl
  by_contra! undersized
  let U := E i ∪ E j ∪ E l
  have enoughClean : P.degreeBound ≤ (Finset.univ \ U).card := by
    have partition := (Finset.card_sdiff_add_card_eq_card U.subset_univ).trans Finset.card_univ
    change U.card < 3 * r - 1 at undersized
    omega
  obtain ⟨clean, contain, cleanSize⟩ := Finset.exists_subset_card_eq enoughClean
  have privateSite : (E i \ (E j ∪ E l)).Nonempty := by
    have split := Finset.card_sdiff_add_card_inter (E i) (E j ∪ E l)
    have intersection : E i ∩ (E j ∪ E l) = (E i ∩ E j) ∪ (E i ∩ E l) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    rw [intersection] at split
    have unionUpper := Finset.card_union_le (E i ∩ E j) (E i ∩ E l)
    have ijCount := Finset.card_union_add_card_inter (E i) (E j)
    have ilCount := Finset.card_union_add_card_inter (E i) (E l)
    have ijBound := pair ij
    have ilBound := pair il
    have isize := size i
    have jsize := size j
    have lsize := size l
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := privateSite
  have owned := (Finset.mem_sdiff.mp hx).1
  have outside := (Finset.mem_sdiff.mp hx).2
  have xNotJ : x ∉ E j := fun hxj => outside (Finset.mem_union_left _ hxj)
  have xNotL : x ∉ E l := fun hxl => outside (Finset.mem_union_right _ hxl)
  let relation (y : ι) : F := (γ j - γ l) * c i y + (γ l - γ i) * c j y + (γ i - γ j) * c l y
  have additive := P.fAdditive_of_degreeBound_pos degreePositive
  have validRelation : P.Codeword relation := by
    simpa only [relation, smul_eq_mul] using additive.add_mem
      (additive.add_mem (additive.smul_mem (γ j - γ l) (valid i))
        (additive.smul_mem (γ l - γ i) (valid j))) (additive.smul_mem (γ i - γ j) (valid l))
  have cancels (y : ι) : (γ j - γ l) * (L.point (γ i)) y + (γ l - γ i) * (L.point (γ j)) y +
      (γ i - γ j) * (L.point (γ l)) y = 0 := by
    simp only [AffineLine.point_apply]
    ring
  have zero : relation = (fun _ => 0) := by
    apply P.determinedBy_degreeBound validRelation additive.zero_mem clean cleanSize
    intro y hy
    have outsideUnion := (Finset.mem_sdiff.mp (contain hy)).2
    simp only [U, Finset.mem_union, not_or] at outsideUnion
    simpa only [relation, (agreesOutside i y outsideUnion.1.1).symm,
      (agreesOutside j y outsideUnion.1.2).symm, (agreesOutside l y outsideUnion.2).symm] using cancels y
  have atPrivate : relation x = 0 := congrFun zero x
  simp only [relation, (agreesOutside j x xNotJ).symm, (agreesOutside l x xNotL).symm] at atPrivate
  have mulZero : (γ j - γ l) * ((L.point (γ i)) x - c i x) = 0 := by
    linear_combination cancels x - atPrivate
  exact (mismatch i x).mp owned (sub_eq_zero.mp ((mul_eq_zero.mp mulZero).resolve_left
    (sub_ne_zero.mpr (γInjective.ne jl))))

end ProximityCoding.ReedSolomon.Parameters
