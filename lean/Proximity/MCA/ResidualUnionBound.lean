module

public import Proximity.MCA.SparsePencil
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! # A residual-shell MCA bound from triple unions -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

private theorem exists_residual_triple_union_witnesses
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r d t : ℕ}
    (radius : 2 * d + 1 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + d + 1)
    (L : AffineLine ι F) (overBudget : r + 1 < (P.toBlockCode.badChallengeSet r L).card)
    (enough : t ≤ (P.toBlockCode.badChallengeSet r L).card) :
    ∃ E : Fin t → Finset ι, (∀ i, (E i).card ≤ r) ∧
      (∀ {i j}, i ≠ j → 2 * r - d ≤ (E i ∪ E j).card) ∧
      (∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → 3 * r - d ≤ (E i ∪ E j ∪ E l).card) := by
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
  have pair {i j : Fin t} (different : i ≠ j) : 2 * r - d ≤ (E i ∪ E j).card := by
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
    change U.card < 3 * r - d at undersized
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

section Packing

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private def occupancy (E : α → Finset ι) (s : Finset α) (x : ι) : ℕ :=
  (s.filter fun i => x ∈ E i).card

private def occupancyLoss (E : α → Finset ι) (s : Finset α) : ℕ :=
  ∑ x : ι, (occupancy E s x - 1)

private theorem occupancyLoss_add_card_biUnion (E : α → Finset ι) (s : Finset α) :
    occupancyLoss E s + (s.biUnion E).card = ∑ i ∈ s, (E i).card := by
  classical
  have atSite (x : ι) :
      occupancy E s x - 1 + (if x ∈ s.biUnion E then 1 else 0) = occupancy E s x := by
    by_cases mem : x ∈ s.biUnion E
    · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp mem
      have pos : 0 < occupancy E s x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩⟩
      simp only [ite_eq_left mem]
      omega
    · have empty : s.filter (fun i => x ∈ E i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact mem (Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      simp [occupancy, empty, mem]
  calc
    occupancyLoss E s + (s.biUnion E).card =
        ∑ x : ι, (occupancy E s x - 1 + (if x ∈ s.biUnion E then 1 else 0)) := by
      have selected : Finset.univ.filter (fun x => x ∈ s.biUnion E) = s.biUnion E := by
        ext x
        simp
      rw [Finset.sum_add_distrib]
      simp only [occupancyLoss, ← Finset.card_filter, selected]
    _ = ∑ x : ι, occupancy E s x := Finset.sum_congr rfl fun x _ => atSite x
    _ = ∑ i ∈ s, (E i).card := by
      simp only [occupancy, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter]
      simp

private theorem occupancy_erase (E : α → Finset ι) (s : Finset α) (x : ι)
    (i : α) (hi : i ∈ s) :
    occupancy E (s.erase i) x = if x ∈ E i then occupancy E s x - 1 else occupancy E s x := by
  unfold occupancy
  rw [Finset.filter_erase]
  split_ifs with hx
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, hx⟩)
  · have absent : i ∉ s.filter (fun j => x ∈ E j) := fun h => hx (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem absent]

private theorem deletion_arithmetic {m t : ℕ} (hle : m ≤ t) :
    (t - 2) * (m - 1) ≤ m * (m - 1 - 1) + (t - m) * (m - 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.add_sub_cancel_left]
      rw [show m.succ.succ + u - 2 = m + u by omega]
      calc
        (m + u) * m.succ ≤ (m + u) * m.succ + m := Nat.le_add_right _ _
        _ = m.succ.succ * m + u * m.succ := by
          rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]
          ring

private theorem occupancyLoss_le_sum_erase (E : α → Finset ι) (s : Finset α) :
    (s.card - 2) * occupancyLoss E s ≤ ∑ i ∈ s, occupancyLoss E (s.erase i) := by
  classical
  unfold occupancyLoss
  rw [Finset.mul_sum, Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro x _
  let m := occupancy E s x
  have hm : m ≤ s.card := Finset.card_filter_le _ _
  calc
    (s.card - 2) * (m - 1) ≤ m * (m - 1 - 1) + (s.card - m) * (m - 1) :=
      deletion_arithmetic hm
    _ = ∑ i ∈ s, (occupancy E (s.erase i) x - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun i => x ∈ E i)]
      have yes : ∑ i ∈ s.filter (fun i => x ∈ E i), (occupancy E (s.erase i) x - 1) =
          m * (m - 1 - 1) := by
        calc
          _ = ∑ _i ∈ s.filter (fun i => x ∈ E i), (m - 1 - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            obtain ⟨his, hx⟩ := Finset.mem_filter.mp hi
            rw [occupancy_erase E s x i his, ite_eq_left hx]
          _ = _ := by simp [m, occupancy]
      have no : ∑ i ∈ s.filter (fun i => x ∉ E i), (occupancy E (s.erase i) x - 1) =
          (s.card - m) * (m - 1) := by
        have cardNo : (s.filter fun i => x ∉ E i).card = s.card - m := by
          have h := Finset.card_filter_add_card_filter_not (s := s) (fun i => x ∈ E i)
          change m + (s.filter fun i => x ∉ E i).card = s.card at h
          omega
        calc
          _ = ∑ _i ∈ s.filter (fun i => x ∉ E i), (m - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            obtain ⟨his, hx⟩ := Finset.mem_filter.mp hi
            rw [occupancy_erase E s x i his, ite_eq_right hx]
          _ = _ := by simp [cardNo]
      rw [yes, no]

private theorem occupancyLoss_bound (E : α → Finset ι) {d : ℕ}
    (s : Finset α) (atLeast : 3 ≤ s.card)
    (triples : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l →
      occupancyLoss E {i, j, l} ≤ d) :
    6 * occupancyLoss E s ≤ d * s.card * (s.card - 1) := by
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h t ih =>
    rw [← hs]
    by_cases three : s.card = 3
    · obtain ⟨i, j, l, ij, il, jl, rfl⟩ := Finset.card_eq_three.mp three
      have loss := triples ij il jl
      rw [three]
      omega
    · have positive : 0 < s.card - 2 := by omega
      have erased (i : α) (hi : i ∈ s) :
          6 * occupancyLoss E (s.erase i) ≤ d * (s.card - 1) * (s.card - 2) := by
        have hcard := Finset.card_erase_of_mem hi
        have hlt : (s.erase i).card < t := by omega
        have enough : 3 ≤ (s.erase i).card := by omega
        have h := ih (s.erase i).card hlt (s.erase i) enough rfl
        rw [hcard, show s.card - 1 - 1 = s.card - 2 by omega] at h
        exact h
      have bound : 6 * (∑ i ∈ s, occupancyLoss E (s.erase i)) ≤
          s.card * (d * (s.card - 1) * (s.card - 2)) := by
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ _i ∈ s, d * (s.card - 1) * (s.card - 2) :=
            Finset.sum_le_sum erased
          _ = _ := by simp
      apply Nat.le_of_mul_le_mul_left (c := s.card - 2) _ positive
      calc
        _ = 6 * ((s.card - 2) * occupancyLoss E s) := by ring
        _ ≤ 6 * (∑ i ∈ s, occupancyLoss E (s.erase i)) :=
          Nat.mul_le_mul_left 6 (occupancyLoss_le_sum_erase E s)
        _ ≤ _ := bound.trans_eq (by ring)

private theorem packing_of_triples {r t d : ℕ} (E : Fin t → Finset ι)
    (atLeast : 3 ≤ t) (full : ∀ i, (E i).card = r)
    (triples : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l →
      3 * r - d ≤ (E i ∪ E j ∪ E l).card) :
    6 * r * t ≤ 6 * Fintype.card ι + d * t * (t - 1) := by
  classical
  have tripleLoss {i j l : Fin t} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
      occupancyLoss E {i, j, l} ≤ d := by
    have count := occupancyLoss_add_card_biUnion E ({i, j, l} : Finset (Fin t))
    have union : ({i, j, l} : Finset (Fin t)).biUnion E = E i ∪ E j ∪ E l := by
      ext x
      simp
    rw [union] at count
    simp [ij, il, jl, full] at count
    have h := triples ij il jl
    rw [Finset.union_assoc] at h
    omega
  have count := occupancyLoss_add_card_biUnion E Finset.univ
  have loss := occupancyLoss_bound E (d := d) Finset.univ (by simpa) @tripleLoss
  simp only [Finset.card_univ, Fintype.card_fin] at loss
  have unionBound := Finset.card_le_univ ((Finset.univ : Finset (Fin t)).biUnion E)
  have total : occupancyLoss E Finset.univ + (Finset.univ.biUnion E).card = r * t := by
    simpa [full, Nat.mul_comm] using count
  calc
    6 * r * t = 6 * occupancyLoss E Finset.univ + 6 * (Finset.univ.biUnion E).card := by
      rw [← mul_add, total]
      ring
    _ ≤ _ := by
      exact (Nat.add_le_add loss (Nat.mul_le_mul_left 6 unionBound)).trans_eq (Nat.add_comm _ _)

end Packing

/-- Residual-shell triple packing excludes more than `r+1` bad challenges.
Here `d = 3r - (n-k) - 1` and `r ≥ 2d+1` ensures a private error site in
each triple of selected witnesses. -/
theorem badChallengeSet_card_le_succ_of_residual_union
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r d : ℕ}
    (radius : 2 * d + 1 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + d + 1)
    (packing : 6 * Fintype.card ι + d * (r + 2) * (r + 1) < 6 * r * (r + 2))
    (L : AffineLine ι F) :
    (P.toBlockCode.badChallengeSet r L).card ≤ r + 1 := by
  classical
  by_contra! overBudget
  have enough : r + 2 ≤ (P.toBlockCode.badChallengeSet r L).card := by omega
  obtain ⟨E, small, _, triples⟩ :=
    P.exists_residual_triple_union_witnesses degreePositive radius border L overBudget enough
  have enoughSites : r ≤ Fintype.card ι := by omega
  choose padded contained full using fun i => Finset.exists_superset_card_eq (small i) enoughSites
  have paddedTriples {i j l} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
      3 * r - d ≤ (padded i ∪ padded j ∪ padded l).card :=
    (triples ij il jl).trans (Finset.card_le_card
      (Finset.union_subset_union (Finset.union_subset_union (contained i) (contained j)) (contained l)))
  have bound := packing_of_triples padded (by omega) full @paddedTriples
  rw [show r + 2 - 1 = r + 1 by omega] at bound
  exact (not_lt_of_ge bound) packing

end ProximityCoding.ReedSolomon.Parameters
