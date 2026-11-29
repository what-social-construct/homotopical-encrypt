module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # Packing from pair and triple union bounds -/

set_option autoImplicit false

namespace ProximityCoding

open scoped BigOperators

private theorem occupancy_of_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r t : ℕ} (E : Fin t → Finset ι)
    (full : ∀ i, (E i).card = r)
    (pairs : ∀ {i j}, i ≠ j → 2 * r - 1 ≤ (E i ∪ E j).card)
    (triples : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l →
      3 * r - 1 ≤ (E i ∪ E j ∪ E l).card) :
    (2 * r - 1) * t ≤ 2 * Fintype.card ι := by
  classical
  have pairInter {i j : Fin t} (different : i ≠ j) : (E i ∩ E j).card ≤ 1 := by
    have identity := Finset.card_union_add_card_inter (E i) (E j)
    have lower := pairs different
    have hi := full i
    have hj := full j
    omega
  have noTwo {i j l : Fin t} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
      (ijOverlap : (E i ∩ E j).Nonempty) (ilOverlap : (E i ∩ E l).Nonempty) : False := by
    have jSize := Finset.card_sdiff_add_card_inter (E j) (E i)
    have lSize := Finset.card_sdiff_add_card_inter (E l) (E i)
    rw [Finset.inter_comm (E j), full j] at jSize
    rw [Finset.inter_comm (E l), full l] at lSize
    have jPositive := Finset.card_pos.mpr ijOverlap
    have lPositive := Finset.card_pos.mpr ilOverlap
    have same : E i ∪ E j ∪ E l = E i ∪ (E j \ E i) ∪ (E l \ E i) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have upper₁ := Finset.card_union_le (E i) (E j \ E i)
    have upper₂ := Finset.card_union_le (E i ∪ (E j \ E i)) (E l \ E i)
    have lower := triples ij il jl
    rw [same] at lower
    have iSize := full i
    omega
  let shared (i : Fin t) (x : ι) : Prop := ∃ j : Fin t, j ≠ i ∧ x ∈ E j
  let privateSites (i : Fin t) := (E i).filter fun x => ¬ shared i x
  have sharedAtMostOne (i : Fin t) : ((E i).filter (shared i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xOwn, j, ji, xOther⟩ := Finset.mem_filter.mp hx
    obtain ⟨yOwn, l, li, yOther⟩ := Finset.mem_filter.mp hy
    by_cases same : j = l
    · subst l
      exact Finset.card_le_one_iff.mp (pairInter ji.symm)
        (Finset.mem_inter.mpr ⟨xOwn, xOther⟩) (Finset.mem_inter.mpr ⟨yOwn, yOther⟩)
    exact (noTwo ji.symm li.symm same
      ⟨x, Finset.mem_inter.mpr ⟨xOwn, xOther⟩⟩
      ⟨y, Finset.mem_inter.mpr ⟨yOwn, yOther⟩⟩).elim
  have enoughPrivate (i : Fin t) : r - 1 ≤ (privateSites i).card := by
    have split := Finset.card_filter_add_card_filter_not (s := E i) (shared i)
    change ((E i).filter (shared i)).card + (privateSites i).card = (E i).card at split
    rw [full i] at split
    have atMostOne := sharedAtMostOne i
    omega
  let owners (x : ι) := (Finset.univ : Finset (Fin t)).filter fun i => x ∈ E i
  let privateOwners (x : ι) := (Finset.univ : Finset (Fin t)).filter fun i => x ∈ privateSites i
  have atMostTwo (x : ι) : (owners x).card ≤ 2 := by
    by_contra! exceeds
    obtain ⟨i, hi, j, hj, l, hl, ij, il, jl⟩ := Finset.two_lt_card.mp exceeds
    have member {a : Fin t} (h : a ∈ owners x) : x ∈ E a := (Finset.mem_filter.mp h).2
    exact noTwo ij il jl
      ⟨x, Finset.mem_inter.mpr ⟨member hi, member hj⟩⟩
      ⟨x, Finset.mem_inter.mpr ⟨member hi, member hl⟩⟩
  have column (x : ι) : (owners x).card + (privateOwners x).card ≤ 2 := by
    by_cases any : (privateOwners x).Nonempty
    · obtain ⟨i, hi⟩ := any
      have privateAtI : ¬ shared i x := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      have unique : owners x ⊆ {i} := by
        intro j hj
        apply Finset.mem_singleton.mpr
        by_contra different
        exact privateAtI ⟨j, different, (Finset.mem_filter.mp hj).2⟩
      have privateSubset : privateOwners x ⊆ owners x := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).1⟩
      have maxOne : (owners x).card ≤ 1 := by
        simpa using Finset.card_le_card unique
      exact (Nat.add_le_add maxOne ((Finset.card_le_card privateSubset).trans maxOne)).trans (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp any, Finset.card_empty, add_zero]
      exact atMostTwo x
  have count (family : Fin t → Finset ι) :
      (∑ i, (family i).card) = ∑ x : ι, ((Finset.univ : Finset (Fin t)).filter fun i => x ∈ family i).card := by
    calc
      (∑ i, (family i).card) = ∑ i, ∑ x : ι, if x ∈ family i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.card_filter]
        simp
      _ = ∑ x : ι, ∑ i, if x ∈ family i then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.card_filter]
  calc
    (2 * r - 1) * t = ∑ _ : Fin t, (2 * r - 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin t, ((E i).card + (privateSites i).card) := by
      apply Finset.sum_le_sum
      intro i _
      rw [full i]
      have enough := enoughPrivate i
      omega
    _ = ∑ x : ι, ((owners x).card + (privateOwners x).card) := by
      simpa only [Finset.sum_add_distrib] using congrArg₂ (· + ·) (count E) (count privateSites)
    _ ≤ ∑ _ : ι, 2 := Finset.sum_le_sum fun x _ => column x
    _ = 2 * Fintype.card ι := by simp [Nat.mul_comm]

/-- Pair and triple union lower bounds persist after padding the supports
to size `r`. On the padded family at most two supports can own a site,
and all but at most one site in each support has a unique owner. -/
theorem two_mul_card_ge_of_pair_triple_unions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r t : ℕ} (E : Fin t → Finset ι)
    (rAtLeastThree : 3 ≤ r) (tAtLeastThree : 3 ≤ t)
    (small : ∀ i, (E i).card ≤ r)
    (pairs : ∀ {i j}, i ≠ j → 2 * r - 1 ≤ (E i ∪ E j).card)
    (triples : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l →
      3 * r - 1 ≤ (E i ∪ E j ∪ E l).card) :
    (2 * r - 1) * t ≤ 2 * Fintype.card ι := by
  classical
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  have distinct : a ≠ b := by
    intro equal
    have values := congrArg Fin.val equal
    simp [a, b] at values
  have enoughSites : r ≤ Fintype.card ι := by
    have lower := pairs distinct
    have upper := Finset.card_le_univ (E a ∪ E b)
    omega
  choose padded contained full using fun i => Finset.exists_superset_card_eq (small i) enoughSites
  apply occupancy_of_full padded full
  · intro i j different
    exact (pairs different).trans (Finset.card_le_card (Finset.union_subset_union (contained i) (contained j)))
  · intro i j l ij il jl
    exact (triples ij il jl).trans (Finset.card_le_card
      (Finset.union_subset_union (Finset.union_subset_union (contained i) (contained j)) (contained l)))

end ProximityCoding
