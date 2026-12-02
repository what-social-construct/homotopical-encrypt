module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.IntervalCases

public section

/-! # Rank-one triples after projection away from a four-dimensional span

A triple that projects onto a line consists of sites killed by the projection
and one nonempty class of nonzero parallel sites. Eight-wise independence
bounds the sizes of those classes in the sixteen-site syndrome configuration.
-/

set_option autoImplicit false

namespace ProximityCoding.FiveErrorOverlap

open scoped BigOperators Classical
open Module Submodule

private theorem class_weight (z m : ℕ) (loops : z ≤ 4) (small : z + m ≤ 5) :
    (16 - z) * ((z + m).choose 3 - z.choose 3) ≤ 72 * m := by
  have hm : m ≤ 5 := by omega
  interval_cases z <;> interval_cases m <;> first | decide | omega

/-- In a sixteen-site partition with at most four zero sites, every parallel
class together with the zero sites has size at most five. At most 72 triples
use exactly one nonzero class. -/
theorem card_singleClass_triples_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (n : Fintype.card ι = 16) (color : ι → κ) (zero : κ)
    (Z : Finset ι) (hZ : ∀ i, i ∈ Z ↔ color i = zero) (loops : Z.card ≤ 4)
    (small : ∀ a, a ≠ zero → (Finset.univ.filter fun i => color i = zero ∨ color i = a).card ≤ 5) :
    ((Finset.univ.powersetCard 3).filter fun T =>
      ∃ a, a ≠ zero ∧ (∃ i ∈ T, color i = a) ∧ ∀ i ∈ T, color i = zero ∨ color i = a).card ≤ 72 := by
  classical
  let R := Finset.univ \ Z
  let colors := R.image color
  let members (a : κ) := R.filter fun i => color i = a
  let triples (a : κ) := ((Z ∪ members a).powersetCard 3) \ Z.powersetCard 3
  have partition : ∑ a ∈ colors, (members a).card = R.card :=
    (Finset.card_eq_sum_card_image color R).symm
  have cover : ((Finset.univ.powersetCard 3).filter fun T =>
      ∃ a, a ≠ zero ∧ (∃ i ∈ T, color i = a) ∧ ∀ i ∈ T, color i = zero ∨ color i = a)
      ⊆ colors.biUnion triples := by
    intro T hT
    obtain ⟨size, a, ha, ⟨p, hp, hcolor⟩, within⟩ := Finset.mem_filter.mp hT
    have outside : p ∉ Z := fun hz => ha (hcolor.symm.trans ((hZ p).mp hz))
    have inR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩
    apply Finset.mem_biUnion.mpr ⟨a, Finset.mem_image.mpr ⟨p, inR, hcolor⟩, ?_⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp size).2⟩, ?_⟩
    · intro i hi
      rcases within i hi with hz | hc
      · exact Finset.mem_union_left _ ((hZ i).mpr hz)
      · have hz : i ∉ Z := fun member => ha (hc.symm.trans ((hZ i).mp member))
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩, hc⟩)
    · exact fun h => outside ((Finset.mem_powersetCard.mp h).1 hp)
  have rsize : R.card = 16 - Z.card := by simp [R, Finset.card_sdiff_of_subset, n]
  have weight (a : κ) (ha : a ∈ colors) : R.card * (triples a).card ≤ 72 * (members a).card := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hn : color i ≠ zero := fun h => (Finset.mem_sdiff.mp hi).2 ((hZ i).mpr h)
    have disj : Disjoint Z (members (color i)) := by
      apply Finset.disjoint_left.mpr
      exact fun _ hz h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hz
    have cap : (Z ∪ members (color i)).card ≤ 5 := by
      apply (Finset.card_le_card ?_).trans (small (color i) hn)
      intro j hj
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hj with hz | hc
      · exact Or.inl ((hZ j).mp hz)
      · exact Or.inr (Finset.mem_filter.mp hc).2
    have sub : Z.powersetCard 3 ⊆ (Z ∪ members (color i)).powersetCard 3 := by
      intro t ht
      obtain ⟨h, size⟩ := Finset.mem_powersetCard.mp ht
      exact Finset.mem_powersetCard.mpr ⟨h.trans Finset.subset_union_left, size⟩
    rw [Finset.card_union_of_disjoint disj] at cap
    simpa only [rsize, triples, Finset.card_sdiff_of_subset sub, Finset.card_powersetCard,
      Finset.card_union_of_disjoint disj] using class_weight Z.card (members (color i)).card loops cap
  have total : R.card * (colors.biUnion triples).card ≤ R.card * 72 := calc
    R.card * (colors.biUnion triples).card ≤ R.card * ∑ a ∈ colors, (triples a).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ a ∈ colors, R.card * (triples a).card := Finset.mul_sum ..
    _ ≤ ∑ a ∈ colors, 72 * (members a).card := Finset.sum_le_sum weight
    _ = R.card * 72 := by rw [← Finset.mul_sum, partition, Nat.mul_comm]
  exact (Finset.card_le_card cover).trans <| Nat.le_of_mul_le_mul_left total (by omega)

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Fintype ι] [DecidableEq ι]

/-- The span of the specified parity-check columns. -/
def columnSpan (v : ι → V) (S : Finset ι) : Submodule F V :=
  Submodule.span F (v '' (↑S : Set ι))

omit [FiniteDimensional F V] [Fintype ι] [DecidableEq ι] in
private theorem columnSpan_le_iff (v : ι → V) (S : Finset ι) (A : Submodule F V) :
    columnSpan v S ≤ A ↔ ∀ i ∈ S, v i ∈ A := by
  rw [columnSpan, Submodule.span_le]
  exact ⟨fun h i hi => h ⟨i, hi, rfl⟩, fun h _ ⟨i, hi, equal⟩ => equal ▸ h i hi⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Restricting the quotient map to the support span has kernel equal to
the part of that span lying in the rational syndrome space. -/
theorem quotient_column_rank (v : ι → V) (J : Submodule F V) (E : Finset ι) :
    finrank F (columnSpan (F := F) (fun i => J.mkQ (v i)) E) +
      finrank F ↥(J ⊓ columnSpan v E) = finrank F (columnSpan (F := F) v E) := by
  let U := columnSpan (F := F) v E
  have rank := (J.mkQ.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at rank
  have kerRank := Submodule.finrank_map_subtype_eq U (J.comap U.subtype)
  rw [Submodule.map_comap_subtype, inf_comm] at kerRank
  rw [← kerRank] at rank
  have image : U.map J.mkQ = columnSpan (F := F) (fun i => J.mkQ (v i)) E := by
    change (Submodule.span F (v '' (↑E : Set ι))).map J.mkQ = _
    rw [Submodule.map_span, Set.image_image]
    rfl
  rwa [image] at rank

omit [Fintype ι] in
/-- A support with independent original columns has quotient rank equal to
its size minus the dimension of its intersection with the fixed subspace.
If no deletion contains that intersection, every one-site deletion already
spans the same quotient subspace (the quotient restriction has no coloop). -/
theorem exact_support_quotient_no_coloop (v : ι → V) (J : Submodule F V) (E : Finset ι)
    (independent : LinearIndependent F (fun i : E => v i))
    (exactSupport : ∀ i ∈ E, ¬ J ⊓ columnSpan v E ≤ columnSpan v (E.erase i)) :
    let q := fun i => J.mkQ (v i)
    finrank F (columnSpan (F := F) q E) = E.card - finrank F ↥(J ⊓ columnSpan v E) ∧
      ∀ i ∈ E, columnSpan (F := F) q (E.erase i) = columnSpan q E := by
  let q := fun i => J.mkQ (v i)
  have supportRank (S : Finset ι) (sub : S ⊆ E) :
      finrank F (columnSpan (F := F) v S) = S.card := by
    let f (i : S) : E := ⟨i, sub i.property⟩
    have inj : Function.Injective f := fun i j eq => Subtype.ext (congrArg (fun x : E => (x : ι)) eq)
    have h := finrank_span_eq_card (independent.comp f inj)
    have same : v '' (S : Set ι) = Set.range ((fun i : E => v i) ∘ f) := by
      ext w
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.property, rfl⟩
    rw [columnSpan, same]
    exact h.trans (Fintype.card_coe S)
  have fullRank := supportRank E (Finset.Subset.refl E)
  have rank := quotient_column_rank v J E
  rw [fullRank] at rank
  change finrank F (columnSpan (F := F) q E) + _ = E.card at rank
  change finrank F (columnSpan (F := F) q E) = _ ∧ _
  refine ⟨by omega, ?_⟩
  intro i hi
  have sub (w : ι → V) : columnSpan (F := F) w (E.erase i) ≤ columnSpan w E :=
    (columnSpan_le_iff w _ _).mpr fun j hj =>
      (columnSpan_le_iff w E _).mp le_rfl j (Finset.erase_subset i E hj)
  have lower : J ⊓ columnSpan v (E.erase i) < J ⊓ columnSpan v E := by
    refine lt_of_le_of_ne (inf_le_inf_left _ (sub v)) ?_
    exact fun eq => exactSupport i hi (eq ▸ (inf_le_right : J ⊓ columnSpan v (E.erase i) ≤ _))
  have drop := Submodule.finrank_lt_finrank_of_lt lower
  have residual := quotient_column_rank v J (E.erase i)
  rw [supportRank _ (Finset.erase_subset i E), Finset.card_erase_of_mem hi] at residual
  apply Submodule.eq_of_le_of_finrank_le
  · apply (columnSpan_le_iff q _ _).mpr
    exact fun j hj => (columnSpan_le_iff q E _).mp le_rfl j (Finset.erase_subset i E hj)
  · change finrank F (columnSpan (F := F) q E) ≤ finrank F (columnSpan (F := F) q (E.erase i))
    change finrank F (columnSpan (F := F) q (E.erase i)) + _ = _ at residual
    omega

omit [DecidableEq ι] in
private theorem few_columns (v : ι → V)
    (ranks : ∀ S : Finset ι, S.card ≤ 8 → finrank F (columnSpan (F := F) v S) = S.card)
    (A : Submodule F V) (low : finrank F A < 8) :
    (Finset.univ.filter fun i => v i ∈ A).card ≤ finrank F A := by
  classical
  by_contra! many
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt many)
  have le : columnSpan v S ≤ A := (columnSpan_le_iff v S A).mpr fun i hi =>
    (Finset.mem_filter.mp (sub hi)).2
  have d := Submodule.finrank_mono le
  rw [ranks S (by omega), card] at d
  omega

/-- For any sixteen columns with the eight-wise independence rank profile,
at most 72 triples intersect a fixed four-space in **exactly** two dimensions.
After quotienting by the four-space, these are precisely the rank-one triples. -/
theorem card_intersection_rank_two_triples_le (n : Fintype.card ι = 16) (v : ι → V)
    (ranks : ∀ S : Finset ι, S.card ≤ 8 → finrank F (columnSpan (F := F) v S) = S.card)
    (J : Submodule F V) (four : finrank F J = 4) :
    ((Finset.univ.powersetCard 3).filter fun T => finrank F ↥(J ⊓ columnSpan (F := F) v T) = 2).card ≤ 72 := by
  classical
  let color (i : ι) := J ⊔ columnSpan v {i}
  let Z := Finset.univ.filter fun i => v i ∈ J
  have color_le (i : ι) {A : Submodule F V} (sub : J ≤ A) :
      color i ≤ A ↔ v i ∈ A := by
    simp [color, sup_le_iff, sub, columnSpan_le_iff]
  have hZ (i : ι) : i ∈ Z ↔ color i = J := by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => le_antisymm ((color_le i le_rfl).mpr h) le_sup_left,
      fun h => (color_le i le_rfl).mp h.le⟩
  have upper (i : ι) : finrank F (color i) ≤ 5 := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq J (columnSpan v {i})
    rw [four, ranks _ (by simp), Finset.card_singleton] at d
    dsimp [color]
    omega
  have level (i : ι) (nonzero : color i ≠ J) : finrank F (color i) = 5 := by
    have strict : J < color i := lt_of_le_of_ne le_sup_left (Ne.symm nonzero)
    have greater := Submodule.finrank_lt_finrank_of_lt strict
    have five := upper i
    omega
  have cap (A : Submodule F V) (ha : A ≠ J) :
      (Finset.univ.filter fun i => color i = J ∨ color i = A).card ≤ 5 := by
    by_cases used : ∃ i, color i = A
    · obtain ⟨i, rfl⟩ := used
      apply (Finset.card_le_card ?_).trans
        ((few_columns v ranks (color i) (by have := upper i; omega)).trans (upper i))
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      apply (color_le j (A := color i) le_sup_left).mp
      rcases (Finset.mem_filter.mp hj).2 with zero | same
      · rw [zero]; exact le_sup_left
      · exact same.le
    · apply (Finset.card_le_card ?_).trans ((few_columns v ranks J (by omega)).trans (by omega))
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hz | eq
      · exact (hZ i).mpr hz
      · exact (used ⟨i, eq⟩).elim
  have total := card_singleClass_triples_le n color J Z hZ
    ((few_columns v ranks J (by omega)).trans four.le) cap
  apply (Finset.card_le_card ?_).trans total
  intro T hT
  obtain ⟨size, intersection⟩ := Finset.mem_filter.mp hT
  have three := (Finset.mem_powersetCard.mp size).2
  let A := J ⊔ columnSpan v T
  have five : finrank F A = 5 := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq J (columnSpan v T)
    rw [four, ranks T (by omega), three, intersection] at d
    dsimp [A]
    omega
  have contained (i : ι) (hi : i ∈ T) : color i ≤ A := by
    apply (color_le i le_sup_left).mpr
    exact (columnSpan_le_iff v T A).mp le_sup_right i hi
  have outside : ∃ i ∈ T, color i ≠ J := by
    by_contra! allZero
    have sub : columnSpan v T ≤ J := (columnSpan_le_iff v T J).mpr fun i hi =>
      (color_le i le_rfl).mp (allZero i hi).le
    have same : A = J := sup_eq_left.mpr sub
    rw [same, four] at five
    contradiction
  obtain ⟨p, hp, different⟩ := outside
  have eqA (i : ι) (hi : i ∈ T) (nonzero : color i ≠ J) : color i = A :=
    Submodule.eq_of_le_of_finrank_le (contained i hi) (by rw [five, level i nonzero])
  refine Finset.mem_filter.mpr ⟨size, color p, different, ⟨p, hp, rfl⟩, ?_⟩
  intro i hi
  by_cases zero : color i = J
  · exact Or.inl zero
  · exact Or.inr ((eqA i hi zero).trans (eqA p hp different).symm)


/-- Triples which, together with the fixed four-space, span a five-space
containing exactly those three sites of the configuration. -/
noncomputable def isolatedTriples (v : ι → V) (J : Submodule F V) : Finset (Finset ι) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun T =>
    let A := J ⊔ columnSpan v T
    finrank F A = 5 ∧ ∀ i, v i ∈ A ↔ i ∈ T

/-- Two different isolated triples cannot share a column outside the four-space.
Consequently, if the four-space contains z sites, each triple consumes 3-z
private sites. A nonempty family has z ≤ 2. -/
theorem isolatedTriples_packing (v : ι → V) (J : Submodule F V) (four : finrank F J = 4) :
    let Z := Finset.univ.filter fun i => v i ∈ J
    ((isolatedTriples v J).Nonempty → Z.card ≤ 2) ∧
    (3 - Z.card) * (isolatedTriples v J).card ≤ Fintype.card ι - Z.card := by
  classical
  let Z := Finset.univ.filter fun i => v i ∈ J
  let family := isolatedTriples v J
  let flat (T : Finset ι) := J ⊔ columnSpan v T
  have data {T : Finset ι} (hT : T ∈ family) :
      T.card = 3 ∧ finrank F (flat T) = 5 ∧ ∀ i, v i ∈ flat T ↔ i ∈ T :=
    ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2,
      (Finset.mem_filter.mp hT).2⟩
  have inside {T : Finset ι} (hT : T ∈ family) : Z ⊆ T := fun i hi =>
    ((data hT).2.2 i).mp ((show J ≤ flat T from le_sup_left) (Finset.mem_filter.mp hi).2)
  have atMostTwo {T : Finset ι} (hT : T ∈ family) : Z.card ≤ 2 := by
    have bound := Finset.card_le_card (inside hT)
    have size := (data hT).1
    by_contra! large
    have equal := Finset.eq_of_subset_of_card_le (inside hT) (by omega)
    have span : columnSpan v T ≤ J := (columnSpan_le_iff v T J).mpr fun i hi =>
      (Finset.mem_filter.mp (equal ▸ hi : i ∈ Z)).2
    have same : flat T = J := sup_eq_left.mpr span
    have five := (data hT).2.1
    rw [same, four] at five
    contradiction
  have disjoint : (family : Set (Finset ι)).PairwiseDisjoint (fun T => T \ Z) := by
    intro T hT U hU different
    apply Finset.disjoint_left.mpr
    intro i hiT hiU
    have outside : v i ∉ J := fun h => (Finset.mem_sdiff.mp hiT).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let A := J ⊔ columnSpan v {i}
    have eqFlat {K : Finset ι} (hK : K ∈ family) (member : i ∈ K) : A = flat K := by
      have lower : J < A := by
        apply lt_of_le_of_ne le_sup_left
        intro eq
        have inA : v i ∈ A := (columnSpan_le_iff v {i} A).mp le_sup_right i (by simp)
        exact outside (eq.symm ▸ inA)
      have rank := Submodule.finrank_lt_finrank_of_lt lower
      apply Submodule.eq_of_le_of_finrank_le
      · apply sup_le le_sup_left
        simpa only [columnSpan_le_iff, Finset.mem_singleton, forall_eq] using
          ((data hK).2.2 i).mpr member
      · rw [(data hK).2.1]
        omega
    have same := (eqFlat hT (Finset.mem_sdiff.mp hiT).1).symm.trans
      (eqFlat hU (Finset.mem_sdiff.mp hiU).1)
    apply different
    ext j
    exact ((data hT).2.2 j).symm.trans (same ▸ (data hU).2.2 j)
  have sub : family.biUnion (fun T => T \ Z) ⊆ Finset.univ \ Z := by
    intro i hi
    obtain ⟨T, _, hiT⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hiT).2⟩
  refine ⟨fun ⟨_, hT⟩ => atMostTwo hT, ?_⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_biUnion disjoint, Finset.card_sdiff_of_subset Z.subset_univ, Finset.card_univ] at count
  have size_sum : (∑ T ∈ family, (T \ Z).card) = family.card * (3 - Z.card) := by
    calc
      _ = ∑ _ ∈ family, (3 - Z.card) := Finset.sum_congr rfl fun T hT => by
        rw [Finset.card_sdiff_of_subset (inside hT), (data hT).1]
      _ = _ := by simp
  change (3 - Z.card) * family.card ≤ Fintype.card ι - Z.card
  rw [Nat.mul_comm, ← size_sum]
  exact count

/-- A sixteen-site configuration has at most fourteen isolated triples at one
four-dimensional span. For zero or one site in that span, the packing
inequality sharpens the number to five or seven, respectively. -/
theorem card_isolatedTriples_le (n : Fintype.card ι = 16) (v : ι → V)
    (J : Submodule F V) (four : finrank F J = 4) : (isolatedTriples v J).card ≤ 14 := by
  classical
  let Z := Finset.univ.filter fun i => v i ∈ J
  obtain ⟨conditional, count⟩ := isolatedTriples_packing v J four
  change (3 - Z.card) * (isolatedTriples v J).card ≤ Fintype.card ι - Z.card at count
  rw [n] at count
  by_cases has : (isolatedTriples v J).Nonempty
  · have z : Z.card ≤ 2 := conditional has
    interval_cases h : Z.card <;> omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp has]

end ProximityCoding.FiveErrorOverlap
