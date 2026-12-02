module

public import Proximity.MCA.EightPointSecants
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # Three-site secants of an eight-site repetition code -/

set_option autoImplicit false

namespace ProximityCoding.MCA

open Finset

/-- Distinct secants through a singleton use disjoint pairs of other
singletons. Count the incidences with their points. -/
private theorem singletonSecants {α J : Type*} [DecidableEq α]
    (U : Finset α) (lines : Finset J) (points : J → Finset α)
    (inside : ∀ i ∈ lines, points i ⊆ U)
    (three : ∀ i ∈ lines, 3 ≤ (points i).card)
    (unique : ∀ {i j : J}, i ≠ j → ∀ {x y}, x ∈ points i → y ∈ points i →
      x ∈ points j → y ∈ points j → x = y) :
    lines.card * 3 ≤ U.card * ((U.card - 1) / 2) := by
  classical
  apply card_mul_le_card_mul (fun i x => x ∈ points i)
  · intro i hi
    have equal : U.bipartiteAbove (fun i x => x ∈ points i) i = points i := by
      ext x
      simp [bipartiteAbove, and_iff_right_of_imp (fun h => inside i hi h)]
    rw [equal]
    exact three i hi
  · intro x hx
    let through := lines.filter fun i => x ∈ points i
    let rest := fun i => (points i).erase x
    have separate : (through : Set J).PairwiseDisjoint rest := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro y hy hy'
      have h := unique ne (mem_filter.mp hi).2 (mem_erase.mp hy).2
        (mem_filter.mp hj).2 (mem_erase.mp hy').2
      exact (mem_erase.mp hy).1 h.symm
    have fits : through.biUnion rest ⊆ U.erase x := by
      intro y hy
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp h).1, inside i (mem_filter.mp hi).1 (mem_erase.mp h).2⟩
    change through.card ≤ (U.card - 1) / 2
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      through.card * 2 = ∑ _ ∈ through, 2 := by simp
      _ ≤ ∑ i ∈ through, (rest i).card := sum_le_sum fun i hi => by
        rw [show (rest i).card = (points i).card - 1 from card_erase_of_mem (mem_filter.mp hi).2]
        have h := three i (mem_filter.mp hi).1
        omega
      _ = (through.biUnion rest).card := (card_biUnion separate).symm
      _ ≤ (U.erase x).card := card_le_card fits
      _ = _ := card_erase_of_mem hx

/-- A secant containing a repeated point and a second point uses a
distinct unordered pair which is not entirely in the singleton set. -/
private theorem repeatedSecants {α J : Type*} [DecidableEq α]
    (U D : Finset α) (hUD : U ⊆ D) (lines : Finset J) (points : J → Finset α)
    (inside : ∀ i ∈ lines, points i ⊆ D)
    (two : ∀ i ∈ lines, 2 ≤ (points i).card)
    (repeated : ∀ i ∈ lines, ¬ points i ⊆ U)
    (unique : ∀ {i j : J}, i ≠ j → ∀ {x y}, x ∈ points i → y ∈ points i →
      x ∈ points j → y ∈ points j → x = y) :
    lines.card ≤ D.card.choose 2 - U.card.choose 2 := by
  classical
  let pairs := D.powersetCard 2 \ U.powersetCard 2
  have pick (i : ↥lines) : ∃ S ∈ pairs, S ⊆ points i.val := by
    obtain ⟨x, hx, outside⟩ := Finset.not_subset.mp (repeated i i.property)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((points i.val).erase x).card by
      rw [card_erase_of_mem hx]; have enough := two i i.property; omega)
    have diff := (mem_erase.mp hy).1
    have sub : {y,x} ⊆ points i.val := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_erase.mp hy).2
      · rwa [mem_singleton.mp hz]
    refine ⟨{y,x}, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (inside i i.property),
      by simp [diff]⟩, fun h => outside ((mem_powersetCard.mp h).1 (by simp))⟩, sub⟩
  choose pair legal sub using pick
  have inj : Function.Injective (fun i : ↥lines => (⟨pair i, legal i⟩ : ↥pairs)) := by
    intro i j he
    by_contra neq
    have different : i.val ≠ j.val := fun h => neq (Subtype.ext h)
    have eqp : pair i = pair j := congrArg Subtype.val he
    have atMost : (pair i).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      unique different (sub i hx) (sub i hy) (sub j (eqp ▸ hx)) (sub j (eqp ▸ hy))
    have size := (mem_powersetCard.mp (mem_sdiff.mp (legal i)).1).2
    omega
  have count := card_le_card_of_injective inj
  have subset : U.powersetCard 2 ⊆ D.powersetCard 2 := fun _ h =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans hUD, (mem_powersetCard.mp h).2⟩
  simpa [pairs, card_sdiff_of_subset subset, card_powersetCard] using count

private theorem eight_site_arithmetic : ∀ n v : Fin 9, v.val ≤ n.val →
    2*(n.val-v.val)+v.val ≤ 8 →
    n.val.choose 2 - v.val.choose 2 + v.val*((v.val-1)/2)/3 ≤ 10 := by decide

private theorem weightCount {α : Type*} [DecidableEq α]
    (D U : Finset α) (hU : U ⊆ D) (w : α → ℕ)
    (total : ∑ a ∈ D, w a = 8) (positive : ∀ a ∈ D, 0 < w a)
    (single : ∀ a ∈ D, a ∈ U ↔ w a = 1) :
    2 * (D.card - U.card) + U.card ≤ 8 := by
  classical
  have sumHeavy : (D \ U).card * 2 ≤ ∑ a ∈ D \ U, w a := by
    calc
      _ = ∑ _ ∈ D \ U, 2 := by simp
      _ ≤ _ := sum_le_sum fun a ha => by
        obtain ⟨inD,outside⟩ := mem_sdiff.mp ha
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (positive a inD) (Ne.symm (fun h => outside ((single a inD).mpr h))))
  have sumSingle : ∑ a ∈ U, w a = U.card := by
    calc
      _ = ∑ _ ∈ U, 1 := sum_congr rfl fun a ha => (single a (hU ha)).mp ha
      _ = _ := by simp
  have sumAll := sum_sdiff hU (f := w)
  rw [sumSingle,total] at sumAll
  rw [card_sdiff_of_subset hU] at sumHeavy
  omega

private theorem combineCounts {n u light heavy total : ℕ} (un : u ≤ n)
    (weight : 2 * (n-u) + u ≤ 8)
    (lo : light * 3 ≤ u * ((u - 1) / 2))
    (hi : heavy ≤ n.choose 2 - u.choose 2) (all : heavy + light = total) :
    total ≤ 10 := by
  let N : Fin 9 := ⟨n,by omega⟩
  let U : Fin 9 := ⟨u,by omega⟩
  have bounded := eight_site_arithmetic N U un weight
  exact all ▸ (Nat.add_le_add hi ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr lo)).trans bounded

/-- At most ten different secants have at least three of the eight
sites and at least two distinct received pairs. -/
theorem eightPoint_threeSiteSecants_le_ten {α J I : Type*} [DecidableEq α] [Fintype J] [Fintype I]
    (length : Fintype.card I = 8) (color : I → α) (E : J → Finset I)
    (three : ∀ i, 3 ≤ (E i).card)
    (multiple : ∀ i, ∃ x ∈ E i, ∃ y ∈ E i, color x ≠ color y)
    (saturated : ∀ i x y, x ∈ E i → color x = color y → y ∈ E i)
    (unique : ∀ {i j : J}, i ≠ j → ∀ {x y}, x ∈ E i → y ∈ E i →
      x ∈ E j → y ∈ E j → color x = color y) : Fintype.card J ≤ 10 := by
  classical
  let D := univ.image color
  let fiber (a : α) := univ.filter fun i => color i = a
  let U := D.filter fun a => (fiber a).card = 1
  let points (i : J) := (E i).image color
  have subset : U ⊆ D := filter_subset _ _
  have inside (i : J) : points i ⊆ D := image_subset_image (E i).subset_univ
  have disjointPairs {i j : J} (hij : i ≠ j) {a b : α}
      (ai : a ∈ points i) (bi : b ∈ points i) (aj : a ∈ points j) (bj : b ∈ points j) :
      a = b := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ai
    obtain ⟨y, hy, rfl⟩ := mem_image.mp bi
    obtain ⟨x', hx', eqx⟩ := mem_image.mp aj
    obtain ⟨y', hy', eqy⟩ := mem_image.mp bj
    exact unique hij hx hy (saturated j _ _ hx' eqx) (saturated j _ _ hy' eqy)
  let light := univ.filter fun i => points i ⊆ U
  let heavy := univ \ light
  have large (i) (hi : i ∈ light) : 3 ≤ (points i).card := by
    have faithful : Set.InjOn color (E i) := by
      intro x hx y hy eqc
      have memU := (mem_filter.mp hi).2 (mem_image_of_mem color hx)
      have one := (mem_filter.mp memU).2
      apply (card_le_one (s := fiber (color x))).mp one.le
      · simp [fiber]
      · simp [fiber, eqc]
    exact (three i).trans_eq (card_image_of_injOn faithful).symm
  have lo := singletonSecants U light points (fun _ hi => (mem_filter.mp hi).2)
    large @disjointPairs
  have hi := repeatedSecants U D subset heavy points (fun i _ => inside i)
    (fun i _ => by
      obtain ⟨x, hx, y, hy, diff⟩ := multiple i
      exact one_lt_card.mpr ⟨_, mem_image_of_mem color hx, _, mem_image_of_mem color hy, diff⟩)
    (fun i hi h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) @disjointPairs
  have partition : heavy.card + light.card = Fintype.card J := by
    simpa [heavy] using card_sdiff_add_card_eq_card light.subset_univ
  apply combineCounts (card_le_card subset) _ lo hi partition
  apply weightCount D U subset (fun a => (fiber a).card)
  · simpa [D, fiber, length] using (card_eq_sum_card_image color univ).symm
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  · intro a ha
    exact mem_filter.trans (and_iff_right ha)

end ProximityCoding.MCA

namespace ProximityCoding.ReedSolomon.Parameters

variable {F : Type*} [Field F] [Fintype F]

theorem worstBadCount_five_le_ten_of_degree_one (P : Parameters F (Fin 8))
    (hk : P.degreeBound = 1) : P.toBlockCode.worstBadCount 5 ≤ 10 := by
  classical
  apply (P.toBlockCode.worstBadCount_le_iff 5 10).mpr
  intro L
  let B := P.toBlockCode.badChallengeSet 5 L
  obtain ⟨E, large, multiple, saturated, unique⟩ :=
    P.exists_rich_secants_of_bad hk L (r := 5) (by decide)
      (fun i : ↥B => (i : F)) Subtype.val_injective (fun i => i.property)
  simpa [B] using MCA.eightPoint_threeSiteSecants_le_ten (Fintype.card_fin 8) (BlockCode.pairWord L) E large
    multiple saturated @unique

end ProximityCoding.ReedSolomon.Parameters
