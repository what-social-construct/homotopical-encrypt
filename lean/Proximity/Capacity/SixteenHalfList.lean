module

public import Proximity.Capacity.LocatorPrefix
public import Proximity.Capacity.SixteenCosetList
public import Proximity.MCA.SixteenHalfBoundary

@[expose] public section

/-! # The five-to-six list crossing on the half-rate sixteen-site domain -/

set_option autoImplicit false

namespace ProximityCoding

open BlockCode CapacityList Finset

namespace ReedSolomon.Parameters

/-- Seven words within five errors would contribute at least 148 pairs of
agreements with the center, but distinct words contribute at most 147. -/
theorem vectorListSizeBound_sixteen_five
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (P : Parameters F ι) (σ : Type*) [Fintype σ]
    (hlen : P.length = 16) (hk : P.degreeBound = 8) :
    (P.vectorBlockCode σ).ListSizeBound 5 6 := by
  classical
  intro w
  by_contra! large
  let C := P.vectorBlockCode σ
  let BallWord := {c : VectorWord ι F σ // c ∈ C.Ball 5 w}
  let : Fintype BallWord := Fintype.ofFinite _
  have size : 7 ≤ Fintype.card BallWord := by
    simpa [BlockCode.ballCard, Nat.card_eq_fintype_card, BallWord, C] using (Nat.succ_le_of_lt large)
  let word : Fin 7 ↪ BallWord := (Fin.castLEEmb size).trans (Fintype.equivFin _).symm.toEmbedding
  change Fintype.card ι = 16 at hlen
  let hits (i : ι) := univ.filter fun j : Fin 7 => (word j).val i = w i
  have agrees (j : Fin 7) : 11 ≤ (agreementSet (word j).val w).card := by
    have sum := agreement_card_add_hammingDistance (word j).val w
    have dist := (word j).property.2
    omega
  have incidence : 77 ≤ ∑ i, (hits i).card := calc
    77 = ∑ _ : Fin 7, 11 := by simp
    _ ≤ ∑ j, (agreementSet (word j).val w).card := sum_le_sum fun j _ => agrees j
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := univ) (fun j i => (word j).val i = w i)
  let pairs := (univ : Finset (Fin 7)).powersetCard 2
  have pairBound (T : Finset (Fin 7)) (hT : T ∈ pairs) :
      (univ.filter fun i => T ⊆ hits i).card ≤ 7 := by
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    by_contra! many
    obtain ⟨S, sub, hS⟩ := exists_subset_card_eq (show 8 ≤ _ from many)
    have equal := P.vectorDeterminedBy_degreeBound σ (word a).property.1 (word b).property.1
      S (hS.trans hk.symm) (by
        intro i hi
        have both := (mem_filter.mp (sub hi)).2
        exact ((mem_filter.mp (both (by simp : a ∈ ({a,b} : Finset _)))).2).trans
          ((mem_filter.mp (both (by simp : b ∈ ({a,b} : Finset _)))).2).symm)
    exact ne (word.injective (Subtype.ext equal))
  have above (i : ι) : pairs.bipartiteAbove (fun i T => T ⊆ hits i) i =
      (hits i).powersetCard 2 := by
    ext T
    simp [pairs, bipartiteAbove, mem_powersetCard, and_comm]
  have pairsBound : ∑ i, (hits i).card.choose 2 ≤ 147 := calc
    _ = ∑ i, (pairs.bipartiteAbove (fun i T => T ⊆ hits i) i).card := by
      simp_rw [above, card_powersetCard]
    _ = ∑ T ∈ pairs, (univ.filter fun i => T ⊆ hits i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _ ∈ pairs, 7 := sum_le_sum pairBound
    _ = 147 := by simp [pairs, card_powersetCard]; decide
  have convex (i : ι) : 4 * (hits i).card ≤ (hits i).card.choose 2 + 10 := by
    have small : (hits i).card ≤ 7 := by simpa using card_le_univ (hits i)
    generalize (hits i).card = a at *
    interval_cases a <;> decide
  have total := sum_le_sum (s := (univ : Finset ι)) (fun i _ => convex i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hlen] at total
  omega

end ReedSolomon.Parameters


namespace Capacity.SixteenHalfList

open MCA.LengthSixteenOverlap
open scoped Classical

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- On these sixteen sites, recording the sum and product of ten points
gives at most 272 labels for 8008 subsets. One center therefore has at
least thirty list members at six errors in every extension. -/
theorem not_listSizeBound_six_twentyNine (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 17) F] (σ : Type*) [Fintype σ] [Nonempty σ] :
    ¬ ((parametersOver F).vectorBlockCode σ).ListSizeBound 6 29 := by
  classical
  let unit (i : Fin 16) : (ZMod 17)ˣ := Units.mk0 (site i)
    (by rw [site_eq_pow]; exact pow_ne_zero _ (by decide))
  let enumerate := Equiv.ofBijective unit ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ eq => site_injective (congrArg Units.val eq),
      by rw [Fintype.card_fin, ZMod.card_units]⟩)
  let index := enumerate.trans (Subgroup.topEquiv (G := (ZMod 17)ˣ)).toEquiv.symm
  exact (parametersOver F).not_vectorListSizeBound_locatorPrefix σ (by change 0 < 8; decide)
    (algebraMap (ZMod 17) F) ⊤ 1 index (by intro i; rw [Units.val_one, one_mul]; rfl) 1 29
    (by change 16 * (Fintype.card (ZMod 17)) ^ 1 * 29 < Nat.choose 16 10
        rw [ZMod.card]; decide)

/-- Every integer list budget from six through twenty-nine has its first
unsafe count at six, at all positive interleaving widths. -/
theorem certificate_of_budget (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 17) F] (σ : Type*) [Fintype σ] [Nonempty σ] (ε : ℝ)
    (lo : 6 ≤ ε * (Fintype.card F : ℝ)) (hi : ε * (Fintype.card F : ℝ) < 30) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (fun r => FractionalListSizeBoundAt ((parametersOver F).vectorBlockCode σ)
        (relativeRadius (ι := Fin 16) r) ε (Fintype.card F)) 5 := by
  classical
  let P := parametersOver F
  have hn : 0 < Fintype.card (Fin 16) := by decide
  refine ⟨by decide, fun _ _ hrs =>
    fractionalListSizeBoundAt_antitone _ _ _ (relativeRadius_mono hrs), ?_, ?_⟩
  · intro w
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn]
    have upper := P.vectorListSizeBound_sixteen_five σ rfl rfl w
    exact (by exact_mod_cast upper : ((P.vectorBlockCode σ).ballCard 5 w : ℝ) ≤ 6).trans lo
  · intro safe
    apply not_listSizeBound_six_twentyNine F σ
    intro w
    have bound := (safe w).trans_lt hi
    rw [(P.vectorBlockCode σ).ballCardAt_relativeRadius_eq_ballCard hn] at bound
    exact Nat.lt_succ_iff.mp (by exact_mod_cast bound)

theorem list_128_certificate (σ : Type*) [Fintype σ] [Nonempty σ] :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (fun r => FractionalListSizeBoundAt (MCA.SixteenHalfBoundary.parameters.vectorBlockCode σ)
        (relativeRadius (ι := Fin 16) r) (1/2^128)
        (Fintype.card MCA.SixteenHalfBoundary.RSField)) 5 := by
  classical
  apply certificate_of_budget
  all_goals rw [MCA.LengthSixteenQuarter.card_RSField]; norm_num

theorem list_128_safeRelativeRadii_eq_Ico (σ : Type*) [Fintype σ] [Nonempty σ] :
    safeRelativeRadii (MCA.SixteenHalfBoundary.parameters.vectorBlockCode σ) (1/2^128)
      (Fintype.card MCA.SixteenHalfBoundary.RSField) = Set.Ico 0 (3/8 : ℝ) := by
  have endpoint : relativeRadius (ι := Fin 16) (5 + 1) = (3/8 : ℝ) := by
    norm_num [relativeRadius]
  rw [← endpoint]
  exact safeRelativeRadii_eq_Ico_of_gridCertificate _ (list_128_certificate σ)

/-- Exact 128-bit safe radii over every finite extension of the base field.
The empty interval at degrees up to 31 records failure already at count zero. -/
theorem list_128_all_extension_degrees (e : ℕ) (he : 0 < e)
    (σ : Type*) [Fintype σ] [Nonempty σ] :
    safeRelativeRadii ((parametersOver (GaloisField 17 e)).vectorBlockCode σ) (1/2^128)
      (17^e) =
      Set.Ico 0 (if e ≤ 31 then 0 else if e = 32 then 6/16 else if e = 33 then 7/16
        else if e = 34 then 8/16 else 9/16 : ℝ) := by
  classical
  let F := GaloisField 17 e
  let : Fintype F := Fintype.ofFinite _
  let P := parametersOver F
  have card : Fintype.card F = 17^e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 17 e he.ne'
  rw [← card]
  have degree : P.degreeBound = 8 := rfl
  split_ifs with small e32 e33 e34
  · have bound : (1/2^128 : ℝ) * Fintype.card F < 1 := by
      rw [card, Nat.cast_pow, Nat.cast_ofNat]
      have h : (17 : ℝ)^e ≤ 17^31 := pow_le_pow_right₀ (by norm_num) small
      norm_num at h ⊢
      linarith
    rw [Set.Ico_self]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro δ hδ
    apply not_fractionalListSizeBoundAt_of_budget_lt_one (P.vectorBlockCode σ)
      (w := 0) ?_ hδ.1 bound hδ.2
    exact fun _ => (P.fAdditive_of_degreeBound_pos (by omega)).zero_mem
  · subst e
    simpa only [show (6/16 : ℝ) = 3/8 by norm_num] using list_128_safeRelativeRadii_eq_Ico σ
  · subst e
    exact SixteenCosetList.list_128_safeRelativeRadii_eq_Ico σ
  · have budgetLow : ((Nat.choose (Fintype.card (Fin 16)) P.degreeBound /
        (P.degreeBound + 1) : ℕ) : ℝ) ≤ (1/2^128 : ℝ) * Fintype.card F := by
      rw [degree, Fintype.card_fin, card, e34]
      norm_num [Nat.choose]
    have budgetHigh : (1/2^128 : ℝ) * Fintype.card F <
        (Nat.choose (Fintype.card (Fin 16)) P.degreeBound : ℝ) := by
      rw [degree, Fintype.card_fin, card, e34]
      norm_num [Nat.choose]
    have cert := P.vectorFractionalListGridCertificate_before_capacity (σ := σ)
      (by omega) (by rw [degree, Fintype.card_fin]; decide) budgetLow budgetHigh
    have safe := safeRelativeRadii_eq_Ico_of_gridCertificate _ cert
    norm_num [degree, relativeRadius] at safe ⊢
    exact safe
  · have large : 35 ≤ e := by omega
    have budget : (Nat.choose (Fintype.card (Fin 16)) P.degreeBound : ℝ) ≤
        (1/2^128 : ℝ) * Fintype.card F := by
      rw [degree, Fintype.card_fin, card, Nat.cast_pow, Nat.cast_ofNat]
      have h : (17 : ℝ)^35 ≤ 17^e := pow_le_pow_right₀ (by norm_num) large
      norm_num [Nat.choose] at h ⊢
      linarith
    have safe := P.vectorFractionalListSafeRelativeRadii_eq_Ico (σ := σ)
      (by norm_num) (by omega) (by decide) (by rw [degree, Fintype.card_fin]; decide) budget
    norm_num [degree, relativeRadius] at safe ⊢
    exact safe

end Capacity.SixteenHalfList

end ProximityCoding
