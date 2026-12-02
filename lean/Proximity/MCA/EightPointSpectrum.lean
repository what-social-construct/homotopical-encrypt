module

public import Proximity.MCA.EightPointTenHits
public import Proximity.MCA.EightPointAllSecants
public import Proximity.MCA.EightPointSecantPacking

@[expose] public section

/-! # The full pair-MCA spectrum for an eight-site repetition code -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F : Type*} [Field F] [Fintype F]

theorem worstBadCount_five_eq_ten (P : Parameters F (Fin 8))
    (dimension : P.degreeBound = 1) (size : 13 ≤ Fintype.card F) :
    P.toBlockCode.worstBadCount 5 = 10 :=
  le_antisymm (P.worstBadCount_five_le_ten_of_degree_one dimension)
    (P.ten_le_worstBadCount_five_of_card dimension size)

/-- Every three-anchor cover leaves at most seven residual challenges.
A single line attains seven for every choice of its three anchors. -/
theorem anchoredHitCocycles_five_sharp [DecidableEq F] (P : Parameters F (Fin 8))
    (dimension : P.degreeBound = 1) (size : 13 ≤ Fintype.card F) :
    (∀ L A, A ⊆ P.toBlockCode.badChallengeSet 5 L → A.card = 3 →
      Module.finrank F (P.toBlockCode.anchoredHitCocycles 5 L A) ≤ 7) ∧
    ∃ L, (P.toBlockCode.badChallengeSet 5 L).card = 10 ∧
      ∀ A ⊆ P.toBlockCode.badChallengeSet 5 L, A.card = 3 →
        Module.finrank F (P.toBlockCode.anchoredHitCocycles 5 L A) = 7 := by
  have ten := P.worstBadCount_five_eq_ten dimension size
  constructor
  · intro L A sub ha
    rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq, Finset.card_sdiff_of_subset sub, ha]
    have bound := P.toBlockCode.badChallengeSet_card_le_worstBadCount 5 L
    omega
  · obtain ⟨L, hL⟩ := P.toBlockCode.exists_badChallengeSet_card_eq_worstBadCount 5
    refine ⟨L, hL.trans ten, fun A sub ha => ?_⟩
    rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq, Finset.card_sdiff_of_subset sub,
      hL, ten, ha]

def eightPointSpectrum (r : ℕ) : ℕ :=
  if r ≤ 3 then r+1 else if r = 4 then 6 else if r = 5 then 10 else 28

/-- Worst counts at all integer radii, for any eight evaluation sites. -/
theorem worstBadCount_eq_eightPointSpectrum (P : Parameters F (Fin 8))
    (dimension : P.degreeBound = 1) (size : 155 ≤ Fintype.card F) (r : ℕ) :
    P.toBlockCode.worstBadCount r = eightPointSpectrum r := by
  have positive : 0 < P.degreeBound := by omega
  by_cases sparse : r ≤ 2
  · simpa [eightPointSpectrum, show r ≤ 3 by omega] using
      P.worstBadCount_eq_succ_of_three_mul_le positive (r := r)
        (by rw [dimension, Fintype.card_fin]; decide) (by rw [dimension, Fintype.card_fin]; omega)
  by_cases three : r = 3
  · subst r
    exact P.worstBadCount_eq_succ_of_triple_union_border positive (by decide)
      (by rw [dimension, Fintype.card_fin]) (by decide)
  by_cases four : r = 4
  · subst r
    exact P.worstBadCount_four_eq_six_of_degree_one dimension
  by_cases five : r = 5
  · subst r
    exact P.worstBadCount_five_eq_ten dimension (by omega)
  simpa [eightPointSpectrum, show ¬ r ≤ 3 by omega, four, five] using
    P.worstBadCount_eq_twentyEight_of_six_le dimension size (r := r) (by omega)

/-- The 128-bit threshold test holds over every field admitting the domain.
Small fields have budget zero, which already fails at count zero. -/
theorem pairMCASecureAt128_iff_eightPointSpectrum (P : Parameters F (Fin 8))
    (dimension : P.degreeBound = 1) (r : ℕ) :
    P.toBlockCode.PairMCASecureAtBits 128 r ↔ eightPointSpectrum r ≤ Fintype.card F / 2^128 := by
  unfold PairMCASecureAtBits
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 2^128)]
  by_cases size : 155 ≤ Fintype.card F
  · rw [P.worstBadCount_eq_eightPointSpectrum dimension size]
  have zero : P.toBlockCode.worstBadCount 0 = 1 :=
    P.worstBadCount_eq_succ_of_three_mul_le (by omega)
      (by rw [dimension, Fintype.card_fin]; decide) (by rw [dimension, Fintype.card_fin]; decide)
  have positive := P.toBlockCode.worstBadCount_mono (Nat.zero_le r)
  rw [zero] at positive
  have budget : Fintype.card F / 2^128 = 0 := Nat.div_eq_of_lt (by omega)
  rw [budget]
  have posSpectrum : 0 < eightPointSpectrum r := by unfold eightPointSpectrum; split_ifs <;> omega
  omega

end ProximityCoding.ReedSolomon.Parameters
