module

public import Proximity.MCA.TripleUnionWitnesses
public import Proximity.MCA.TripleUnionPacking
public import Proximity.MCA.CancellationWitness
public import Proximity.MCA.SpectrumCertificate

@[expose] public section

/-! # The MCA bound at the shell `3r = n - k + 2` -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- When a line has more than `r+1` bad challenges at this shell, their
supports must occupy at least `(2r - 1)/2` sites per challenge. -/
theorem worstBadCount_le_max_of_triple_union_border
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2) :
    P.toBlockCode.worstBadCount r ≤ max (r + 1) (2 * Fintype.card ι / (2 * r - 1)) := by
  classical
  apply (P.toBlockCode.worstBadCount_le_iff r _).mpr
  intro L
  let t := (P.toBlockCode.badChallengeSet r L).card
  by_cases exceeds : r + 1 < t
  · obtain ⟨E, sizes, pairs, triples⟩ := P.exists_triple_union_witnesses
      degreePositive rAtLeastThree border L exceeds (le_refl t)
    have occupied := two_mul_card_ge_of_pair_triple_unions E rAtLeastThree
      (by omega : 3 ≤ t) sizes pairs triples
    have count : t ≤ 2 * Fintype.card ι / (2 * r - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r - 1)).mpr
      (by simpa only [Nat.mul_comm] using occupied)
    exact count.trans (le_max_right _ _)
  · exact (le_of_not_gt exceeds).trans (le_max_left _ _)

/-- When the packing bound is at most `r+1`, the cancellation line
attains the exact worst bad count. -/
theorem worstBadCount_eq_succ_of_triple_union_border
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2)
    (packing : 2 * Fintype.card ι / (2 * r - 1) ≤ r + 1) :
    P.toBlockCode.worstBadCount r = r + 1 := by
  apply le_antisymm
  · simpa only [max_eq_left packing] using
      P.worstBadCount_le_max_of_triple_union_border degreePositive rAtLeastThree border
  · have domainCard := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
    obtain ⟨L, witness⟩ := P.exists_badChallengeSet_card_ge_of_le_succ
      degreePositive (r := r) (t := r + 1) le_rfl (by omega) (by omega)
    exact witness.trans (P.toBlockCode.badChallengeSet_card_le_worstBadCount r L)

/-- The triple-union bound divided by the field size bounds the same-set
pair-MCA error at the normalized shell radius. -/
theorem pairMCAErrorBoundAt_of_triple_union_border
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2) :
    P.toBlockCode.PairMCAErrorBoundAt (relativeRadius (ι := ι) r)
      ((↑(max (r + 1) (2 * Fintype.card ι / (2 * r - 1))) : ℝ) / Fintype.card F) := by
  apply (P.toBlockCode.pairMCAErrorBoundAt_relativeRadius_iff (by omega) _).mpr
  intro L
  have count := (P.toBlockCode.badChallengeSet_card_le_worstBadCount r L).trans
    (P.worstBadCount_le_max_of_triple_union_border degreePositive rAtLeastThree border)
  unfold BlockCode.challengeFraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (Nat.cast_nonneg _)

/-- A field large enough for the triple-union bound meets the requested
pair-MCA error budget at the shell. -/
theorem pairMCAErrorBoundAt_of_triple_union_budget
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r bits : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2)
    (budget : 2 ^ bits * max (r + 1) (2 * Fintype.card ι / (2 * r - 1)) ≤ Fintype.card F) :
    P.toBlockCode.PairMCAErrorBoundAt (relativeRadius (ι := ι) r)
      ((1 : ℝ) / (2 ^ bits : ℝ)) := by
  apply (P.toBlockCode.pairMCAErrorBoundAt_relativeRadius_invPow_iff_secureAtBits
    (by omega)).mpr
  exact (Nat.mul_le_mul_left (2 ^ bits)
    (P.worstBadCount_le_max_of_triple_union_border degreePositive rAtLeastThree border)).trans
    budget

/-- At field budget `r+1`, the triple-union upper bound and the next-radius
cancellation line certify both endpoints of the pair-MCA threshold. -/
theorem pairMCAExactGridCertificate_of_triple_union_budget
    (P : Parameters F ι) (degreePositive : 0 < P.degreeBound) {r bits : ℕ}
    (rAtLeastThree : 3 ≤ r) (border : P.degreeBound + 3 * r = Fintype.card ι + 2)
    (packing : 2 * Fintype.card ι < (r + 2) * (2 * r - 1))
    (budget : Fintype.card F / 2 ^ bits = r + 1) :
    FiniteThreshold.ExactGridCertificate (Fintype.card ι)
      (P.toBlockCode.PairMCASecureAtBits bits) r := by
  have packingBound : 2 * Fintype.card ι / (2 * r - 1) ≤ r + 1 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * r - 1)).mpr packing)
  have count := P.worstBadCount_eq_succ_of_triple_union_border degreePositive
    rAtLeastThree border packingBound
  have powerPositive : 0 < (2 : ℕ) ^ bits := by positivity
  have fits : 2 ^ bits * (r + 1) ≤ Fintype.card F := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le powerPositive).mp budget.ge
  have exceeds : Fintype.card F < 2 ^ bits * (r + 2) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul powerPositive).mp (by rw [budget]; omega)
  have domainCard := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
  obtain ⟨L, witness⟩ := P.exists_badChallengeSet_card_ge_of_le_succ
    degreePositive (r := r + 1) (t := r + 2) le_rfl (by omega) (by omega)
  exact P.toBlockCode.pairMCAExactGridCertificate_of_countBound_and_badLine
    (by omega) ((P.toBlockCode.worstBadCount_le_iff r _).mp count.le) fits L
    (exceeds.trans_le (Nat.mul_le_mul_left _ witness))

end ProximityCoding.ReedSolomon.Parameters
