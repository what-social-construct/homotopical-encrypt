module

public import Proximity.MCA.CertificateSaturation
public import Proximity.MCA.LocalObstructions

@[expose] public section

/-! # The full-field MCA budget at the last subcapacity shell

To exceed a budget of B challenges, it suffices to separate B+1 certificates.
The number of possible collisions is smaller than the field throughout the
range q ≤ (2^bits)^2 for positive security bits. -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

private theorem budgetPairCount {q D : ℕ} (field : 0 < q) (scale : 1 < D)
    (size : q ≤ D * D) : (q / D + 1).choose 2 < q := by
  let B := q / D
  have within : B * D ≤ q := Nat.div_mul_le_self q D
  have bound : B ≤ D := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < D)
    omega
  change (B + 1).choose 2 < q
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  by_cases zero : B = 0
  · simp [zero]; omega
  · calc
      (B + 1) * B < (2 * D) * B :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero zero)
      _ = 2 * (B * D) := by ac_rfl
      _ ≤ q * 2 := by simpa only [Nat.mul_comm 2 q] using Nat.mul_le_mul_left 2 within

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- At every radius admitting a (k+1)-site agreement, the usual upper bound
is also necessary for bit security in the indicated field-size range. -/
theorem pairMCASecureAtBits_iff_certificate_budget (P : Parameters F ι)
    (positive : 0 < P.degreeBound) (proper : P.degreeBound < Fintype.card ι)
    {bits r : ℕ} (bitsPositive : 0 < bits) (fieldSize : Fintype.card F ≤ 2 ^ (2 * bits))
    (late : Fintype.card ι ≤ P.degreeBound + 1 + r) :
    P.toBlockCode.PairMCASecureAtBits bits r ↔
      (Fintype.card ι).choose (P.degreeBound + 1) ≤ Fintype.card F / 2 ^ bits := by
  have scale : 1 < 2 ^ bits := Nat.one_lt_pow (by omega) (by decide)
  have room := budgetPairCount (Fintype.card_pos (α := F)) scale
    (by simpa only [two_mul bits, pow_add] using fieldSize)
  have integerBudget (x : ℕ) : x ≤ Fintype.card F / 2 ^ bits ↔
      2 ^ bits * x ≤ Fintype.card F := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 ^ bits), Nat.mul_comm x]
  constructor
  · intro safe
    by_contra! excess
    have lower := P.le_worstBadCount_of_certificate_pairs positive proper late
      (Nat.succ_le_of_lt excess) room
    have upper := (integerBudget _).mpr safe
    omega
  · intro budget
    exact P.pairMCASecureAtBits_of_choose_succ_budget positive proper.le bits r
      ((integerBudget _).mp budget)

/-- The preceding shell is safe once its local-test upper bound meets the
budget. If the full certificate count exceeds the budget, these adjacent
counts pin both endpoints. -/
theorem pairMCA_certificate_adjacent (P : Parameters F ι)
    (positive : 0 < P.degreeBound) {bits r : ℕ} (shell : r + P.degreeBound + 2 = Fintype.card ι)
    (bitsPositive : 0 < bits) (fieldSize : Fintype.card F ≤ 2 ^ (2 * bits))
    (safeBudget : (Fintype.card ι).choose (P.degreeBound + 1) / (P.degreeBound + 1) ≤
      Fintype.card F / 2 ^ bits)
    (overBudget : Fintype.card F / 2 ^ bits < (Fintype.card ι).choose (P.degreeBound + 1)) :
    FiniteThreshold.ExactGridCertificate (Fintype.card ι) (P.toBlockCode.PairMCASecureAtBits bits) r := by
  apply P.toBlockCode.pairMCAExactGridCertificate (by omega)
  · apply P.toBlockCode.pairMCASecureAtBits_of_countBound (threshold :=
        (Fintype.card ι).choose (P.degreeBound + 1) / (P.degreeBound + 1))
    · intro L
      have upper := P.badChallengeSet_card_le_choose_div positive r (by omega) L
      simpa only [show Fintype.card ι - r - 1 = P.degreeBound + 1 by omega,
        Nat.choose_succ_self_right] using upper
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by positivity)).mp safeBudget
  · rw [P.pairMCASecureAtBits_iff_certificate_budget positive (by omega)
      bitsPositive fieldSize (by omega)]
    exact Nat.not_le.mpr overBudget

end ProximityCoding.ReedSolomon.Parameters
