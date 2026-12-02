module

public import Proximity.MCA.CertificateBudget
public import Proximity.MCA.RealThreshold

@[expose] public section

/-! # The pair-MCA threshold for any sixteen-site half-rate domain at order 17^34 -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F : Type*} [Field F] [Fintype F]

/-- At six errors the local-test upper bound is 1271, within the budget
of 2011. At seven errors the full certificate count is 11440. The choice
of the sixteen evaluation sites is arbitrary. -/
theorem sixteen_halfRate_17pow34_pairMCA_grid (P : Parameters F (Fin 16))
    (halfRate : P.degreeBound = 8) (fieldSize : Fintype.card F = 17 ^ 34) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 16))
      (P.toBlockCode.PairMCASecureAtBits 128) 6 := by
  classical
  apply P.pairMCA_certificate_adjacent (by omega)
  · rw [halfRate, Fintype.card_fin]
  · decide
  · rw [fieldSize]; decide
  · rw [fieldSize, halfRate, Fintype.card_fin]; decide
  · rw [fieldSize, halfRate, Fintype.card_fin]; decide

/-- The cutoff is strict at relative radius 7/16. -/
theorem sixteen_halfRate_17pow34_pairMCA_relative (P : Parameters F (Fin 16))
    (halfRate : P.degreeBound = 8) (fieldSize : Fintype.card F = 17 ^ 34) :
    P.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((7 : ℝ) / 16) := by
  have grid := P.sixteen_halfRate_17pow34_pairMCA_grid halfRate fieldSize
  simpa [relativeRadius] using P.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide : 0 < Fintype.card (Fin 16)) grid.good grid.next_unsafe

end ProximityCoding.ReedSolomon.Parameters
