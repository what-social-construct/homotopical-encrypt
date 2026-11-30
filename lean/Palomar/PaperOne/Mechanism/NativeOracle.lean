module

public import HCP.CoupledRecoverySeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HomotopicalEncryption.Palomar.PaperOne.NativeOracle

open Sheaf HCPCoupledFamily
open Protocol.Transfer.PathSignature
open NativeSignSampler NativeCommittedRandomOracle
open Protocol.Storage.OperatorCommitment.RandomOracle (realProbability)
open OracleComp
open scoped ENNReal

/-- A decoder that recovers with certainty in the canonical V2 empty-cache game
must spend at least the indicated number of public byte queries. The decoder
may depend on the same fixed ideal CVP solver as the basis-aware decoder. -/
theorem certainty_requires_byte_queries {rows cols q : ℕ}
    (O : CVP.Oracle (Index (Fin rows) (Fin cols)) (Fin cols)) (correct : CVP.OracleCorrect O)
    (decoder : CVP.Oracle (Index (Fin rows) (Fin cols)) (Fin cols) → Decoder cols (Bits cols))
    (bounded : ∀ view, IsQueryBoundP (decoder O view) publicOnly q)
    (base : NativeRelation.Witness rows cols) (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (positive : 0 < d)
    (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
    (certain : realProbability (game (decoder O) base A d a) (fun p => p.2 = p.1) = 1) :
    (1 - 1 / (2 : ℝ)^cols) * 2^256 - 2 ≤ (q : ℝ) := by
  have h := (HCP.CoupledRecoverySeparation.recovery_comparison O correct decoder bounded
    base A d a positive orthogonal).2
  rw [certain] at h
  have value := (ENNReal.toReal_mono (by finiteness) h).trans ENNReal.toReal_add_le
  simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_pow] at value
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] at value
  have scale : (256 : ℝ)^32 = 2^256 := by norm_num
  rw [scale] at value
  have h' : (1 - 1 / (2 : ℝ)^cols) ≤ ((q : ℝ) + 2) / 2^256 := by
    simp only [div_eq_mul_inv] at value ⊢
    linarith only [value]
  linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 2^256)).mp h']

end HomotopicalEncryption.Palomar.PaperOne.NativeOracle
