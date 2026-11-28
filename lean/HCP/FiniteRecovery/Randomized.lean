module

public import HCP.FiniteRecovery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Exact recovery with independent decoder randomness

A random tape determines a function of the disclosed view. Its law is
independent of the uniform hidden input, so the recovery probability is
the integral of the uniform-input success rates of these functions.
-/

set_option autoImplicit false

open MeasureTheory

namespace HomotopicalEncryption.HCP.FiniteRecovery

/-- The deterministic optimum is the greatest success probability over
decoders using an independent random tape with arbitrary probability law. -/
theorem randomized_optimal_probability
    {Hidden View Target Tape : Type*} [Fintype Hidden] [Nonempty Hidden]
    [MeasurableSpace Tape] (coins : Measure Tape) [IsProbabilityMeasure coins]
    (view : Hidden → View) (target : Hidden → Target) :
    IsGreatest
      {p : ℝ | ∃ decode : Tape → View → Target,
        Integrable (fun r => successProbability view target (decode r)) coins ∧
        (∫ r, successProbability view target (decode r) ∂coins) = p}
      (optimalProbability view target) := by
  constructor
  · obtain ⟨best, attains⟩ := exists_successProbability_eq_optimalProbability view target
    exact ⟨fun _ => best, integrable_const _, by simp [attains]⟩
  · rintro p ⟨decode, integrable, rfl⟩
    calc
      (∫ r, successProbability view target (decode r) ∂coins) ≤
          ∫ _ : Tape, optimalProbability view target ∂coins :=
        integral_mono integrable (integrable_const _) fun r =>
          successProbability_le_optimalProbability view target (decode r)
      _ = optimalProbability view target := by simp

end HomotopicalEncryption.HCP.FiniteRecovery
