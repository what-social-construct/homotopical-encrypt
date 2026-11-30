module

public import Proximity.MCA.SevenHitLine

@[expose] public section

/-! # All rational marks of the seven-hit line over extensions of the base field -/

set_option autoImplicit false

namespace ProximityCoding.MCA.SevenHitLine

open BlockCode
open Syndrome.Seventeen (site)

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

/-- Two parity checks that omit sites u and v. Multiplying by the
two-site locator leaves the Fourier exponents of any cubic in 1,…,7. -/
private def weight (u v : Fin 8) (h : Fin 2) (i : Fin 8) : K :=
  site i ^ (h.val + 1) * (site i - site u) * (site i - site v)

private def row (u v : Fin 8) (h : Fin 2) (w : Fin 8 → K) : K :=
  ∑ i, weight u v h i * w i

private def linearCoefficient (u v : Fin 8) (h : Fin 2) (s : Fin 4 → K) : K :=
  s ⟨h.val + 2, by omega⟩ - (site u + site v) * s ⟨h.val + 1, by omega⟩
    + site u * site v * s ⟨h.val, by omega⟩

private def bRow (u v : Fin 8) (h : Fin 2) : K := linearCoefficient u v h ![1, 0, 15, 11]
private def vRow (u v : Fin 8) (h : Fin 2) : K := linearCoefficient u v h ![0, 1, 7, 1]

private theorem checked_rows : ∀ u v h, row u v h base = bRow u v h ∧
    row u v h direction = vRow u v h := by decide +kernel

private theorem cubic_moments : ∀ (u v : Fin 8) (h : Fin 2) (j : Fin 4),
    row u v h (fun i => site i ^ j.val) = 0 := by decide +kernel

private def pivot (u v : Fin 8) : Fin 2 := if vRow u v 0 = 0 then 1 else 0

private def candidate (u v : Fin 8) : K :=
  -bRow u v (pivot u v) / vRow u v (pivot u v)

private theorem check_omitted_pairs : ∀ u v, u ≠ v →
    vRow u v (pivot u v) ≠ 0 ∧
    ((∀ h, bRow u v h + candidate u v * vRow u v h = 0) →
      ∃ j, candidate u v = mark j) := by decide +kernel

variable (F : Type*) [Field F] [Algebra K F]

private theorem row_codeword (u v : Fin 8) (h : Fin 2) {w : Fin 8 → F}
    (valid : (parameters F).Codeword w) :
    ∑ i, algebraMap K F (weight u v h i) * w i = 0 := by
  obtain ⟨p, deg, eval⟩ := valid
  have coords (i : Fin 8) : w i = ∑ j : Fin 4, p.coeff j.val * (algebraMap K F (site i)) ^ j.val := by
    rw [eval i, Polynomial.eval_eq_sum_range' (n := 4) deg, ← Fin.sum_univ_eq_sum_range]
    rfl
  have moment (j : Fin 4) : ∑ i, algebraMap K F (weight u v h i) *
      (algebraMap K F (site i)) ^ j.val = 0 := by
    simpa only [row, map_sum, map_mul, map_pow, map_zero] using
      congrArg (algebraMap K F) (cubic_moments u v h j)
  simp_rw [coords, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [mul_left_comm _ (p.coeff j.val), ← Finset.mul_sum, moment, mul_zero]

/-- A scalar cubic matching the received line on six sites forces its
challenge to be one of the seven base-field values, even over an extension. -/
theorem exists_mark_of_six_site_agreement (γ : F) (S : Finset (Fin 8))
    (six : 6 ≤ S.card) (close : (parameters F).toBlockCode.CloseOnSet ((line F).point γ) S) :
    ∃ j, γ = challenge F j := by
  classical
  obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq six
  have omitted : (Finset.univ \ T).card = 2 := by
    rw [Finset.card_sdiff_of_subset T.subset_univ, size]
    decide
  obtain ⟨u, v, apart, complement⟩ := Finset.card_eq_two.mp omitted
  obtain ⟨w, valid, fits⟩ := close
  have relation (h : Fin 2) : algebraMap K F (bRow u v h) + γ * algebraMap K F (vRow u v h) = 0 := by
    rw [← (checked_rows u v h).1, ← (checked_rows u v h).2]
    simp only [row, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    convert row_codeword F u v h valid using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases mem : i ∈ T
    · have eq := fits i (sub mem)
      change algebraMap K F (base i) + γ * algebraMap K F (direction i) = w i at eq
      rw [← eq, mul_add, mul_left_comm _ γ]
    · have missing : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mem⟩
      rw [complement] at missing
      rcases Finset.mem_insert.mp missing with rfl | hv
      · simp [weight]
      · obtain rfl := Finset.mem_singleton.mp hv
        simp [weight]
  obtain ⟨nonzero, classified⟩ := check_omitted_pairs u v apart
  have forced : γ = algebraMap K F (candidate u v) := by
    rw [candidate, map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap K F)).mpr nonzero)]
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using relation (pivot u v))
  have overBase (h : Fin 2) : bRow u v h + candidate u v * vRow u v h = 0 := by
    apply (algebraMap K F).injective
    simpa only [map_add, map_mul, map_zero, ← forced] using relation h
  obtain ⟨j, eq⟩ := classified overBase
  exact ⟨j, forced.trans (congrArg (algebraMap K F) eq)⟩

theorem badChallengeSet_two_eq [Fintype F] [DecidableEq F] :
    (parameters F).toBlockCode.badChallengeSet 2 (line F) = Finset.univ.image (challenge F) := by
  ext γ
  constructor
  · intro bad
    obtain ⟨S, large, close, _⟩ := ((parameters F).toBlockCode.mem_badChallengeSet _ _ _).mp bad
    have six : 6 ≤ S.card := by
      unfold LargeAgreementSet at large
      rw [Fintype.card_fin] at large
      omega
    obtain ⟨j, rfl⟩ := exists_mark_of_six_site_agreement F γ S six close
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · intro inImage
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp inImage
    exact challenge_mem_bad F j

end ProximityCoding.MCA.SevenHitLine
