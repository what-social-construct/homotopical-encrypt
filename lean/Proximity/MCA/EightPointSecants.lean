module

public import Proximity.MCA.EightPointLight
public import Proximity.MCA.EightPointHeavy

@[expose] public section

/-! # A six-challenge upper bound for a length-eight repetition code -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode

variable {F : Type*} [Field F] [Fintype F]

/-- A bad repetition-code challenge selects a constant-value secant.
The secant contains each whole fiber of the received pair, and distinct
challenges share at most one distinct pair value. -/
theorem exists_rich_secants_of_bad {κ : Type*} (P : Parameters F (Fin 8))
    (hk : P.degreeBound = 1) (L : AffineLine (Fin 8) F) {r : ℕ} (hr : r < 8)
    (γ : κ → F) (γ_inj : Function.Injective γ)
    (badLabels : ∀ i, γ i ∈ P.toBlockCode.badChallengeSet r L) :
    ∃ E : κ → Finset (Fin 8),
      (∀ i, 8-r ≤ (E i).card) ∧
      (∀ i, ∃ x ∈ E i, ∃ y ∈ E i, pairWord L x ≠ pairWord L y) ∧
      (∀ i x y, x ∈ E i → pairWord L x = pairWord L y → y ∈ E i) ∧
      (∀ {i j : κ}, i ≠ j → ∀ {x y}, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j →
        pairWord L x = pairWord L y) := by
  classical
  have witness (i : κ) := (P.toBlockCode.mem_badChallengeSet r L (γ i)).mp (badLabels i)
  choose S big bad using witness
  have constant (i : κ) : ∃ a : F, ∀ x ∈ S i, L.point (γ i) x = a := by
    obtain ⟨c, ⟨p, deg, eval⟩, agrees⟩ := (bad i).1
    rw [hk] at deg
    refine ⟨p.coeff 0, fun x hx => (agrees x hx).trans ?_⟩
    calc
      c x = p.eval (P.domain.point x) := eval x
      _ = p.coeff 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp deg)]
        simp
  choose value atValue using constant
  let E (i : κ) := Finset.univ.filter fun x => L.point (γ i) x = value i
  let color := pairWord L
  have membership (i : κ) (x : Fin 8) : x ∈ E i ↔ L.point (γ i) x = value i := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
  have subset (i : κ) : S i ⊆ E i := fun x hx => (membership i x).mpr (atValue i x hx)
  have large (i : κ) : 8 - r ≤ (E i).card := by
    have size := big i
    unfold LargeAgreementSet at size
    simp only [Fintype.card_fin] at size
    exact (show 8 - r ≤ (S i).card by omega).trans (Finset.card_le_card (subset i))
  have saturated (i : κ) (x y : Fin 8) (hx : x ∈ E i) (same : color x = color y) :
      y ∈ E i := by
    have base : L.base x = L.base y := by simpa [color] using congrFun same 0
    have direction : L.direction x = L.direction y := by simpa [color] using congrFun same 1
    apply (membership i y).mpr
    simpa only [AffineLine.point_apply, ← base, ← direction] using (membership i x).mp hx
  have multiple (i : κ) : ∃ x ∈ E i, ∃ y ∈ E i, color x ≠ color y := by
    by_contra! mono
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 8 - r) (large i))
    apply (bad i).2
    refine ⟨fun _ => color x, fun j => ⟨Polynomial.C (color x j), ?_, by simp⟩, ?_⟩
    · simp [hk]
    · exact fun y hy => mono y (subset i hy) x hx
  have unique {i j : κ} (different : i ≠ j) {x y : Fin 8}
      (xi : x ∈ E i) (yi : y ∈ E i) (xj : x ∈ E j) (yj : y ∈ E j) :
      color x = color y := by
    have atI := ((membership i x).mp xi).trans ((membership i y).mp yi).symm
    have atJ := ((membership j x).mp xj).trans ((membership j y).mp yj).symm
    simp only [AffineLine.point_apply] at atI atJ
    have vanish : (γ i - γ j) * (L.direction x - L.direction y) = 0 := by
      linear_combination atI - atJ
    have direction := sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left
      (sub_ne_zero.mpr (γ_inj.ne different)))
    rw [direction] at atI
    have base := add_right_cancel atI
    funext c
    fin_cases c
    · exact base
    · exact direction
  exact ⟨E, large, multiple, saturated, @unique⟩

/-- On a length-eight RS code of dimension one, a bad challenge at radius
four selects at least four coordinates with the same scalar evaluation and
at least two different base-direction pairs. Different challenges cannot
share two different pairs. The two multiplicity bounds exclude seven such
challenges over every challenge field and every evaluation domain. -/
theorem badChallengeSet_four_le_six_of_degree_one (P : Parameters F (Fin 8))
    (hk : P.degreeBound = 1) (L : AffineLine (Fin 8) F) :
    (P.toBlockCode.badChallengeSet 4 L).card ≤ 6 := by
  classical
  by_contra! overBudget
  let B := P.toBlockCode.badChallengeSet 4 L
  have enough : Fintype.card (Fin 7) ≤ Fintype.card ↥B := by
    simp only [Fintype.card_fin, Fintype.card_coe, B]
    omega
  obtain ⟨labels⟩ := Function.Embedding.nonempty_of_card_le enough
  let γ (i : Fin 7) : F := (labels i).val
  have γ_inj : Function.Injective γ := Subtype.val_injective.comp labels.injective
  obtain ⟨E, large, multiple, saturated, unique⟩ :=
    P.exists_rich_secants_of_bad hk L (r := 4) (by decide) γ γ_inj (fun i => (labels i).property)
  let color := pairWord L
  by_cases light : ∀ a, (Finset.univ.filter fun x => color x = a).card ≤ 2
  · exact MCA.eightPoint_light_impossible color E large @unique light
  · push Not at light
    obtain ⟨a, heavy⟩ := light
    exact MCA.eightPoint_heavy_impossible color E large multiple saturated @unique a heavy

end ProximityCoding.ReedSolomon.Parameters
