module

public import Proximity.MCA.Syndrome.Sixteen.NormalizeLocators

@[expose] public section

/-! # Exact 128-bit MCA threshold for the length-sixteen subgroup -/

set_option autoImplicit false

namespace ProximityCoding.MCA.Syndrome.Sixteen

open BlockCode LocatorCensus

/-- The normalized coefficient census excludes any collinear family of five
disjoint triple locators in the challenge field. -/
theorem no_five_collinear_locators (E : Fin 5 → Finset (Fin 16))
    (disjoint : Pairwise (fun i j => Disjoint (E i) (E j)))
    (size : ∀ i, (E i).card = 3) (c : Fin 5 → RSField)
    (line : ∀ i, parameters.capacityVanishingPolynomial (E i) -
      parameters.capacityVanishingPolynomial (E 0) = c i •
        (parameters.capacityVanishingPolynomial (E 1) - parameters.capacityVanishingPolynomial (E 0))) :
    False := by
  classical
  obtain ⟨shift, anchor, triples, firstSite, normalized⟩ := exists_normalized_triples E disjoint size
  let pick (j : Fin 4) := anchor.succAbove j
  have pickInjective : Function.Injective pick := Fin.succAbove_right_injective
  have pickDifferent (j : Fin 4) : pick j ≠ anchor := anchor.succAbove_ne j
  have nonemptySupport (i : Fin 5) : (E i).Nonempty := Finset.card_pos.mp (by rw [size i]; decide)
  have supportsDistinct : Function.Injective E := by
    intro i j same
    by_contra different
    obtain ⟨x, member⟩ := nonemptySupport i
    exact Finset.disjoint_left.mp (disjoint different) member (same ▸ member)
  have triplesDistinct : Function.Injective triples := by
    intro i j same
    apply supportsDistinct
    have sameImage := congrArg support same
    rw [(normalized i).2.2, (normalized j).2.2] at sameImage
    exact Finset.image_injective (rotate_injective shift) sameImage
  let g (i : Fin 5) := parameters.capacityVanishingPolynomial (E i)
  change ∀ i, g i - g 0 = c i • (g 1 - g 0) at line
  have locatorsDistinct : Function.Injective g := by
    intro i j same
    apply supportsDistinct
    ext x
    rw [← parameters.eval_capacityVanishingPolynomial_eq_zero_iff (E i) x,
      ← parameters.eval_capacityVanishingPolynomial_eq_zero_iff (E j) x]
    change (g i).eval _ = 0 ↔ (g j).eval _ = 0
    rw [same]
  have scalarsDistinct : Function.Injective c := by
    intro i j same
    apply locatorsDistinct
    have differences : g i - g 0 = g j - g 0 := by rw [line i, line j, same]
    exact sub_left_inj.mp differences
  have rebase (i : Fin 5) : g i - g anchor = (c i - c anchor) • (g 1 - g 0) := by
    calc
      g i - g anchor = (g i - g 0) - (g anchor - g 0) := by abel
      _ = (c i - c anchor) • (g 1 - g 0) := by rw [line i, line anchor, sub_smul]
  apply no_four_equal_directions (normalized anchor).1 firstSite (triples ∘ pick)
    (triplesDistinct.comp pickInjective) (fun i => (normalized (pick i)).1)
    (fun i => (normalized (pick i)).2.1)
  · intro j
    change Disjoint (support (triples anchor)) (support (triples (pick j)))
    rw [(normalized anchor).2.2, (normalized (pick j)).2.2]
    exact (Finset.disjoint_image (rotate_injective shift)).mpr (disjoint (pickDifferent j).symm)
  · intro j
    change direction (triples anchor) (triples (pick j)) = direction (triples anchor) (triples (pick 0))
    have denominator : c (pick 0) - c anchor ≠ 0 :=
      sub_ne_zero.mpr (scalarsDistinct.ne (pickDifferent 0))
    have numerator : c (pick j) - c anchor ≠ 0 :=
      sub_ne_zero.mpr (scalarsDistinct.ne (pickDifferent j))
    let scalar := (c (pick j) - c anchor) / (c (pick 0) - c anchor)
    have scalarNonzero : scalar ≠ 0 := div_ne_zero numerator denominator
    have difference : g (pick j) - g anchor = scalar • (g (pick 0) - g anchor) := by
      rw [rebase (pick j), rebase (pick 0), smul_smul, div_mul_cancel₀ _ denominator]
    exact direction_eq_of_shifted_locators (normalized anchor).1 (normalized (pick j)).1
      (normalized (pick 0)).1 (normalized anchor).2.2 (normalized (pick j)).2.2
      (normalized (pick 0)).2.2 scalarNonzero difference

theorem worstBadCount_three : parameters.toBlockCode.worstBadCount 3 = 4 := by
  apply le_antisymm (worstBadCount_three_le_of_no_five_locators no_five_collinear_locators)
  obtain ⟨L, lower⟩ := parameters.exists_badChallengeSet_card_ge_of_le_succ
    (r := 3) (t := 4) (by decide) (by decide) (by decide) (by rw [card_RSField]; decide)
  exact lower.trans (parameters.toBlockCode.badChallengeSet_card_le_worstBadCount 3 L)

theorem pairMCA_exact_128_bit_threshold :
    parameters.toBlockCode.pairMCAGreatestSafe 128 = (3 : WithBot ℕ) ∧
      parameters.toBlockCode.pairMCAFirstUnsafe 128 = (4 : WithTop ℕ) :=
  pairMCA_threshold_of_no_fifth worstBadCount_three.le

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((4 : ℝ) / 16) :=
  pairMCA_safeRelativeRadii_of_no_fifth worstBadCount_three.le

end ProximityCoding.MCA.Syndrome.Sixteen
