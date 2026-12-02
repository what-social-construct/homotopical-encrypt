module

public import Proximity.Capacity.SixteenCosetList
public import Proximity.MCA.LocalObstructions
public import Proximity.MCA.PoleWitness
public import Proximity.MCA.PrefixFamily
public import Proximity.MCA.SparsePencil

@[expose] public section

/-! # The remaining intermediate MCA shell in the order-sixteen subgroup tower -/

set_option autoImplicit false

namespace ProximityCoding.MCA.SixteenExtensionBudget

open BlockCode

/-- Every half-rate sixteen-site domain has at most 69 bad marks at four
errors, by local-test multiplicity. -/
theorem four_le_sixtyNine {F : Type*} [Field F] [Fintype F]
    (P : ReedSolomon.Parameters F (Fin 16)) (degree : P.degreeBound = 8) :
    P.toBlockCode.worstBadCount 4 ≤ 69 := by
  classical
  apply (P.toBlockCode.worstBadCount_le_iff 4 69).mpr
  intro L
  have bound := P.badChallengeSet_card_le_choose_div (by omega) 4
    (by rw [degree, Fintype.card_fin]; decide) L
  rw [degree, Fintype.card_fin] at bound
  exact bound.trans (by decide)

/-- In extension degrees up to 31 the field budget is zero, and from
extension degree 35 it covers the entire certificate set on every domain. -/
theorem outer_degrees {F : Type*} [Field F] [Fintype F]
    (P : ReedSolomon.Parameters F (Fin 16)) (degree : P.degreeBound = 8)
    {e : ℕ} (fieldSize : Fintype.card F = 17 ^ e) (r : ℕ) :
    (e ≤ 31 → ¬ P.toBlockCode.PairMCASecureAtBits 128 r) ∧
    (35 ≤ e → P.toBlockCode.PairMCASecureAtBits 128 r) := by
  classical
  constructor
  · intro small safe
    have zero := P.worstBadCount_eq_succ_of_three_mul_le (by omega) (r := 0)
      (by rw [degree, Fintype.card_fin]; decide) (by rw [degree, Fintype.card_fin]; decide)
    have monotone := P.toBlockCode.worstBadCount_mono (Nat.zero_le r)
    rw [zero] at monotone
    have necessary : 2 ^ 128 * 1 ≤ Fintype.card F :=
      (Nat.mul_le_mul_left _ monotone).trans safe
    have fieldBound : 17 ^ e ≤ 17 ^ 31 := Nat.pow_le_pow_right (by decide) small
    rw [fieldSize] at necessary
    exact (by decide : ¬ (2 ^ 128 * 1 ≤ 17 ^ 31)) (necessary.trans fieldBound)
  · intro large
    apply P.pairMCASecureAtBits_of_choose_succ_budget (by omega)
      (by rw [degree, Fintype.card_fin]; decide)
    rw [fieldSize, degree, Fintype.card_fin]
    exact (by decide : 2 ^ 128 * (16 : ℕ).choose (8+1) ≤ 17 ^ 35).trans
      (Nat.pow_le_pow_right (by decide) large)

open scoped Classical
open Capacity.SixteenCosetList

noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Among 8008 ten-site subsets one sum class contains at least 472.
One pole separates those agreement polynomials on a common line. -/
theorem exists_472_six : ∃ L : AffineLine (Fin 16) RSField,
    472 ≤ (parameters.toBlockCode.badChallengeSet 6 L).card := by
  classical
  obtain ⟨received, polys, sets, distinct, witnesses⟩ := parameters.exists_prefixFamily
    LengthSixteenOverlap.site (fun _ => rfl) (a := 10) (t := 472) (by decide)
    (by rw [ZMod.card, Fintype.card_fin]; decide)
  have degree (a : Fin 472) : (polys a).natDegree ≤ parameters.degreeBound := (witnesses a).2.1
  have large (a : Fin 472) : LargeAgreementSet 6 (sets a) := by
    simp [LargeAgreementSet, (witnesses a).1]
  have more (a : Fin 472) : parameters.degreeBound < (sets a).card := by
    rw [(witnesses a).1]; decide
  have few : Fintype.card (Fin 16) + parameters.degreeBound * (Fintype.card (Fin 472)).choose 2 <
      Fintype.card RSField := by
    rw [card_RSField, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right]
    decide
  simpa only [Fintype.card_fin] using parameters.exists_badChallengeSet_card_ge_of_pole_family
    (by decide) 6 received polys distinct degree sets large more (fun a => (witnesses a).2.2) few

/-- Over the degree-33 extension the first unsafe pair-MCA count is five
or six. Only the predicate at count five remains to distinguish them. -/
theorem degree33_first_unsafe : parameters.toBlockCode.pairMCAFirstUnsafe 128 = 5 ∨
    parameters.toBlockCode.pairMCAFirstUnsafe 128 = 6 := by
  classical
  have safeFour : parameters.toBlockCode.PairMCASecureAtBits 128 4 := by
    unfold PairMCASecureAtBits
    apply (Nat.mul_le_mul_left _ (four_le_sixtyNine parameters rfl)).trans
    rw [card_RSField]; decide
  have unsafeSix : ¬ parameters.toBlockCode.PairMCASecureAtBits 128 6 := by
    obtain ⟨L, many⟩ := exists_472_six
    intro safe
    have enough := (Nat.mul_le_mul_left (2^128) many).trans
      (parameters.toBlockCode.scaled_badChallengeSet_card_le_of_pairMCASecureAtBits safe L)
    rw [card_RSField] at enough
    exact (by decide : ¬ (2^128 * 472 ≤ 17^33)) enough
  by_cases safeFive : parameters.toBlockCode.PairMCASecureAtBits 128 5
  · exact Or.inr (parameters.toBlockCode.pairMCAExactGridCertificate
      (by decide : 5 < Fintype.card (Fin 16)) safeFive unsafeSix).firstUnsafe_eq
  · exact Or.inl (parameters.toBlockCode.pairMCAExactGridCertificate
      (by decide : 4 < Fintype.card (Fin 16)) safeFour safeFive).firstUnsafe_eq

end

end ProximityCoding.MCA.SixteenExtensionBudget
