module

public import Proximity.MCA.PolynomialPullback
public import Proximity.MCA.SevenHitLine
public import Proximity.MCA.LengthSixteenOverlap

@[expose] public section

/-! # Seven bad challenges on the sixteen-site half-rate subgroup -/

set_option autoImplicit false

namespace ProximityCoding.MCA.SquarePullback

open BlockCode

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

variable (F : Type*) [Field F] [Algebra (ZMod 17) F]

/-- Squaring an order-sixteen site reduces its exponent modulo eight in
the order-eight evaluations. -/
def exponent (i : Fin 16) : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem site_square (i : Fin 16) :
    LengthSixteenOverlap.site i ^ 2 = Syndrome.Seventeen.site (exponent i) := by
  revert i
  decide

noncomputable def cover :
    ReedSolomon.PolynomialCover (LengthSixteenOverlap.parametersOver F) (SevenHitLine.parameters F) 2 where
  project := exponent
  polynomial := Polynomial.X ^ 2
  degree_le := by simp
  eval_site j := by
    simpa [LengthSixteenOverlap.parametersOver, SevenHitLine.parameters] using
      congrArg (algebraMap (ZMod 17) F) (site_square j)
  fiber_card a := by revert a; decide
  degreeBound_eq := rfl
  positive := by decide

/-- The received words are constant on the pairs of opposite evaluation sites. -/
noncomputable def line : AffineLine (Fin 16) F := (cover F).line (SevenHitLine.line F)

variable [Fintype F]

theorem seven_challenges_bad (j : Fin 7) :
    SevenHitLine.challenge F j ∈ (LengthSixteenOverlap.parametersOver F).toBlockCode.badChallengeSet
      4 (line F) :=
  (cover F).badChallengeSet_subset (by decide : 0 < 4) (by decide : 4 ≤ 8) 2 _
    (SevenHitLine.challenge_mem_bad F j)

theorem seven_le_badCount :
    7 ≤ ((LengthSixteenOverlap.parametersOver F).toBlockCode.badChallengeSet 4 (line F)).card :=
  (SevenHitLine.seven_le_badCount F).trans (Finset.card_le_card
    ((cover F).badChallengeSet_subset (by decide : 0 < 4) (by decide : 4 ≤ 8) 2 _))

theorem seven_le_worstBadCount :
    7 ≤ (LengthSixteenOverlap.parametersOver F).toBlockCode.worstBadCount 4 :=
  (seven_le_badCount F).trans
    ((LengthSixteenOverlap.parametersOver F).toBlockCode.badChallengeSet_card_le_worstBadCount 4 _)

end ProximityCoding.MCA.SquarePullback
