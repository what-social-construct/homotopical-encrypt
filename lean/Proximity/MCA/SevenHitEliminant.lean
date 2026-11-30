module

public import Proximity.MCA.AnchoredEliminant
public import Proximity.MCA.SevenHitChecks
public import Proximity.MCA.SquareReflection

@[expose] public section

/-! # The residual image polynomial of the lifted seven-hit line -/

set_option autoImplicit false

namespace ProximityCoding.MCA.SquarePullback

open Polynomial

local notation "K" => ZMod 17

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

def anchorMarks : Finset K := {0, 1, 2}
def residualMarks : Finset K := {6, 11, 14, 16}

variable (F : Type*) [Field F] [Fintype F] [Algebra K F] [DecidableEq F]

/-- Fix the three base-field challenges 0, 1 and 2 in the extension. -/
def anchors : Finset F := anchorMarks.image (algebraMap K F)

theorem residual_four :
    (LengthSixteenOverlap.parametersOver F).toBlockCode.anchoredResidualHitCover
      4 (line F) (anchors F) = residualMarks.image (algebraMap K F) := by
  rw [BlockCode.anchoredResidualHitCover_eq, badChallengeSet_four_eq_two,
    SevenHitLine.badChallengeSet_two_eq]
  have marks : Finset.univ.image (SevenHitLine.challenge F) =
      (Finset.univ.image SevenHitLine.mark).image (algebraMap K F) := by
    rw [Finset.image_image]
    rfl
  rw [marks, anchors, ← Finset.image_sdiff _ _ (algebraMap K F).injective]
  exact congrArg (fun s : Finset K => s.image (algebraMap K F))
    (show Finset.univ.image SevenHitLine.mark \ anchorMarks = residualMarks by decide)

/-- The complete fixed-line eliminant splits into four distinct linear
factors, with roots 6, 11, 14 and 16 in the base field. -/
theorem anchoredEliminant_eq_quartic :
    (LengthSixteenOverlap.parametersOver F).toBlockCode.anchoredEliminant
      4 (line F) (anchors F) =
      (X - C (6 : F)) * (X - C 11) * (X - C 14) * (X - C 16) := by
  rw [BlockCode.anchoredEliminant, residual_four, Finset.prod_image]
  · have h₁ : (6 : K) ∉ ({11, 14, 16} : Finset K) := by decide
    have h₂ : (11 : K) ∉ ({14, 16} : Finset K) := by decide
    have h₃ : (14 : K) ∉ ({16} : Finset K) := by decide
    simp only [residualMarks, Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_insert h₃,
      Finset.prod_singleton, map_ofNat, mul_assoc]
  · exact fun _ _ _ _ eq => (algebraMap K F).injective eq

theorem anchoredHitCocycles_finrank_eq_four :
    Module.finrank F ((LengthSixteenOverlap.parametersOver F).toBlockCode.anchoredHitCocycles
      4 (line F) (anchors F)) = 4 := by
  rw [BlockCode.finrank_anchoredHitCocycles, residual_four,
    Finset.card_image_of_injective _ (algebraMap K F).injective]
  decide

end ProximityCoding.MCA.SquarePullback
