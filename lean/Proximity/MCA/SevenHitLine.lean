module

public import Proximity.MCA.Threshold
public import Proximity.MCA.Syndrome.Seventeen.Domain
import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

/-! # A seven-challenge affine line for the eight-site half-rate code -/

set_option autoImplicit false

namespace ProximityCoding.MCA.SevenHitLine

open BlockCode
open scoped BigOperators

abbrev K := ZMod 17

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

variable (F : Type*) [Field F] [Algebra K F]

/-- The order-eight subgroup in characteristic seventeen, in exponent order. -/
def parameters : ReedSolomon.Parameters F (Fin 8) where
  domain := ⟨fun i => algebraMap K F (Syndrome.Seventeen.site i),
    (algebraMap K F).injective.comp Syndrome.Seventeen.site_injective⟩
  degreeBound := 4

def base : Fin 8 → K := ![4, 4, 13, 2, 0, 0, 0, 0]
def direction : Fin 8 → K := ![15, 5, 7, 16, 0, 0, 0, 0]

/-- The two syndromes of this line span the common kernel of the rows
`(2,10,1,0)` and `(6,-1,0,1)` in the base field. -/
def line : AffineLine (Fin 8) F :=
  ⟨fun i => algebraMap K F (base i), fun i => algebraMap K F (direction i)⟩

def mark : Fin 7 → K := ![0, 1, 2, 6, 11, 14, 16]

def challenge (j : Fin 7) : F := algebraMap K F (mark j)

private def omitted : Fin 7 → Finset (Fin 8) :=
  ![{0, 7}, {3, 5}, {1, 2}, {1, 4}, {6, 7}, {2, 4}, {0, 6}]

private def agreement (j : Fin 7) : Finset (Fin 8) := Finset.univ \ omitted j

/-- Coefficients of the matching scalar polynomial in increasing degree. -/
private def scalarCubic : Fin 7 → Fin 4 → K :=
  ![![8, 5, 10, 13], ![14, 12, 4, 6], ![0, 0, 0, 0], ![8, 10, 6, 2],
    ![14, 8, 11, 0], ![7, 13, 1, 6], ![9, 14, 13, 8]]

/-- For each agreement set, interpolate the direction on four sites.
These coefficients also certify its disagreement at a fifth site. -/
private def directionCubic : Fin 7 → Fin 4 → K :=
  ![![16, 8, 14, 5], ![0, 3, 16, 13], ![11, 16, 5, 0], ![8, 3, 1, 3],
    ![6, 12, 15, 16], ![9, 13, 8, 2], ![16, 8, 14, 5]]

private def cubicWord (a : Fin 4 → K) (i : Fin 8) : K :=
  ∑ d : Fin 4, a d * Syndrome.Seventeen.site i ^ d.val

private theorem cubic_codeword (a : Fin 4 → K) :
    (parameters F).Codeword (fun i => algebraMap K F (cubicWord a i)) := by
  classical
  refine ⟨Polynomial.ofFn 4 (fun d => algebraMap K F (a d)),
    Polynomial.ofFn_natDegree_lt (n := 4) (by decide) _, ?_⟩
  intro i
  simp [cubicWord, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, parameters]

private def interpolationSites (j : Fin 7) : Finset (Fin 8) :=
  (agreement j).filter (fun i => direction i = cubicWord (directionCubic j) i)

private theorem scalar_fits : ∀ j, ∀ i ∈ agreement j,
    base i + mark j * direction i = cubicWord (scalarCubic j) i := by decide

private theorem four_and_failure : ∀ j, 4 ≤ (interpolationSites j).card ∧
    ∃ i ∈ agreement j, direction i ≠ cubicWord (directionCubic j) i := by decide

/-- Each of the seven marked scalar words admits a cubic on its six sites,
while the direction fails to agree with any cubic on those sites. -/
private theorem bad_on_agreement (j : Fin 7) :
    (parameters F).toBlockCode.BadOnSet (line F) (challenge F j) (agreement j) := by
  constructor
  · refine ⟨_, cubic_codeword F (scalarCubic j), ?_⟩
    intro i hi
    have lift := congrArg (algebraMap K F) (scalar_fits j i hi)
    simpa only [AffineLine.point_apply, line, challenge, map_add, map_mul] using lift
  · rintro ⟨pair, code, agree⟩
    let word : Fin 8 → F := fun i => pair i 1
    have agrees (i : Fin 8) (hi : i ∈ agreement j) :
        algebraMap K F (direction i) = word i := by
      simpa [word, line] using congrFun (agree i hi) (1 : Fin 2)
    obtain ⟨four, failure⟩ := four_and_failure j
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq four
    have eq : word = fun i => algebraMap K F (cubicWord (directionCubic j) i) := by
      apply (parameters F).determinedBy_degreeBound (code 1) (cubic_codeword F _) S card
      intro i hi
      have ⟨inAgreement, same⟩ := Finset.mem_filter.mp (sub hi : i ∈ interpolationSites j)
      exact (agrees i inAgreement).symm.trans (congrArg (algebraMap K F) same)
    obtain ⟨i, hi, different⟩ := failure
    exact different ((algebraMap K F).injective ((agrees i hi).trans (congrFun eq i)))

theorem challenge_injective : Function.Injective (challenge F) := by
  have distinct : Function.Injective mark := by
    have checked : ∀ i j, mark i = mark j → i = j := by decide
    exact fun _ _ => checked _ _
  exact (algebraMap K F).injective.comp distinct

variable [Fintype F]

theorem challenge_mem_bad (j : Fin 7) :
    challenge F j ∈ (parameters F).toBlockCode.badChallengeSet 2 (line F) := by
  have large : ∀ j, LargeAgreementSet 2 (agreement j) := by
    unfold LargeAgreementSet
    decide
  exact ((parameters F).toBlockCode.mem_badChallengeSet _ _ _).mpr
    ⟨agreement j, large j, bad_on_agreement F j⟩

/-- The displayed affine line has at least seven distinct bad challenges at
count radius two over every finite extension of the base field. -/
theorem seven_le_badCount :
    7 ≤ ((parameters F).toBlockCode.badChallengeSet 2 (line F)).card := by
  classical
  have sub : Finset.univ.image (challenge F) ⊆
      (parameters F).toBlockCode.badChallengeSet 2 (line F) := by
    intro γ h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact challenge_mem_bad F j
  simpa [Finset.card_image_of_injective _ (challenge_injective F)] using Finset.card_le_card sub

end ProximityCoding.MCA.SevenHitLine
