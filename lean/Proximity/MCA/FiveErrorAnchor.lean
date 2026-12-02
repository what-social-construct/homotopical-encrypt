module

public import Proximity.MCA.SixteenHalfBoundary
import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

/-! # Puncturing a prescribed subset of error sites in pair MCA -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Finset

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Keep exactly the sites of `D`, with the original degree bound. -/
def punctureTo (P : Parameters F ι) (D : Finset ι) : Parameters F D where
  degreeBound := P.degreeBound
  domain := ⟨fun i => P.domain.point i.val, P.domain.injective_point.comp Subtype.val_injective⟩

/-- Restrict both received words to the retained sites. -/
def punctureLine (D : Finset ι) (L : AffineLine ι F) : AffineLine D F :=
  ⟨fun i => L.base i.val, fun i => L.direction i.val⟩

private theorem puncture_codeword (P : Parameters F ι) (D : Finset ι) (w : Word D F) :
    (P.punctureTo D).Codeword w ↔ ∃ c, P.Codeword c ∧ ∀ i : D, c i.val = w i := by
  constructor
  · rintro ⟨p, deg, fit⟩
    exact ⟨fun i => p.eval (P.domain.point i), ⟨p, deg, fun _ => rfl⟩, fun i => (fit i).symm⟩
  · rintro ⟨c, ⟨p, deg, eqn⟩, fit⟩
    exact ⟨p, deg, fun i => (fit i).symm.trans (eqn i.val)⟩

private theorem puncture_closeOnSet (P : Parameters F ι) (D : Finset ι)
    (w : Word ι F) (S : Finset D) :
    (P.punctureTo D).toBlockCode.CloseOnSet (fun i => w i.val) S ↔
      P.toBlockCode.CloseOnSet w (S.map (Function.Embedding.subtype _)) := by
  constructor
  · rintro ⟨d, valid, fit⟩
    obtain ⟨c, code, eqn⟩ := (puncture_codeword P D d).mp valid
    refine ⟨c, code, ?_⟩
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact (fit i hi).trans (eqn i).symm
  · rintro ⟨c, valid, fit⟩
    exact ⟨fun i => c i.val, (puncture_codeword P D _).mpr ⟨c, valid, fun _ => rfl⟩,
      fun i hi => fit i.val (mem_map.mpr ⟨i, hi, rfl⟩)⟩

private theorem puncture_pairCloseOnSet (P : Parameters F ι) (D : Finset ι)
    (L : AffineLine ι F) (S : Finset D) :
    (P.punctureTo D).toBlockCode.PairCloseOnSet (punctureLine D L) S ↔
      P.toBlockCode.PairCloseOnSet L (S.map (Function.Embedding.subtype _)) := by
  constructor
  · rintro ⟨word, valid, fit⟩
    choose c hc eqn using fun j : Fin 2 => (puncture_codeword P D _).mp (valid j)
    refine ⟨fun i j => c j i, hc, ?_⟩
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    funext j
    exact (congrFun (fit x hx) j).trans (eqn j x).symm
  · rintro ⟨word, valid, fit⟩
    refine ⟨fun i => word i.val, ?_, fun i hi => fit i.val (mem_map.mpr ⟨i, hi, rfl⟩)⟩
    exact fun j => (puncture_codeword P D _).mpr ⟨_, valid j, fun _ => rfl⟩

variable [Fintype F] [DecidableEq ι]

/-- Original full-length scalar challenges witnessed by an error support
containing `T` and at most `r` further sites. -/
noncomputable def anchoredBadChallenges (P : Parameters F ι) (T : Finset ι)
    (r : ℕ) (L : AffineLine ι F) : Finset F := by
  classical
  exact univ.filter fun γ => ∃ S : Finset ι, Disjoint S T ∧
    LargeAgreementSet (T.card + r) S ∧ P.toBlockCode.BadOnSet L γ S

/-- Puncturing the specified errors preserves the same-set scalar and pair
tests, including the exclusion of supports on which both words agree. -/
theorem anchoredBadChallenges_eq_puncture (P : Parameters F ι) (T : Finset ι)
    (r : ℕ) (L : AffineLine ι F) :
    P.anchoredBadChallenges T r L =
      (P.punctureTo (univ \ T)).toBlockCode.badChallengeSet r (punctureLine (univ \ T) L) := by
  classical
  let D := univ \ T
  have total : D.card + T.card = Fintype.card ι :=
    (card_sdiff_add_card_eq_card T.subset_univ).trans card_univ
  ext γ
  change γ ∈ P.anchoredBadChallenges T r L ↔
    γ ∈ (P.punctureTo D).toBlockCode.badChallengeSet r (punctureLine D L)
  rw [(P.punctureTo D).toBlockCode.mem_badChallengeSet]
  have proper (S : Finset D) :
      (P.punctureTo D).toBlockCode.BadOnSet (punctureLine D L) γ S ↔
        P.toBlockCode.BadOnSet L γ (S.map (Function.Embedding.subtype _)) :=
    and_congr (puncture_closeOnSet P D (L.point γ) S)
      (not_congr (puncture_pairCloseOnSet P D L S))
  simp only [anchoredBadChallenges, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨S, apart, large, bad⟩
    have inside : S ⊆ D := fun i hi => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp apart hi⟩
    let R := S.subtype (· ∈ D)
    have maps : R.map (Function.Embedding.subtype _) = S := subtype_map_of_mem fun _ hi => inside hi
    have count : R.card = S.card := card_map _ ▸ congrArg card maps
    refine ⟨R, ?_, (proper R).mpr (maps.symm ▸ bad)⟩
    unfold LargeAgreementSet at large ⊢
    rw [Fintype.card_coe, count]
    omega
  · rintro ⟨R, large, bad⟩
    refine ⟨R.map (Function.Embedding.subtype _), disjoint_left.mpr ?_, ?_, (proper R).mp bad⟩
    · intro i hi
      obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      exact (mem_sdiff.mp x.property).2
    · unfold LargeAgreementSet at large ⊢
      rw [Fintype.card_coe] at large
      rw [card_map]
      omega

/-- On sixteen sites at half rate, a prescribed triple can occur in
five-site witnesses for at most six distinct affine challenges. -/
theorem fiveErrorAnchor_card_le_six (P : Parameters F ι) (length : Fintype.card ι = 16)
    (half : P.degreeBound = 8) (T : Finset ι) (three : T.card = 3) (L : AffineLine ι F) :
    (P.anchoredBadChallenges T 2 L).card ≤ 6 := by
  classical
  rw [anchoredBadChallenges_eq_puncture]
  let D := univ \ T
  let Q := P.punctureTo D
  have size : Fintype.card D = 13 := by
    simp [D, length, three]
  have dim : Q.degreeBound = 8 := half
  have bound := Q.worstBadCount_le_max_of_disjoint_border (by omega) (r := 2) (by decide)
    (by rw [dim, size])
  exact (Q.toBlockCode.badChallengeSet_card_le_worstBadCount 2 (punctureLine D L)).trans
    (bound.trans (by rw [size]; decide))

end ProximityCoding.ReedSolomon.Parameters

namespace ProximityCoding.MCA.FiveErrorAnchor

open BlockCode LengthSixteenOverlap
open scoped BigOperators Matrix

local instance : Fact (Nat.Prime 17) := ⟨Syndrome.Seventeen.prime17⟩

/-- Removing the sites 1, −1, and 2 leaves −2 and six opposite pairs. -/
def anchor : Finset (Fin 16) := {0, 8, 14}

private def mark (j : Fin 6) : K := ((j.val + 3 : ℕ) : K) ^ 2

private def agreement (j : Fin 6) : Finset (Fin 16) :=
  (Finset.univ \ anchor).filter fun i => site i ^ 2 ≠ mark j

def direction (x : K) : K := (x + 2) * x ^ 8

def base (x : K) : K := (x + 2) * (x ^ 10 + 5 * x ^ 8)

/-- Coefficients of the comparison polynomial, in increasing degree.
In the squared site variable the six marks have locator
`Z⁶+5Z⁵+4Z⁴+Z²+5Z+4`. Synthetic division by `Z−γ` gives the four low
coefficients below. Multiplying their negative by `X+2` fits the site −2. -/
private def comparison (γ : K) : Fin 8 → K :=
  let q3 := 4 + γ * (5 + γ)
  let q2 := γ * q3
  let q1 := 1 + γ * q2
  let q0 := 5 + γ * q1
  ![-2*q0, -q0, -2*q1, -q1, -2*q2, -q2, -2*q3, -q3]

private def evalComparison (γ x : K) : K := ∑ d : Fin 8, comparison γ d * x ^ d.val

private theorem scalarFits : ∀ j, ∀ i ∈ agreement j,
    base (site i) + mark j * direction (site i) = evalComparison (mark j) (site i) := by decide

private theorem agreement_size : ∀ j, (agreement j).card = 11 := by decide

variable (F : Type*) [Field F] [Algebra K F]

/-- A received pair with one challenge for each of the six opposite-site pairs. -/
def oppositePairLine : AffineLine (Fin 16) F :=
  ⟨fun i => algebraMap K F (base (site i)), fun i => algebraMap K F (direction (site i))⟩

private theorem comparison_valid (γ : K) :
    (parametersOver F).Codeword (fun i => algebraMap K F (evalComparison γ (site i))) := by
  classical
  refine ⟨Polynomial.ofFn 8 (fun d => algebraMap K F (comparison γ d)),
    Polynomial.ofFn_natDegree_lt (n := 8) (by decide) _, ?_⟩
  intro i
  simp [evalComparison, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, parametersOver]

private theorem mark_bad (j : Fin 6) :
    (parametersOver F).toBlockCode.BadOnSet (oppositePairLine F)
      (algebraMap K F (mark j)) (agreement j) := by
  constructor
  · refine ⟨_, comparison_valid F (mark j), ?_⟩
    intro i hi
    simpa only [oppositePairLine, AffineLine.point_apply, map_add, map_mul] using
      congrArg (algebraMap K F) (scalarFits j i hi)
  · rintro ⟨word, code, fit⟩
    obtain ⟨p, small, evalp⟩ := code (1 : Fin 2)
    let q : Polynomial F := (Polynomial.X + Polynomial.C (algebraMap K F 2)) * Polynomial.X ^ 8
    have deg : q.natDegree = 9 := by
      simp [q, Polynomial.natDegree_mul_X_pow, Polynomial.X_add_C_ne_zero]
    have same : p = q := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (agreement j)
        (parametersOver F).domain.injective_point.injOn
      · apply Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
        change p.natDegree < 8 at small
        rw [agreement_size]
        exact_mod_cast (show p.natDegree < 11 by omega)
      · apply Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
        rw [deg, agreement_size]
        decide
      · intro i hi
        have fits := congrFun (fit i hi) (1 : Fin 2)
        have h := (evalp i).symm.trans (show word i 1 = algebraMap K F (direction (site i)) by
          simpa [oppositePairLine] using fits.symm)
        simpa [parametersOver, q, direction] using h
    change p.natDegree < 8 at small
    rw [same, deg] at small
    omega

variable [Fintype F]

/-- The anchored upper bound is attained on the order-sixteen domain over
every finite extension of the field of seventeen elements. -/
theorem oppositePairLine_anchoredBadChallenges_card :
    ((parametersOver F).anchoredBadChallenges anchor 2 (oppositePairLine F)).card = 6 := by
  classical
  apply Nat.le_antisymm
  · exact (parametersOver F).fiveErrorAnchor_card_le_six (Fintype.card_fin _) rfl
      anchor (by decide) _
  · let value (j : Fin 6) := algebraMap K F (mark j)
    have distinct : Function.Injective value := by
      have test : ∀ i j, mark i = mark j → i = j := by decide
      exact (algebraMap K F).injective.comp fun _ _ => test _ _
    have sub : Finset.univ.image value ⊆
        (parametersOver F).anchoredBadChallenges anchor 2 (oppositePairLine F) := by
      intro γ h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, agreement j, ?_, ?_, mark_bad F j⟩
      · exact Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
      · unfold LargeAgreementSet
        rw [Fintype.card_fin, agreement_size, show anchor.card = 3 by decide]
    simpa [Finset.card_image_of_injective _ distinct] using Finset.card_le_card sub

end ProximityCoding.MCA.FiveErrorAnchor
