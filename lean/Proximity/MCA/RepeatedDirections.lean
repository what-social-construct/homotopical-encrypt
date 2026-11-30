module

public import Proximity.MCA.TripleUnionThreshold
public import Proximity.MCA.RealThreshold
public import Proximity.Capacity.SubfieldThresholdArithmetic

@[expose] public section

/-! # Repeated parabola points on a received line of the repetition code -/

set_option autoImplicit false

namespace ProximityCoding.MCA.RepeatedDirections

open BlockCode

section Repeated

variable {K F ι : Type*} [Field K] [DecidableEq K] [Field F] [Fintype F] [Fintype ι]

/-- Coordinates with label t have direction t and base -t² in the challenge field. -/
def parabolaLine (embed : K →+* F) (label : ι → K) : AffineLine ι F :=
  ⟨fun i => -(embed (label i)) ^ 2, fun i => embed (label i)⟩

/-- All the coordinates with either of two specified labels. -/
def pairSites (label : ι → K) (a b : ι) : Finset ι :=
  Finset.univ.filter fun i => label i = label a ∨ label i = label b

/-- At challenge x+y, the two classes x and y both give the constant xy.
The direction takes different values on them, so pair agreement fails. -/
theorem pair_sum_mem_bad (P : ReedSolomon.Parameters F ι) (degreeOne : P.degreeBound = 1)
    (embed : K →+* F) (label : ι → K) (a b : ι) (distinct : label a ≠ label b) {r : ℕ}
    (large : LargeAgreementSet r (pairSites label a b)) :
    embed (label a + label b) ∈ P.toBlockCode.badChallengeSet r (parabolaLine embed label) := by
  classical
  apply (P.toBlockCode.mem_badChallengeSet _ _ _).mpr
  refine ⟨pairSites label a b, large, ?_, ?_⟩
  · let v := embed (label a) * embed (label b)
    refine ⟨fun _ => v, ⟨Polynomial.C v, by simp [degreeOne], fun _ => by simp⟩, ?_⟩
    intro i hi
    change -(embed (label i)) ^ 2 + embed (label a + label b) * embed (label i) = v
    rw [map_add]
    rcases (Finset.mem_filter.mp hi).2 with h | h <;> rw [h] <;> dsimp [v] <;> ring
  · rintro ⟨c, valid, agrees⟩
    obtain ⟨p, low, values⟩ := valid (1 : Fin 2)
    rw [degreeOne] at low
    obtain ⟨v, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    have same (i : ι) (hi : i ∈ pairSites label a b) : embed (label i) = v := by
      have direction := congrFun (agrees i hi) (1 : Fin 2)
      simpa [parabolaLine] using direction.trans (values i)
    have ha := same a (by simp [pairSites])
    have hb := same b (by simp [pairSites])
    exact distinct (embed.injective (ha.trans hb.symm))

/-- Different pair sums give different bad challenges on the same received line. -/
theorem count_pair_sums (P : ReedSolomon.Parameters F ι) (degreeOne : P.degreeBound = 1)
    (embed : K →+* F) (label : ι → K) {t r : ℕ} (left right : Fin t → ι)
    (distinct : ∀ m, label (left m) ≠ label (right m))
    (sums : Function.Injective fun m => label (left m) + label (right m))
    (large : ∀ m, LargeAgreementSet r (pairSites label (left m) (right m))) :
    t ≤ (P.toBlockCode.badChallengeSet r (parabolaLine embed label)).card := by
  classical
  let γ (m : Fin t) := embed (label (left m) + label (right m))
  have distinctMarks : Function.Injective γ := embed.injective.comp sums
  have contained : Finset.univ.image γ ⊆ P.toBlockCode.badChallengeSet r (parabolaLine embed label) := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
    exact pair_sum_mem_bad P degreeOne embed label _ _ (distinct m) (large m)
  simpa [Finset.card_image_of_injective _ distinctMarks] using Finset.card_le_card contained

end Repeated

def doubledLabels {K : Type*} [Field K] :
    Fin 8 → K := ![0, 0, 1, 1, 2, 2, 4, 4]

private def first : Fin 6 → Fin 8 := ![0, 0, 0, 2, 2, 4]
private def second : Fin 6 → Fin 8 := ![2, 4, 6, 4, 6, 6]

/-- Enumerate the six unordered pairs of four distinct labels. -/
def pairLeft : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def pairRight : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private def siteClass : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]

/-- Four labels with six distinct pair sums give six bad challenges at radius four,
for any prescribed eight-site repetition code. -/
theorem six_bad_of_distinct_pair_sums {F : Type*} [Field F] [Fintype F]
    (P : ReedSolomon.Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1)
    (x : Fin 4 → F) (hinj : Function.Injective x)
    (hsums : Function.Injective fun m : Fin 6 => x (pairLeft m) + x (pairRight m)) :
    6 ≤ P.toBlockCode.worstBadCount 4 := by
  classical
  have firstClass : ∀ m, siteClass (first m) = pairLeft m := by decide
  have secondClass : ∀ m, siteClass (second m) = pairRight m := by decide
  have apart : ∀ m, pairLeft m ≠ pairRight m := by decide
  refine le_trans ?_ (P.toBlockCode.badChallengeSet_card_le_worstBadCount 4
    (parabolaLine (RingHom.id F) (x ∘ siteClass)))
  apply count_pair_sums P degreeOne (RingHom.id F) (x ∘ siteClass) first second
  · intro m
    simpa [Function.comp_apply, firstClass, secondClass] using hinj.ne (apart m)
  · simpa only [Function.comp_apply, firstClass, secondClass] using hsums
  · have large : ∀ m, LargeAgreementSet 4 (pairSites siteClass (first m) (second m)) := by
      unfold LargeAgreementSet
      decide
    intro m
    have sites : pairSites (x ∘ siteClass) (first m) (second m) =
        pairSites siteClass (first m) (second m) := by
      ext i
      simp [pairSites, hinj.eq_iff]
    rw [sites]
    exact large m

private def fiveClasses : Fin 8 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 4]

private def firstSeven : Fin 7 → Fin 8 := Fin.snoc first 0
private def secondSeven : Fin 7 → Fin 8 := Fin.snoc second 7

/-- A fresh seventh pair sum is available over any field that supports the eight
evaluation sites. Use the fifth label once and the old labels with multiplicities
two, two, two and one, so each of the seven marked pairs covers at least three sites. -/
theorem seven_bad_of_four_labels {F : Type*} [Field F] [Fintype F]
    (P : ReedSolomon.Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1)
    (x : Fin 4 → F) (hinj : Function.Injective x)
    (hsums : Function.Injective fun m : Fin 6 => x (pairLeft m) + x (pairRight m)) :
    7 ≤ P.toBlockCode.worstBadCount 5 := by
  classical
  let sums (m : Fin 6) := x (pairLeft m) + x (pairRight m)
  let forbidden := insert (x 0 + x 0) (Finset.univ.image sums)
  have cardOld : (Finset.univ.image sums).card ≤ 6 :=
    (Finset.card_image_le).trans_eq (by simp)
  have few : forbidden.card < (Finset.univ : Finset F).card := by
    have size := Finset.card_insert_le (x 0 + x 0) (Finset.univ.image sums)
    have eight := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
    simp only [Finset.card_univ, Fintype.card_fin] at *
    dsimp only [forbidden]
    omega
  obtain ⟨γ, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  have old (m : Fin 6) : sums m ∈ forbidden :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have freshSum : γ ∉ Set.range sums := by
    rintro ⟨i, rfl⟩
    exact fresh (old i)
  let z := γ - x 0
  have zSum : x 0 + z = γ := by dsimp [z]; ring
  have zNew : z ∉ Set.range x := by
    rintro ⟨i, hi⟩
    apply fresh
    rw [← zSum, ← hi]
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact old 0
    · exact old 1
    · exact old 2
  let y : Fin 5 → F := Fin.snoc x z
  have yInj : Function.Injective y := Fin.snoc_injective_of_injective hinj zNew
  let label := y ∘ fiveClasses
  have pairDistinct : ∀ m, fiveClasses (firstSeven m) ≠ fiveClasses (secondSeven m) := by decide
  have firstClass : ∀ m : Fin 6, fiveClasses (first m) = (pairLeft m).castSucc := by decide
  have secondClass : ∀ m : Fin 6, fiveClasses (second m) = (pairRight m).castSucc := by decide
  have markSums : (fun m => label (firstSeven m) + label (secondSeven m)) = Fin.snoc sums γ := by
    funext m
    induction m using Fin.lastCases with
    | cast m => simp [firstSeven, secondSeven, label, firstClass, secondClass, y, sums]
    | last =>
      change x 0 + z = (Fin.snoc sums γ : Fin 7 → F) (Fin.last 6)
      rw [Fin.snoc_last]
      exact zSum
  refine le_trans ?_ (P.toBlockCode.badChallengeSet_card_le_worstBadCount 5
    (parabolaLine (RingHom.id F) label))
  apply count_pair_sums P degreeOne (RingHom.id F) label firstSeven secondSeven
  · intro m
    exact yInj.ne (pairDistinct m)
  · rw [markSums]
    exact Fin.snoc_injective_of_injective hsums freshSum
  · have large : ∀ m, LargeAgreementSet 5 (pairSites fiveClasses (firstSeven m) (secondSeven m)) := by
      unfold LargeAgreementSet
      decide
    intro m
    have sites : pairSites label (firstSeven m) (secondSeven m) =
        pairSites fiveClasses (firstSeven m) (secondSeven m) := by
      ext i
      simp [pairSites, label, yInj.eq_iff]
    rw [sites]
    exact large m

namespace Eight

open Capacity.SubfieldThreshold

noncomputable section

abbrev ChallengeField := GaloisField 641 14

instance challengeFintype : Fintype ChallengeField := Fintype.ofFinite _

theorem card_challengeField : Fintype.card ChallengeField = 641 ^ 14 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 641 14 (by decide)

theorem budget_eq_five : Fintype.card ChallengeField / 2 ^ 128 = 5 := by
  rw [card_challengeField]
  decide

/-- Powers of the sixteenth power of the order-128 root enumerate its order-eight subgroup. -/
def evaluationDomain : ReedSolomon.EvaluationDomain ChallengeField (Fin 8) where
  point i := algebraMap BaseField ChallengeField (↑(rootUnit ^ (16 * i.val)) : BaseField)
  injective_point := by
    intro i j equal
    have powers : rootUnit ^ (16 * i.val) = rootUnit ^ (16 * j.val) :=
      Units.ext ((algebraMap BaseField ChallengeField).injective equal)
    have indices := pow_eq_pow_iff_modEq.mp powers
    rw [rootUnit_order] at indices
    unfold Nat.ModEq at indices
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by omega)

theorem order_eight_root : orderOf (rootUnit ^ 16) = 8 := by
  rw [orderOf_pow, rootUnit_order]
  decide

def smoothEvaluationDomain : ReedSolomon.SmoothEvaluationDomain ChallengeField (Fin 8) where
  toEvaluationDomain := evaluationDomain
  smooth := orderOf (rootUnit ^ 16) = 8

theorem smoothEvaluationDomain_smooth : smoothEvaluationDomain.smooth := order_eight_root

def parameters : ReedSolomon.Parameters ChallengeField (Fin 8) where
  domain := evaluationDomain
  degreeBound := 1

/-- Four labels used twice yield six collisions on four coordinates. -/
theorem six_bad_at_four {F : Type*} [Field F] [Fintype F] (embed : BaseField →+* F)
    (P : ReedSolomon.Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) :
    6 ≤ (P.toBlockCode.badChallengeSet 4 (parabolaLine embed doubledLabels)).card := by
  apply count_pair_sums P degreeOne embed doubledLabels first second
  · decide
  · intro i j
    have checked : ∀ i j, doubledLabels (K := BaseField) (first i) + doubledLabels (second i) =
      doubledLabels (first j) + doubledLabels (second j) → i = j := by decide
    exact checked i j
  · unfold LargeAgreementSet
    decide

/-- The 128-bit budget allows five bad challenges. Four suffice at radius three
and the single six-collision line exceeds the budget at radius four. -/
theorem pairMCA_128_certificate :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (parameters.toBlockCode.PairMCASecureAtBits 128) 3 := by
  have three := parameters.worstBadCount_eq_succ_of_triple_union_border (r := 3)
    (by decide) (by decide) (by decide) (by decide)
  have fits : 2 ^ 128 * (3 + 1) ≤ Fintype.card ChallengeField := by rw [card_challengeField]; decide
  have exceeds : Fintype.card ChallengeField < 2 ^ 128 * 6 := by rw [card_challengeField]; decide
  exact parameters.toBlockCode.pairMCAExactGridCertificate_of_countBound_and_badLine
    (by decide) ((parameters.toBlockCode.worstBadCount_le_iff 3 _).mp three.le) fits
    (parabolaLine (algebraMap BaseField ChallengeField) doubledLabels)
    (exceeds.trans_le (Nat.mul_le_mul_left _ (six_bad_at_four _ parameters rfl)))

theorem pairMCA_safeRelativeRadii_128_eq_Ico :
    parameters.toBlockCode.pairMCASafeRelativeRadii 128 = Set.Ico 0 ((1 : ℝ) / 2) := by
  have endpoint : relativeRadius (ι := Fin 8) (3 + 1) = (1 : ℝ) / 2 := by
    norm_num [relativeRadius]
  rw [← endpoint]
  exact parameters.toBlockCode.pairMCASafeRelativeRadii_eq_Ico_of_safe_next_unsafe
    (by decide) pairMCA_128_certificate.good pairMCA_128_certificate.next_unsafe

end
end Eight

namespace Seventeen

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable {F : Type*} [Field F] [Fintype F]

/-- The two most frequent labels each determine bad challenges with every other label. -/
def labelsFive : Fin 8 → ZMod 17 := ![0, 0, 1, 1, 2, 4, 8, 16]

private def firstFive : Fin 9 → Fin 8 := ![0, 0, 0, 0, 0, 2, 2, 2, 2]
private def secondFive : Fin 9 → Fin 8 := ![2, 4, 5, 6, 7, 4, 5, 6, 7]

theorem nine_bad_at_five (embed : ZMod 17 →+* F)
    (P : ReedSolomon.Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) :
    9 ≤ (P.toBlockCode.badChallengeSet 5 (parabolaLine embed labelsFive)).card := by
  apply count_pair_sums P degreeOne embed labelsFive firstFive secondFive
  · decide
  · intro i j
    have checked : ∀ i j, labelsFive (firstFive i) + labelsFive (secondFive i) =
      labelsFive (firstFive j) + labelsFive (secondFive j) → i = j := by decide
    exact checked i j
  · unfold LargeAgreementSet
    decide

end Seventeen

end ProximityCoding.MCA.RepeatedDirections
