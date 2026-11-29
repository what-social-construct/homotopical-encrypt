module

public import Proximity.MCA.CechZero
public import Proximity.MCA.Threshold
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Three-anchor counting for same-set MCA -/

set_option autoImplicit false

namespace ProximityCoding.BlockCode

section SupportCover

variable {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [Add F] [Mul F]

/-- The bad challenges witnessed on the agreement set complementary to `E`. -/
noncomputable def supportHitChart
    (C : BlockCode ι F) (L : AffineLine ι F) (E : Finset ι) : Finset F := by
  classical
  exact Finset.univ.filter (fun γ => C.BadOnSet L γ (Finset.univ \ E))

theorem mem_supportHitChart
    (C : BlockCode ι F) (L : AffineLine ι F) (E : Finset ι) (γ : F) :
    γ ∈ C.supportHitChart L E ↔ C.BadOnSet L γ (Finset.univ \ E) := by
  classical
  simp [supportHitChart]

/-- All error supports allowed by a count radius. -/
def boundedSupports (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powerset.filter (fun E => E.card ≤ r)

variable [DecidableEq F]

/-- Additional bad challenges after fixing anchors. The union counts a
challenge once even when several supports witness it. -/
noncomputable def anchoredResidualHitCover
    (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) : Finset F :=
  (boundedSupports ι r).biUnion
    (fun E => C.supportHitChart L E \ anchors)

theorem anchoredResidualHitCover_eq
    (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    C.anchoredResidualHitCover r L anchors = C.badChallengeSet r L \ anchors := by
  have size (E : Finset ι) : LargeAgreementSet r (Finset.univ \ E) ↔ E.card ≤ r := by
    have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
    rw [Finset.card_univ] at partition
    unfold LargeAgreementSet
    omega
  ext γ
  simp only [anchoredResidualHitCover, boundedSupports, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_sdiff, mem_supportHitChart, mem_badChallengeSet]
  constructor
  · rintro ⟨E, ⟨_, bounded⟩, hit, outside⟩
    exact ⟨⟨_, (size E).mpr bounded, hit⟩, outside⟩
  · rintro ⟨⟨S, large, hit⟩, outside⟩
    have complement : Finset.univ \ (Finset.univ \ S) = S := by
      ext i
      simp
    refine ⟨Finset.univ \ S, ⟨Finset.subset_univ _, (size _).mp ?_⟩, ?_, outside⟩
    · simpa only [complement] using large
    · simpa only [complement] using hit

/-- A budget of at least three is respected exactly when each choice of
three already bad challenges leaves at most `T - 3` additional hits. -/
theorem worstBadCount_le_iff_anchoredResidualHitCover_le
    (C : BlockCode ι F) (r T : ℕ) (budget : 3 ≤ T) :
    C.worstBadCount r ≤ T ↔ ∀ (L : AffineLine ι F) (anchors : Finset F),
      anchors ⊆ C.badChallengeSet r L → anchors.card = 3 →
      (C.anchoredResidualHitCover r L anchors).card ≤ T - 3 := by
  rw [C.worstBadCount_le_iff]
  constructor
  · intro bound L anchors contained three
    rw [C.anchoredResidualHitCover_eq]
    have partition := Finset.card_sdiff_add_card_eq_card contained
    have atLine := bound L
    omega
  · intro bound L
    by_cases enough : 3 ≤ (C.badChallengeSet r L).card
    · obtain ⟨anchors, contained, three⟩ := Finset.exists_subset_card_eq enough
      have additional := bound L anchors contained three
      rw [C.anchoredResidualHitCover_eq] at additional
      have partition := Finset.card_sdiff_add_card_eq_card contained
      omega
    · omega

end SupportCover

variable {ι F : Type*} [Field F] [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]

/-- The compatible degree-zero sections on the remaining support charts.
Two chart labels over the same challenge must give the same value. -/
noncomputable abbrev anchoredHitCocycles
    (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :=
  Cech.zeroCocycles (K := F) (Cech.coverProjection (boundedSupports ι r)
    (fun E => C.supportHitChart L E \ anchors))

theorem finrank_anchoredHitCocycles
    (C : BlockCode ι F) (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    Module.finrank F (C.anchoredHitCocycles r L anchors) =
      (C.anchoredResidualHitCover r L anchors).card :=
  Cech.finrank_zeroCocycles_coverProjection (K := F) (boundedSupports ι r)
    (fun E => C.supportHitChart L E \ anchors)

/-- The bit budget is equivalent to the Čech dimension bound on every
three-anchor cover once the field allows at least three bad challenges. -/
theorem pairMCASecureAtBits_iff_anchoredHitCocycles_finrank_le
    (C : BlockCode ι F) (bits r : ℕ) (budget : 3 ≤ Fintype.card F / 2 ^ bits) :
    C.PairMCASecureAtBits bits r ↔ ∀ (L : AffineLine ι F) (anchors : Finset F),
      anchors ⊆ C.badChallengeSet r L → anchors.card = 3 →
        Module.finrank F (C.anchoredHitCocycles r L anchors) ≤ Fintype.card F / 2 ^ bits - 3 := by
  unfold PairMCASecureAtBits
  rw [Nat.mul_comm (2 ^ bits), ← Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ bits)]
  simpa only [finrank_anchoredHitCocycles] using
    C.worstBadCount_le_iff_anchoredResidualHitCover_le r (Fintype.card F / 2 ^ bits) budget

end ProximityCoding.BlockCode
