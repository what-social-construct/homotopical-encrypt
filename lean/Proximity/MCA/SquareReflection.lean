module

public import Proximity.MCA.SquarePullback

@[expose] public section

/-! # Reflecting agreements on complete evaluation fibers -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.PolynomialCover

open BlockCode

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {P : Parameters F ι} {Q : Parameters F κ} {d : ℕ} (cover : PolynomialCover Q P d)

/-- An upstairs codeword agreeing with a repeated word on `k` complete
fibers is itself the pullback of a downstairs codeword. -/
theorem codeword_eq_comp_of_agreement (positive : 0 < P.degreeBound)
    (w : Word ι F) (c : Word κ F) (valid : Q.Codeword c) (S : Finset κ)
    (agrees : AgreesOn (w ∘ cover.project) c S)
    (complete : P.degreeBound ≤ (Finset.univ \ (Finset.univ \ S).image cover.project).card) :
    ∃ b, P.Codeword b ∧ c = b ∘ cover.project := by
  classical
  obtain ⟨T, contained, size⟩ := Finset.exists_subset_card_eq complete
  let b := P.interpolateWord T w
  have good := P.interpolateWord_codeword positive size w
  refine ⟨b, good, Q.determinedBy_degreeBound valid (cover.codeword_comp good)
    (cover.sites T) ?_ ?_⟩
  · rw [cover.card_sites, size, cover.degreeBound_eq]
  · intro j hj
    have hT := cover.mem_sites.mp hj
    have hS : j ∈ S := by
      by_contra missing
      exact (Finset.mem_sdiff.mp (contained hT)).2
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missing⟩))
    exact (agrees j hS).symm.trans (P.interpolateWord_eq_on T w hT).symm

/-- Below the point where deleting one site per fiber can destroy every
interpolation set, the bad challenges of a pulled-back line agree exactly
with the bad challenges at the original radius. -/
theorem badChallengeSet_eq [Fintype F] (positive : 0 < P.degreeBound) (r : ℕ)
    (room : P.degreeBound + d * r ≤ Fintype.card ι) (L : AffineLine ι F) :
    Q.toBlockCode.badChallengeSet (d * r) (cover.line L) = P.toBlockCode.badChallengeSet r L := by
  classical
  refine Finset.Subset.antisymm ?_ (cover.badChallengeSet_subset positive (by omega) r L)
  intro γ bad
  obtain ⟨S, large, ⟨c, valid, agrees⟩, noPair⟩ := (Q.toBlockCode.mem_badChallengeSet _ _ _).mp bad
  have omitted := (Finset.card_sdiff_add_card_eq_card S.subset_univ).trans Finset.card_univ
  have omittedFibers := Finset.card_image_le (s := Finset.univ \ S) (f := cover.project)
  have partition := (Finset.card_sdiff_add_card_eq_card
    ((Finset.univ \ S).image cover.project).subset_univ).trans Finset.card_univ
  unfold LargeAgreementSet at large
  obtain ⟨b, good, equal⟩ := cover.codeword_eq_comp_of_agreement positive (L.point γ) c valid S agrees
    (by omega)
  apply (P.toBlockCode.mem_badChallengeSet r L γ).mpr
  refine ⟨S.image cover.project, ?_, ⟨b, good, ?_⟩, ?_⟩
  · have within : S ⊆ cover.sites (S.image cover.project) :=
      fun j hj => cover.mem_sites.mpr (Finset.mem_image_of_mem _ hj)
    have count := Finset.card_le_card within
    rw [cover.card_sites] at count
    have length : d * Fintype.card ι = Fintype.card κ := by
      simpa [sites] using (cover.card_sites Finset.univ).symm
    unfold LargeAgreementSet
    apply Nat.le_of_mul_le_mul_left _ cover.positive
    rw [Nat.mul_add, length]
    exact large.trans (Nat.add_le_add_right count _)
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (agrees j hj).trans (congrFun equal j)
  · rintro ⟨v, hv, hre⟩
    exact noPair ⟨v ∘ cover.project, fun j => cover.codeword_comp (hv j),
      fun j hj => hre (cover.project j) (Finset.mem_image_of_mem _ hj)⟩

end ProximityCoding.ReedSolomon.PolynomialCover

namespace ProximityCoding.MCA.SquarePullback

variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 17) F]

/-- The square-pulled [16,8] witness has precisely the challenge set of
the [8,4] witness at the two respective radii. -/
theorem badChallengeSet_four_eq_two :
    (LengthSixteenOverlap.parametersOver F).toBlockCode.badChallengeSet 4 (line F) =
      (SevenHitLine.parameters F).toBlockCode.badChallengeSet 2 (SevenHitLine.line F) :=
  (cover F).badChallengeSet_eq (by change 0 < 4; decide) 2
    (by change 4 + 2 * 2 ≤ 8; decide) (SevenHitLine.line F)

end ProximityCoding.MCA.SquarePullback
