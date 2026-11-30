module

public import Proximity.MCA.AnchoredHitCover
public import Proximity.MCA.Pair
public import Proximity.MCA.WeightedLocatorRank

@[expose] public section

/-! # Bounding a three-anchor cover by weighted locator ranks -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Polynomial

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A fourth exact support must survive the private-anchor rank test in
every ordering of the four supports. These candidates only use the
evaluation domain, the radius, and the three chosen supports. -/
noncomputable def fourthSupportCandidates (P : Parameters F ι) (r : ℕ)
    (anchors : Fin 3 → Finset ι) : Finset (Finset ι) := by
  classical
  exact (boundedSupports ι r).filter fun E =>
    E ∉ Set.range anchors ∧ ∀ σ : Equiv.Perm (Fin 4),
      let G := Fin.cons E anchors ∘ σ
      let J := G 0 \ (G 1 ∪ G 2 ∪ G 3)
      J.Nonempty → ¬ Function.Injective
        (P.weightedLocatorMatrix (G 0 ∪ G 1 ∪ G 2) (G 0 ∪ G 1 ∪ G 3) J).mulVec

private theorem exists_exact_bad_support (P : Parameters F ι) {r : ℕ} (L : AffineLine ι F)
    {γ : F} (bad : γ ∈ P.toBlockCode.badChallengeSet r L) :
    ∃ (E : Finset ι) (f : Polynomial F), E.card ≤ r ∧ f.natDegree < P.degreeBound ∧
      (∀ i, i ∈ E ↔ f.eval (P.domain.point i) ≠ L.point γ i) ∧
      P.BadOnSet L γ (Finset.univ \ E) := by
  classical
  obtain ⟨S, large, ⟨w, ⟨f, degree, evaluates⟩, agrees⟩, noPair⟩ :=
    (P.toBlockCode.mem_badChallengeSet r L γ).mp bad
  let E := Finset.univ.filter fun i => f.eval (P.domain.point i) ≠ L.point γ i
  have exactSupport (i : ι) : i ∈ E ↔ f.eval (P.domain.point i) ≠ L.point γ i := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : S ⊆ Finset.univ \ E := by
    intro i member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun err => (exactSupport i).mp err ((evaluates i).symm.trans (agrees i member).symm)⟩
  have complement := (Finset.card_sdiff_add_card_eq_card E.subset_univ).trans Finset.card_univ
  have size := Finset.card_le_card sub
  unfold LargeAgreementSet at large
  refine ⟨E, f, by omega, degree, exactSupport, ⟨w, ⟨f, degree, evaluates⟩, ?_⟩, ?_⟩
  · intro i hi
    rw [evaluates i]
    exact (not_ne_iff.mp (fun err => (Finset.mem_sdiff.mp hi).2 ((exactSupport i).mpr err))).symm
  · rintro ⟨c, valid, onSet⟩
    exact noPair ⟨c, valid, fun i hi => onSet i (sub hi)⟩

/-- Every residual mark injects into the surviving fourth supports.
Different marks cannot use the same exact error support, even when a
single mark admits several polynomial approximants. -/
theorem exists_anchors_finrank_le_fourthSupportCandidates
    (P : Parameters F ι) (positive : 0 < P.degreeBound) (r : ℕ) (L : AffineLine ι F)
    (γ : Fin 3 → F) (distinct : Function.Injective γ)
    (bad : ∀ i, γ i ∈ P.toBlockCode.badChallengeSet r L) :
    ∃ A : Fin 3 → Finset ι, Function.Injective A ∧ (∀ i, (A i).card ≤ r) ∧
      Module.finrank F (P.toBlockCode.anchoredHitCocycles r L (Finset.univ.image γ)) ≤
        (P.fourthSupportCandidates r A).card := by
  classical
  let B := P.toBlockCode.badChallengeSet r L
  choose E f small deg support fails using
    fun (h : ↥B) => P.exists_exact_bad_support L h.property
  have unique : Function.Injective E := by
    intro i j eq
    apply Subtype.ext
    exact P.eq_of_badOnSet positive L _ (fails i) (eq.symm ▸ fails j)
  let anchor (i : Fin 3) : ↥B := ⟨γ i, bad i⟩
  let A : Fin 3 → Finset ι := E ∘ anchor
  have anchorsDistinct : Function.Injective anchor :=
    fun _ _ equal => distinct (congrArg Subtype.val equal)
  refine ⟨A, unique.comp anchorsDistinct, fun i => small (anchor i), ?_⟩
  let D := B \ Finset.univ.image γ
  have separate (h : ↥D) : h.val ∉ Set.range γ := by
    rintro ⟨i, equal⟩
    exact (Finset.mem_sdiff.mp h.property).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, equal⟩)
  let extra (h : ↥D) : ↥B := ⟨h.val, (Finset.mem_sdiff.mp h.property).1⟩
  have candidate (h : ↥D) : E (extra h) ∈ P.fourthSupportCandidates r A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), small _⟩, ?_, ?_⟩
    · rintro ⟨i, equal⟩
      exact separate h ⟨i, congrArg Subtype.val (unique equal)⟩
    · intro σ ordered privateIndices privateSites fullRank
      let marks : Fin 4 → ↥B := Fin.cons (extra h) anchor
      have inj : Function.Injective marks := Fin.cons_injective_of_injective
        (by rintro ⟨i, same⟩; exact separate h ⟨i, congrArg Subtype.val same⟩) anchorsDistinct
      let G : Fin 4 → Finset ι := Fin.cons (E (extra h)) A
      have eqSupport (a : Fin 4) : G a = E (marks a) := by
        refine Fin.cases ?_ (fun i => ?_) a <;> rfl
      apply P.no_four_exactSupports_of_weightedLocatorMatrix_injective L
        (fun i => (marks (σ i)).val) (G ∘ σ)
        (Subtype.val_injective.comp (inj.comp σ.injective)) (fun i => f (marks (σ i)))
        (fun i => deg _) _ privateSites fullRank
      intro a i
      simpa only [Function.comp_apply, eqSupport] using support (marks (σ a)) i
  let assign (h : ↥D) : ↥(P.fourthSupportCandidates r A) := ⟨E (extra h), candidate h⟩
  have inj : Function.Injective assign := by
    intro x y same
    have hits : extra x = extra y := unique (congrArg Subtype.val same)
    exact Subtype.ext (congrArg (fun z : ↥B => z.val) hits)
  rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign inj

/-- A bound on the number of surviving supports for every distinct bounded
anchor triple implies the worst-case MCA bound without enumerating lines. -/
theorem worstBadCount_le_of_fourthSupportCandidates
    (P : Parameters F ι) (positive : 0 < P.degreeBound) (r T : ℕ) (three : 3 ≤ T)
    (bounded : ∀ A : Fin 3 → Finset ι, Function.Injective A → (∀ i, (A i).card ≤ r) →
      (P.fourthSupportCandidates r A).card ≤ T - 3) :
    P.toBlockCode.worstBadCount r ≤ T := by
  classical
  apply (P.toBlockCode.worstBadCount_le_iff r T).mpr
  intro L
  let B := P.toBlockCode.badChallengeSet r L
  by_cases enough : 3 ≤ B.card
  · have fits : Fintype.card (Fin 3) ≤ Fintype.card ↥B := by simpa using enough
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fits
    let γ (i : Fin 3) := (e i).val
    have distinct : Function.Injective γ := Subtype.val_injective.comp e.injective
    obtain ⟨A, hA, small, count⟩ := P.exists_anchors_finrank_le_fourthSupportCandidates
      positive r L γ distinct (fun i => (e i).property)
    have residual := count.trans (bounded A hA small)
    rw [finrank_anchoredHitCocycles, anchoredResidualHitCover_eq] at residual
    have sub : Finset.univ.image γ ⊆ B := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    have partition := Finset.card_sdiff_add_card_eq_card sub
    have card : (Finset.univ.image γ).card = 3 := by
      rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]
    change (B \ Finset.univ.image γ).card ≤ T - 3 at residual
    change B.card ≤ T
    omega
  · change B.card ≤ T
    omega

end ProximityCoding.ReedSolomon.Parameters
