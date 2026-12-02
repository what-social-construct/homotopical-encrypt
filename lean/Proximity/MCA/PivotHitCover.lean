module

public import Proximity.MCA.AnchoredHitCover
public import Proximity.MCA.Pair
public import Proximity.Capacity.SubfieldListDescent

@[expose] public section

/-! # Computing a fixed-line cover from its local linear checks

Each support yields at most one candidate challenge. A nonzero entry
in the direction checks gives the candidate as a ratio. Testing the
other rows rejects inconsistent candidates, and finite union identifies
equal marks contributed by overlapping supports.
-/

set_option autoImplicit false

namespace ProximityCoding.BlockCode.MCAChart

variable {ι F κ : Type*} [Field F] [DecidableEq F]

/-- Compute the marks on one support using its finitely many check rows. -/
def pivotMarks [Fintype κ] (rows : κ → Word ι F →ₗ[F] F)
    (L : AffineLine ι F) : Finset F :=
  ((Finset.univ.filter fun j => rows j L.direction ≠ 0).image
    fun j => -rows j L.base / rows j L.direction).filter fun γ => ∀ j, rows j (L.point γ) = 0

omit [DecidableEq F] in
private theorem check_point (row : Word ι F →ₗ[F] F) (L : AffineLine ι F) (γ : F) :
    row (L.point γ) = row L.base + γ * row L.direction := by
  change row (L.base + γ • L.direction) = _
  rw [map_add, map_smul, smul_eq_mul]

omit [Field F] [DecidableEq F] in
private theorem pairClose_iff_both (C : BlockCode ι F) (L : AffineLine ι F) (S : Finset ι) :
    C.PairCloseOnSet L S ↔ C.CloseOnSet L.base S ∧ C.CloseOnSet L.direction S := by
  constructor
  · rintro ⟨word, hword, fit⟩
    exact ⟨⟨_, hword 0, fun i hi => by simpa using congrFun (fit i hi) 0⟩,
      ⟨_, hword 1, fun i hi => by simpa using congrFun (fit i hi) 1⟩⟩
  · rintro ⟨⟨b, hb, fb⟩, ⟨v, hv, fv⟩⟩
    refine ⟨fun i j => if j = 0 then b i else v i, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [hb, hv]
    · intro i hi
      funext j
      fin_cases j <;> simp [fb i hi, fv i hi]

variable [Fintype κ]

/-- All nonzero pivots of a consistent system give the same mark. A system
whose direction checks vanish contributes none. -/
theorem mem_pivotMarks_iff (C : BlockCode ι F) (S : Finset ι)
    (rows : κ → Word ι F →ₗ[F] F)
    (exactRows : ∀ w, (∀ j, rows j w = 0) ↔ C.CloseOnSet w S)
    (L : AffineLine ι F) (γ : F) :
    γ ∈ pivotMarks rows L ↔ C.BadOnSet L γ S := by
  classical
  simp only [pivotMarks, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, nonzero, _⟩, fits⟩
    exact ⟨(exactRows _).mp fits, fun pairFit =>
      nonzero ((exactRows _).mpr ((pairClose_iff_both C L S).mp pairFit).2 j)⟩
  · rintro ⟨fits, fails⟩
    have allRows := (exactRows _).mpr fits
    have proper : ∃ j, rows j L.direction ≠ 0 := by
      by_contra! zero
      apply fails
      refine (pairClose_iff_both C L S).mpr ⟨(exactRows _).mp ?_, (exactRows _).mp zero⟩
      intro j
      simpa only [check_point, zero, mul_zero, add_zero] using allRows j
    obtain ⟨j, nonzero⟩ := proper
    refine ⟨⟨j, nonzero, ?_⟩, allRows⟩
    have eqn := allRows j
    rw [check_point] at eqn
    apply (div_eq_iff nonzero).mpr
    linear_combination -eqn

/-- A field embedding transports every pivot ratio and every remaining row
test. In particular, an extension contributes no extra candidate on a
line whose rows descend. -/
theorem pivotMarks_map {K : Type*} [Field K] [DecidableEq K] (φ : F →+* K)
    (rows : κ → Word ι F →ₗ[F] F) (rows' : κ → Word ι K →ₗ[K] K)
    (L : AffineLine ι F) (L' : AffineLine ι K)
    (base : ∀ j, rows' j L'.base = φ (rows j L.base))
    (direction : ∀ j, rows' j L'.direction = φ (rows j L.direction)) :
    pivotMarks rows' L' = (pivotMarks rows L).image φ := by
  classical
  have ratio (j : κ) : -rows' j L'.base / rows' j L'.direction =
      φ (-rows j L.base / rows j L.direction) := by rw [base, direction, map_div₀, map_neg]
  have proper (j : κ) : rows' j L'.direction ≠ 0 ↔ rows j L.direction ≠ 0 := by
    rw [direction, ne_eq, map_eq_zero_iff φ φ.injective]
  have check (j : κ) (t : F) :
      rows' j (L'.point (φ t)) = 0 ↔ rows j (L.point t) = 0 := by
    rw [check_point, check_point, base, direction, ← map_mul, ← map_add, map_eq_zero_iff φ φ.injective]
  ext γ
  simp only [pivotMarks, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, allRows⟩
    refine ⟨_, ⟨⟨j, (proper j).mp hj, rfl⟩, fun m => (check m _).mp ?_⟩, (ratio j).symm⟩
    rw [← ratio j]
    exact allRows m
  · rintro ⟨t, ⟨⟨j, hj, rfl⟩, allRows⟩, rfl⟩
    exact ⟨⟨j, (proper j).mpr hj, ratio j⟩, fun m => (check m _).mpr (allRows m)⟩

variable [Fintype ι] [Fintype F] [DecidableEq ι]

/-- Enumerate supports and pivot candidates, discarding designated anchors.
The finite calculation never enumerates the elements of the challenge field. -/
def pivotResidualMarks (checks : Finset ι → κ → Word ι F →ₗ[F] F)
    (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) : Finset F :=
  (boundedSupports ι r).biUnion fun E => pivotMarks (checks E) L \ anchors

omit [Fintype F] in
theorem pivotResidualMarks_map {K : Type*} [Field K] [DecidableEq K] (φ : F →+* K)
    (checks : Finset ι → κ → Word ι F →ₗ[F] F)
    (checks' : Finset ι → κ → Word ι K →ₗ[K] K)
    (r : ℕ) (L : AffineLine ι F) (L' : AffineLine ι K) (anchors : Finset F)
    (base : ∀ E j, checks' E j L'.base = φ (checks E j L.base))
    (direction : ∀ E j, checks' E j L'.direction = φ (checks E j L.direction)) :
    pivotResidualMarks checks' r L' (anchors.image φ) =
      (pivotResidualMarks checks r L anchors).image φ := by
  unfold pivotResidualMarks
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro E _
  rw [pivotMarks_map φ _ _ L L' (base E) (direction E), Finset.image_sdiff _ _ φ.injective]

/-- Local pivot calculations cover exactly the distinct residual challenges. -/
theorem pivotResidualMarks_eq_anchoredResidualHitCover (C : BlockCode ι F)
    (checks : Finset ι → κ → Word ι F →ₗ[F] F)
    (exactRows : ∀ E w, (∀ j, checks E j w = 0) ↔ C.CloseOnSet w (Finset.univ \ E))
    (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    pivotResidualMarks checks r L anchors = C.anchoredResidualHitCover r L anchors := by
  apply Finset.biUnion_congr rfl
  intro E _
  have charts : pivotMarks (checks E) L = C.supportHitChart L E := by
    ext γ
    rw [mem_pivotMarks_iff C _ _ (exactRows E), C.mem_supportHitChart]
  rw [charts]

theorem finrank_anchoredHitCocycles_eq_card_pivotResidualMarks (C : BlockCode ι F)
    (checks : Finset ι → κ → Word ι F →ₗ[F] F)
    (exactRows : ∀ E w, (∀ j, checks E j w = 0) ↔ C.CloseOnSet w (Finset.univ \ E))
    (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    Module.finrank F (C.anchoredHitCocycles r L anchors) =
      (pivotResidualMarks checks r L anchors).card := by
  rw [C.finrank_anchoredHitCocycles,
    pivotResidualMarks_eq_anchoredResidualHitCover C checks exactRows]

end ProximityCoding.BlockCode.MCAChart

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Read an above-bound coefficient of the polynomial interpolated on the
complement of the error support. These are linear checks on the original
word and work for every support, including an empty agreement set. -/
noncomputable def supportInterpolationRows (P : Parameters F ι) (E : Finset ι)
    (j : Fin (P.length - P.degreeBound)) : Word ι F →ₗ[F] F :=
  (lcoeff F (P.degreeBound + j.val)).comp
    (Lagrange.interpolate (Finset.univ \ E) P.domain.point)

theorem supportInterpolationRows_exact (P : Parameters F ι) (hk : 0 < P.degreeBound)
    (E : Finset ι) (w : Word ι F) :
    (∀ j, P.supportInterpolationRows E j w = 0) ↔
      P.toBlockCode.CloseOnSet w (Finset.univ \ E) := by
  let S := Finset.univ \ E
  let p := Lagrange.interpolate S P.domain.point w
  have deg : p.degree < (S.card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt w P.domain.injective_point.injOn
  have size : S.card ≤ P.length := Finset.card_le_univ S
  change (∀ j : Fin (P.length - P.degreeBound), p.coeff (P.degreeBound + j.val) = 0) ↔ _
  constructor
  · intro zero
    have small : p.natDegree < P.degreeBound := by
      by_cases empty : p = 0
      · simpa [empty] using hk
      by_contra! large
      have bound : p.natDegree < S.card := (natDegree_lt_iff_degree_lt empty).2 deg
      let j : Fin (P.length - P.degreeBound) := ⟨p.natDegree - P.degreeBound, by omega⟩
      have eqn : P.degreeBound + j.val = p.natDegree := by dsimp [j]; omega
      have bad := zero j
      rw [eqn, coeff_natDegree] at bad
      exact (leadingCoeff_ne_zero.mpr empty) bad
    exact ⟨fun i => p.eval (P.domain.point i), ⟨p, small, fun _ => rfl⟩,
      fun i hi => (Lagrange.eval_interpolate_at_node w P.domain.injective_point.injOn hi).symm⟩
  · rintro ⟨c, ⟨f, hf, values⟩, fit⟩ j
    by_cases enough : P.degreeBound ≤ S.card
    · have fdeg : f.degree < (S.card : WithBot ℕ) :=
        degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hf.trans_le enough))
      have same : f = p := Lagrange.eq_interpolate_of_eval_eq w P.domain.injective_point.injOn
        fdeg (fun i hi => (values i).symm.trans (fit i hi).symm)
      rw [← same]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have upper : S.card ≤ P.degreeBound + j.val := by omega
      exact coeff_eq_zero_of_degree_lt (deg.trans_le (WithBot.coe_le_coe.mpr upper))

/-- An unconditional fixed-line cover formula for any supplied RS evaluation
domain of positive dimension. -/
theorem finrank_anchoredHitCocycles_eq_card_interpolationPivots [Fintype F] [DecidableEq F]
    (P : Parameters F ι) (hk : 0 < P.degreeBound)
    (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    Module.finrank F (P.toBlockCode.anchoredHitCocycles r L anchors) =
      (MCAChart.pivotResidualMarks P.supportInterpolationRows r L anchors).card :=
  MCAChart.finrank_anchoredHitCocycles_eq_card_pivotResidualMarks P.toBlockCode
    P.supportInterpolationRows (P.supportInterpolationRows_exact hk) r L anchors

/-- An exact test for the worst count at any integer budget. Only the
outer quantifier ranges over received lines. On each line the inner
calculation uses finite support and pivot sets. -/
theorem worstBadCount_le_iff_interpolationPivots [Fintype F] [DecidableEq F]
    (P : Parameters F ι) (hk : 0 < P.degreeBound) (r T : ℕ) :
    P.toBlockCode.worstBadCount r ≤ T ↔ ∀ L : AffineLine ι F,
      (MCAChart.pivotResidualMarks P.supportInterpolationRows r L ∅).card ≤ T := by
  rw [P.toBlockCode.worstBadCount_le_iff]
  simp only [MCAChart.pivotResidualMarks_eq_anchoredResidualHitCover P.toBlockCode
    P.supportInterpolationRows (P.supportInterpolationRows_exact hk),
    P.toBlockCode.anchoredResidualHitCover_eq, Finset.sdiff_empty]

variable {K : Type*} [Field K] [Algebra F K]

/-- Local interpolation rows commute with an extension of the evaluation
field. This uses uniqueness of the interpolant on each support complement. -/
theorem supportInterpolationRows_extendField (P : Parameters F ι) (E : Finset ι)
    (j : Fin (P.length - P.degreeBound)) (w : Word ι F) :
    (P.extendField K).supportInterpolationRows E j (fun i => algebraMap F K (w i)) =
      algebraMap F K (P.supportInterpolationRows E j w) := by
  let S := Finset.univ \ E
  let φ := algebraMap F K
  let p := Lagrange.interpolate S P.domain.point w
  have transported : p.map φ =
      Lagrange.interpolate S (P.extendField K).domain.point (fun i => φ (w i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (P.extendField K).domain.injective_point.injOn
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt w P.domain.injective_point.injOn)
    · intro i hi
      change (p.map φ).eval (φ (P.domain.point i)) = φ (w i)
      rw [eval_map_apply]
      exact congrArg φ (Lagrange.eval_interpolate_at_node w P.domain.injective_point.injOn hi)
  change (Lagrange.interpolate S (P.extendField K).domain.point _).coeff (P.degreeBound + j.val) =
    φ (p.coeff (P.degreeBound + j.val))
  rw [← transported, coeff_map]

/-- A fixed base-field line and its anchor set acquire no new residual
MCA challenges after scalar extension, for any RS domain and radius. -/
theorem anchoredResidualHitCover_extendField [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
    (P : Parameters F ι) (hk : 0 < P.degreeBound)
    (r : ℕ) (L : AffineLine ι F) (anchors : Finset F) :
    (P.extendField K).toBlockCode.anchoredResidualHitCover r
      ⟨fun i => algebraMap F K (L.base i), fun i => algebraMap F K (L.direction i)⟩
      (anchors.image (algebraMap F K)) =
        (P.toBlockCode.anchoredResidualHitCover r L anchors).image (algebraMap F K) := by
  rw [← MCAChart.pivotResidualMarks_eq_anchoredResidualHitCover (P.extendField K).toBlockCode _
    ((P.extendField K).supportInterpolationRows_exact hk),
    ← MCAChart.pivotResidualMarks_eq_anchoredResidualHitCover P.toBlockCode _
      (P.supportInterpolationRows_exact hk)]
  exact MCAChart.pivotResidualMarks_map (algebraMap F K) _ _ r L _ anchors
    (fun E j => P.supportInterpolationRows_extendField E j L.base)
    (fun E j => P.supportInterpolationRows_extendField E j L.direction)

/-- On a fixed finite evaluation domain, extending the field can increase
the worst count only through lines not already defined over the base. -/
theorem worstBadCount_le_extendField [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
    (P : Parameters F ι) (hk : 0 < P.degreeBound) (r : ℕ) :
    P.toBlockCode.worstBadCount r ≤ (P.extendField K).toBlockCode.worstBadCount r := by
  apply (P.toBlockCode.worstBadCount_le_iff _ _).mpr
  intro L
  have card := congrArg Finset.card (P.anchoredResidualHitCover_extendField (K := K) hk r L ∅)
  simp only [Finset.image_empty, anchoredResidualHitCover_eq, Finset.sdiff_empty,
    Finset.card_image_of_injective _ (algebraMap F K).injective] at card
  rw [← card]
  exact (P.extendField K).toBlockCode.badChallengeSet_card_le_worstBadCount r _

end ProximityCoding.ReedSolomon.Parameters
