module

public import Proximity.MCA.SupportFlatCover
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Compressing marked intersections from two anchors

Two distinct scalar evaluations determine a syndrome pair. Once both
evaluations are constrained to error supports of size at most `r`, the
remaining space has dimension at most `2*r`. Only dimension-lowering
cuts are needed after the anchors.
-/

set_option autoImplicit false

namespace ProximityCoding.BlockCode.Syndrome

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype ι] [DecidableEq ι] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private theorem pair_evaluation_injective (a b : F) (distinct : a ≠ b) :
    Function.Injective (fun x : V × V => (x.1 + a • x.2, x.1 + b • x.2)) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ equal
  have first := congrArg Prod.fst equal
  have second := congrArg Prod.snd equal
  change u + a • v = u' + a • v' at first
  change u + b • v = u' + b • v' at second
  have diff : (a-b) • v = (a-b) • v' := by
    simpa only [sub_smul, add_sub_add_left_eq_sub] using congrArg₂ (· - ·) first second
  have dir : v = v' := (smul_right_injective _ (sub_ne_zero.mpr distinct)) diff
  subst v'
  exact Prod.ext (add_right_cancel first) rfl

omit [FiniteDimensional F V] in
private theorem finrank_support_le (H : (ι → F) →ₗ[F] V) (E : Finset ι) :
    Module.finrank F (errorSyndromes H E) ≤ E.card := by
  rw [errorSyndromes_eq_span]
  simpa only [Set.finrank, Fintype.card_coe] using (finrank_range_le_card (R := F) (fun i : ↥E => H (Pi.single i.val 1)))

/-- The syndrome pair is determined by its images at two distinct anchors. -/
theorem finrank_two_hitFlats_le (H : (ι → F) →ₗ[F] V)
    (E D : Finset ι) (a b : F) (distinct : a ≠ b) :
    Module.finrank F (hitFlat H E a ⊓ hitFlat H D b : Submodule F (V × V)) ≤
      E.card + D.card := by
  let X := hitFlat H E a ⊓ hitFlat H D b
  let ev (g : F) : (V × V) →ₗ[F] V := LinearMap.fst F V V + g • LinearMap.snd F V V
  let f : X →ₗ[F] errorSyndromes H E :=
    ((ev a).comp X.subtype).codRestrict _ (fun x => x.property.1)
  let g : X →ₗ[F] errorSyndromes H D :=
    ((ev b).comp X.subtype).codRestrict _ (fun x => x.property.2)
  have faithful : Function.Injective (f.prod g) := by
    intro x y same
    apply Subtype.ext
    apply pair_evaluation_injective a b distinct
    exact Prod.ext (congrArg (fun z : errorSyndromes H E × errorSyndromes H D => z.1.val) same)
      (congrArg (fun z : errorSyndromes H E × errorSyndromes H D => z.2.val) same)
  have bound := LinearMap.finrank_le_finrank_of_injective faithful
  rw [Module.finrank_prod] at bound
  exact bound.trans (Nat.add_le_add (finrank_support_le H E) (finrank_support_le H D))

/-- The rank of the union of three syndrome supports is recovered in the
linear relation among three distinct scalar evaluations. -/
theorem finrank_three_hitFlats_add_union_le (H : (ι → F) →ₗ[F] V)
    (E D K : Finset ι) (a b c : F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Module.finrank F ((hitFlat H E a ⊓ hitFlat H D b) ⊓ hitFlat H K c :
      Submodule F (V × V)) +
      Module.finrank F ((errorSyndromes H E ⊔ errorSyndromes H D) ⊔ errorSyndromes H K :
        Submodule F V) ≤ E.card + D.card + K.card := by
  let U := errorSyndromes H E
  let W := errorSyndromes H D
  let Z := errorSyndromes H K
  let X := (hitFlat H E a ⊓ hitFlat H D b) ⊓ hitFlat H K c
  let ev (γ : F) : (V × V) →ₗ[F] V := LinearMap.fst F V V + γ • LinearMap.snd F V V
  let f : X →ₗ[F] U := ((ev a).comp X.subtype).codRestrict _ (fun x => x.property.1.1)
  let g : X →ₗ[F] W := ((ev b).comp X.subtype).codRestrict _ (fun x => x.property.1.2)
  let h : X →ₗ[F] Z := ((ev c).comp X.subtype).codRestrict _ (fun x => x.property.2)
  let weights := (((c-b) • f).prod ((a-c) • g)).prod ((b-a) • h)
  let add := (U.subtype.coprod W.subtype).coprod Z.subtype
  have relation (x : X) : add (weights x) = 0 := by
    change (c-b) • (x.val.1+a • x.val.2) + (a-c) • (x.val.1+b • x.val.2) +
      (b-a) • (x.val.1+c • x.val.2) = 0
    module
  let into := weights.codRestrict (LinearMap.ker add) relation
  have faithful : Function.Injective into := by
    intro x y same
    have eq := congrArg Subtype.val same
    apply Subtype.ext
    apply pair_evaluation_injective a b ab
    apply Prod.ext
    · exact smul_right_injective V (sub_ne_zero.mpr (Ne.symm bc))
        (congrArg (fun z : (U × W) × Z => z.1.1.val) eq)
    · exact smul_right_injective V (sub_ne_zero.mpr ac)
        (congrArg (fun z : (U × W) × Z => z.1.2.val) eq)
  have bound := LinearMap.finrank_le_finrank_of_injective faithful
  have dims := add.finrank_range_add_finrank_ker
  have image : add.range = (U ⊔ W) ⊔ Z := by
    simp only [add, LinearMap.range_coprod, Submodule.range_subtype]
  rw [image, Module.finrank_prod, Module.finrank_prod] at dims
  have eu := finrank_support_le H E
  have dw := finrank_support_le H D
  have kz := finrank_support_le H K
  change Module.finrank F X + Module.finrank F ((U ⊔ W) ⊔ Z : Submodule F V) ≤ _
  change Module.finrank F U ≤ E.card at eu
  change Module.finrank F W ≤ D.card at dw
  change Module.finrank F Z ≤ K.card at kz
  omega

omit [Fintype ι] [FiniteDimensional F V] in
private theorem intersection_insert [DecidableEq F] (H : (ι → F) →ₗ[F] V)
    (c : F × Finset ι) (s : Finset (F × Finset ι)) :
    markedIntersection H (insert c s) = hitFlat H c.2 c.1 ⊓ markedIntersection H s := by
  simp only [markedIntersection, iInf_subtype, Finset.iInf_insert]

omit [Fintype ι] in
/-- Starting at the anchor flat, each additional necessary marked support
uses at least one of its remaining dimensions. -/
theorem exists_small_extension_of_markedIntersection [DecidableEq F]
    (H : (ι → F) →ₗ[F] V) (anchors s : Finset (F × Finset ι)) :
    ∃ t ⊆ s ∪ anchors, markedIntersection H t = markedIntersection H (s ∪ anchors) ∧
      t.card + Module.finrank F (markedIntersection H (s ∪ anchors)) ≤
        anchors.card + Module.finrank F (markedIntersection H anchors) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact ⟨anchors, Finset.Subset.refl _, rfl, le_rfl⟩
  | insert c s fresh ih =>
    obtain ⟨t, ht, same, size⟩ := ih
    rw [Finset.insert_union]
    by_cases redundant : markedIntersection H (s ∪ anchors) ≤ hitFlat H c.2 c.1
    · rw [intersection_insert, inf_eq_right.mpr redundant]
      exact ⟨t, ht.trans (Finset.subset_insert _ _), same, size⟩
    · have cut : markedIntersection H (insert c (s ∪ anchors)) < markedIntersection H (s ∪ anchors) := by
        rw [intersection_insert]
        exact lt_of_le_of_ne inf_le_right (fun eq => redundant (inf_eq_right.mp eq))
      have drop := Submodule.finrank_lt_finrank_of_lt cut
      refine ⟨insert c t, Finset.insert_subset_insert _ ht, ?_, ?_⟩
      · rw [intersection_insert, intersection_insert, same]
      · have inserted := Finset.card_insert_le c t
        omega

/-- Three distinct anchors compress every further marked system on their
flat. A nonzero final intersection saves one further dimension. -/
theorem exists_small_three_anchor_intersection [DecidableEq F]
    (H : (ι → F) →ₗ[F] V) (E D K : Finset ι) (a b c : F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : Finset (F × Finset ι)) :
    let anchors : Finset (F × Finset ι) := {(a,E), (b,D), (c,K)}
    markedIntersection H (s ∪ anchors) ≠ ⊥ →
    ∃ t ⊆ s ∪ anchors, markedIntersection H t = markedIntersection H (s ∪ anchors) ∧
      t.card + Module.finrank F ((errorSyndromes H E ⊔ errorSyndromes H D) ⊔
        errorSyndromes H K : Submodule F V) ≤ E.card + D.card + K.card + 2 := by
  classical
  intro anchors nonzero
  have anchorFlat : markedIntersection H anchors =
      (hitFlat H E a ⊓ hitFlat H D b) ⊓ hitFlat H K c := by
    simp only [anchors, markedIntersection, iInf_subtype, Finset.iInf_insert, Finset.iInf_singleton,
      inf_assoc]
  have anchorBound : anchors.card ≤ 3 := Finset.card_le_three
  have positive : 0 < Module.finrank F (markedIntersection H (s ∪ anchors)) := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nonzero)
  have anchorDim := finrank_three_hitFlats_add_union_le H E D K a b c ab ac bc
  obtain ⟨t, sub, same, size⟩ := exists_small_extension_of_markedIntersection H anchors s
  rw [anchorFlat] at size
  exact ⟨t, sub, same, by omega⟩

variable [Fintype F]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional F V] in
private theorem survivor_iff (H : (ι → F) →ₗ[F] V) (r : ℕ)
    (X : Submodule F (V × V)) (a : F) :
    a ∈ survivingMarks H r X ↔ ∃ E : Finset ι, E.card ≤ r ∧
      X ≤ hitFlat H E a ∧ ¬ X ≤ directionFlat H E := by
  classical
  simp [survivingMarks]

/-- For any linear code, every bad-challenge budget can be tested on
intersections of at most `2*r+1` marked supports. -/
theorem worstBadCount_le_iff_two_anchor_intersections
    (C : BlockCode ι F) (H : (ι → F) →ₗ[F] V)
    (hker : ∀ w, H w = 0 ↔ C.Codeword w) (onto : Function.Surjective H)
    (r T : ℕ) :
    C.worstBadCount r ≤ T ↔ ∀ conditions : Finset (F × Finset ι),
      conditions.card ≤ 2*r+1 → (∀ c ∈ conditions, c.2.card ≤ r) →
      (survivingMarks H r (markedIntersection H conditions)).card ≤ T := by
  classical
  rw [worstBadCount_le_iff_markedIntersections C H hker onto r T]
  refine ⟨fun test s _ => test s, ?_⟩
  intro test s bounded
  by_contra! excess
  let X := markedIntersection H s
  change T < (survivingMarks H r X).card at excess
  by_cases two : 1 < (survivingMarks H r X).card
  swap
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt excess)
    obtain ⟨E, small, hit, escapes⟩ := (survivor_iff H r X a).mp ha
    let t : Finset (F × Finset ι) := {(a,E)}
    have flat : markedIntersection H t = hitFlat H E a := by
      simp only [t, markedIntersection, iInf_subtype, Finset.iInf_singleton]
    have survivor : a ∈ survivingMarks H r (markedIntersection H t) := by
      rw [flat]
      exact (survivor_iff H r _ a).mpr ⟨E, small, le_rfl, fun h => escapes (hit.trans h)⟩
    have few : t.card ≤ 2*r+1 := by simp [t]
    have supports (c) (hc : c ∈ t) : c.2.card ≤ r := by
      have eq : c = (a,E) := Finset.mem_singleton.mp hc
      exact eq.symm ▸ small
    have safe := test t few supports
    have nonempty := Finset.card_pos.mpr ⟨a, survivor⟩
    omega
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp two
  obtain ⟨E, smallE, hitE, escapes⟩ := (survivor_iff H r X a).mp ha
  obtain ⟨D, smallD, hitD, _⟩ := (survivor_iff H r X b).mp hb
  let anchors : Finset (F × Finset ι) := {(a,E),(b,D)}
  have anchorFlat : markedIntersection H anchors = hitFlat H E a ⊓ hitFlat H D b := by
    simp only [anchors, markedIntersection, iInf_subtype, Finset.iInf_insert, Finset.iInf_singleton]
  have anchorBound : anchors.card ≤ 2 := Finset.card_le_two
  have joined : markedIntersection H (s ∪ anchors) = X := by
    apply le_antisymm
    · exact le_iInf fun c => iInf_le (fun c : ↥(s ∪ anchors) => hitFlat H c.val.2 c.val.1)
        ⟨c.val, Finset.mem_union_left _ c.property⟩
    · apply le_iInf
      rintro ⟨c,hc⟩
      rcases Finset.mem_union.mp hc with old | anchor
      · exact iInf_le (fun c : ↥s => hitFlat H c.val.2 c.val.1) ⟨c,old⟩
      · simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at anchor
        rcases anchor with rfl | rfl
        · exact hitE
        · exact hitD
  have nonzero : X ≠ ⊥ := fun h => escapes (h ▸ bot_le)
  have posDim : 0 < Module.finrank F X := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nonzero)
  have anchorDim := finrank_two_hitFlats_le H E D a b distinct
  obtain ⟨t, subset, same, size⟩ := exists_small_extension_of_markedIntersection H anchors s
  rw [joined] at same size
  rw [anchorFlat] at size
  have tBound : t.card ≤ 2*r+1 := by omega
  have supports (c) (hc : c ∈ t) : c.2.card ≤ r := by
    rcases Finset.mem_union.mp (subset hc) with old | anchor
    · exact bounded c old
    · simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at anchor
      rcases anchor with rfl | rfl
      · exact smallE
      · exact smallD
  have safe := test t tBound supports
  rw [same] at safe
  exact (not_lt_of_ge safe) excess

end ProximityCoding.BlockCode.Syndrome

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode BlockCode.Syndrome

/-- The support-size bound applies to the canonical quotient syndrome of
every prescribed positive-dimension RS code, for every bit budget. -/
theorem pairMCASecureAtBits_iff_two_anchor_intersections
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
    (P : Parameters F ι) (hk : 0 < P.degreeBound) (bits r : ℕ) :
    let H := P.quotientSyndrome hk
    P.toBlockCode.PairMCASecureAtBits bits r ↔ ∀ conditions : Finset (F × Finset ι),
      conditions.card ≤ 2*r+1 → (∀ c ∈ conditions, c.2.card ≤ r) →
      (survivingMarks H r (markedIntersection H conditions)).card ≤ Fintype.card F / 2^bits := by
  let additive := (P.fAdditive_of_degreeBound_pos hk).toFAdditiveCode
  unfold BlockCode.PairMCASecureAtBits
  rw [Nat.mul_comm (2^bits), ← Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ)^bits)]
  exact worstBadCount_le_iff_two_anchor_intersections P.toBlockCode (P.quotientSyndrome hk)
    (quotient_zero_iff additive) (codeSubmodule additive).mkQ_surjective r _

end ProximityCoding.ReedSolomon.Parameters
