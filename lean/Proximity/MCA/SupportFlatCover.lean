module

public import Proximity.MCA.Threshold
public import Proximity.MCA.Syndrome
public import Proximity.Capacity.SubspaceAvoidance
public import Proximity.Capacity.SupportRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # A rank test for simultaneous marked hits

Each support and field element imposes a linear condition on a pair of
syndromes. On the intersection of any collection of these conditions, count
the marks that survive at least one proper direction test. One received
line realizes all surviving marks simultaneously.
-/

set_option autoImplicit false

namespace ProximityCoding.BlockCode.Syndrome

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Even a family of exactly `|F|` proper linear subspaces cannot cover.
Leave one subspace as the direction at infinity and count the remaining
subspaces met by an affine line parallel to that direction. -/
private theorem simultaneousAvoidance {J : Type*} [Fintype F] [Fintype J]
    (U : J → Submodule F V) (proper : ∀ j, U j ≠ ⊤)
    (few : Fintype.card J ≤ Fintype.card F) :
    ∃ x : V, ∀ j, x ∉ U j := by
  classical
  cases isEmpty_or_nonempty J with
  | inl => exact ⟨0, fun j => isEmptyElim j⟩
  | inr inhabited =>
    obtain ⟨j⟩ := inhabited
    let Rest := {i : J // i ≠ j}
    have fewer : Fintype.card Rest < Fintype.card F := by
      have smaller : Fintype.card Rest < Fintype.card J :=
        Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun onto => by obtain ⟨i, hi⟩ := onto j; exact i.property hi)
      omega
    obtain ⟨y, hy⟩ := exists_outside_subspaces (fun i : Rest => U i.1) (fun i => proper i) fewer
    by_contra! covers
    obtain ⟨i, hiy⟩ := covers y
    have hyj : y ∈ U j := by
      by_cases h : i = j
      · simpa [h] using hiy
      · exact False.elim (hy ⟨i,h⟩ hiy)
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ U j := by
      by_contra! all
      exact proper j (top_unique fun v _ => all v)
    have hits (t : F) : ∃ i : Rest, x + t • y ∈ U i.1 := by
      obtain ⟨i, inside⟩ := covers (x + t • y)
      refine ⟨⟨i, ?_⟩, inside⟩
      rintro rfl
      exact hx (((U i).add_mem_iff_left ((U i).smul_mem t hyj)).mp inside)
    choose f hf using hits
    have faithful : Function.Injective f := by
      intro t s eq
      by_contra ne
      have h₂ : x + s • y ∈ U (f t).1 := eq ▸ hf s
      have diff := (U (f t).1).sub_mem (hf t) h₂
      have simplified : (t-s) • y ∈ U (f t).1 := by
        simpa only [sub_smul, add_sub_add_left_eq_sub] using diff
      exact hy (f t) (((U (f t).1).smul_mem_iff (sub_ne_zero.mpr ne)).mp simplified)
    exact (not_le_of_gt fewer) (Fintype.card_le_of_injective f faithful)

/-- Closed incidence of a marked challenge with an allowed error support. -/
def hitFlat (H : (ι → F) →ₗ[F] V) (E : Finset ι) (γ : F) : Submodule F (V × V) :=
  (errorSyndromes H E).comap (LinearMap.fst F V V + γ • LinearMap.snd F V V)

/-- Direction syndromes in the error space give a whole-line containment
once the marked hit equation holds. -/
def directionFlat (H : (ι → F) →ₗ[F] V) (E : Finset ι) : Submodule F (V × V) :=
  (errorSyndromes H E).comap (LinearMap.snd F V V)

/-- The common solution space of a finite system of marked supports. -/
def markedIntersection (H : (ι → F) →ₗ[F] V) (conditions : Finset (F × Finset ι)) :
    Submodule F (V × V) :=
  ⨅ c : ↥conditions, hitFlat H c.val.2 c.val.1

variable [Fintype F]

/-- A mark survives when one support contains its entire hit image
on the flat and does not contain every direction image. -/
noncomputable def survivingMarks (H : (ι → F) →ₗ[F] V) (r : ℕ)
    (X : Submodule F (V × V)) : Finset F := by
  classical
  exact Finset.univ.filter fun γ => ∃ E : Finset ι, E.card ≤ r ∧
    X ≤ hitFlat H E γ ∧ ¬ X ≤ directionFlat H E

private theorem mem_survivingMarks (H : (ι → F) →ₗ[F] V) (r : ℕ)
    (X : Submodule F (V × V)) (γ : F) :
    γ ∈ survivingMarks H r X ↔ ∃ E : Finset ι, E.card ≤ r ∧
      X ≤ hitFlat H E γ ∧ ¬ X ≤ directionFlat H E := by
  classical
  simp [survivingMarks]

variable [Fintype ι] [DecidableEq ι]

/-- Distinct marks on different support charts have a common realized line,
even when all field elements survive on the flat. -/
theorem exists_line_realizing_survivingMarks
    (C : BlockCode ι F) (H : (ι → F) →ₗ[F] V)
    (hker : ∀ w, H w = 0 ↔ C.Codeword w) (onto : Function.Surjective H)
    (r : ℕ) (X : Submodule F (V × V)) :
    ∃ L : AffineLine ι F, (H L.base,H L.direction) ∈ X ∧
      survivingMarks H r X ⊆ C.badChallengeSet r L := by
  classical
  let J := ↥(survivingMarks H r X)
  have h (g : J) := (mem_survivingMarks H r X g.val).mp g.property
  choose E bounded hit escapes using h
  let forbidden (g : J) := (directionFlat H (E g)).comap X.subtype
  have proper (g : J) : forbidden g ≠ ⊤ := by
    intro all
    apply escapes g
    intro p hp
    have mem : (⟨p,hp⟩ : X) ∈ forbidden g := by rw [all]; trivial
    exact mem
  have few : Fintype.card J ≤ Fintype.card F := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨p, outside⟩ := simultaneousAvoidance forbidden proper few
  obtain ⟨b, hb⟩ := onto p.val.1
  obtain ⟨v, hv⟩ := onto p.val.2
  refine ⟨⟨b,v⟩, ?_, ?_⟩
  · simp [hb,hv]
  · intro g hg
    let j : J := ⟨g,hg⟩
    apply (mem_badChallengeSet_iff C H hker r _ g).mpr
    refine ⟨E j, bounded j, ?_, ?_⟩
    · change H b + g • H v ∈ _
      rw [hb,hv]
      exact hit j p.property
    · change ¬ (H b ∈ _ ∧ H v ∈ _)
      rw [hb,hv]
      exact fun inc => outside j inc.2

/-- For each received line the intersection of one actual support equation
per bad mark recovers all of its marks in the rank test. -/
theorem exists_markedIntersection_of_line
    (C : BlockCode ι F) (H : (ι → F) →ₗ[F] V)
    (hker : ∀ w, H w = 0 ↔ C.Codeword w) (r : ℕ) (L : AffineLine ι F) :
    ∃ conditions : Finset (F × Finset ι), (∀ c ∈ conditions, c.2.card ≤ r) ∧
      C.badChallengeSet r L ⊆ survivingMarks H r (markedIntersection H conditions) := by
  classical
  let J := ↥(C.badChallengeSet r L)
  have witness (g : J) := (mem_badChallengeSet_iff C H hker r L g.val).mp g.property
  choose E bounded hit proper using witness
  let conditions := Finset.univ.image fun g : J => (g.val, E g)
  let X := markedIntersection H conditions
  have member (g : J) : (g.val, E g) ∈ conditions := Finset.mem_image_of_mem _ (Finset.mem_univ g)
  have line_mem : (H L.base, H L.direction) ∈ X := by
    apply (Submodule.mem_iInf _).mpr
    rintro ⟨c, hc⟩
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
    exact hit g
  refine ⟨conditions, ?_, ?_⟩
  · intro c hc
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
    exact bounded g
  · intro g hg
    let j : J := ⟨g,hg⟩
    refine (mem_survivingMarks H r X g).mpr ⟨E j, bounded j, ?_, ?_⟩
    · exact iInf_le (fun c : ↥conditions => hitFlat H c.val.2 c.val.1) ⟨(g,E j),member j⟩
    · intro contains
      have direction : H L.direction ∈ errorSyndromes H (E j) := contains line_mem
      have base : H L.base ∈ errorSyndromes H (E j) :=
        ((errorSyndromes H (E j)).add_mem_iff_left ((errorSyndromes H (E j)).smul_mem g direction)).mp (hit j)
      exact proper j ⟨base,direction⟩

/-- Exact uniform MCA budget test using only inclusions between finite
intersections of marked support flats and the hit and direction flats. -/
theorem worstBadCount_le_iff_markedIntersections
    (C : BlockCode ι F) (H : (ι → F) →ₗ[F] V)
    (hker : ∀ w, H w = 0 ↔ C.Codeword w) (onto : Function.Surjective H)
    (r T : ℕ) :
    C.worstBadCount r ≤ T ↔ ∀ conditions : Finset (F × Finset ι),
      (∀ c ∈ conditions, c.2.card ≤ r) →
      (survivingMarks H r (markedIntersection H conditions)).card ≤ T := by
  rw [C.worstBadCount_le_iff]
  constructor
  · intro uniform conditions _
    obtain ⟨L, _, sub⟩ := exists_line_realizing_survivingMarks C H hker onto r (markedIntersection H conditions)
    exact (Finset.card_le_card sub).trans (uniform L)
  · intro counts L
    obtain ⟨conditions, bounded, sub⟩ := exists_markedIntersection_of_line C H hker r L
    exact (Finset.card_le_card sub).trans (counts conditions bounded)

omit [Fintype F] [Fintype ι] in
private theorem markedIntersection_insert [DecidableEq F]
    (H : (ι → F) →ₗ[F] V) (c : F × Finset ι) (s : Finset (F × Finset ι)) :
    markedIntersection H (insert c s) = hitFlat H c.2 c.1 ⊓ markedIntersection H s := by
  simp only [markedIntersection, iInf_subtype, Finset.iInf_insert]

omit [Fintype F] [Fintype ι] in
/-- Discard any marked condition that leaves the intersection unchanged.
Every retained condition lowers its dimension by at least one. -/
theorem exists_small_markedIntersection [FiniteDimensional F V]
    (H : (ι → F) →ₗ[F] V) (s : Finset (F × Finset ι)) :
    ∃ t ⊆ s, markedIntersection H t = markedIntersection H s ∧
      t.card + Module.finrank F (markedIntersection H s) ≤ 2 * Module.finrank F V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, rfl, ?_⟩
    simpa [Module.finrank_prod, two_mul] using (markedIntersection H ∅).finrank_le
  | insert c s fresh ih =>
    obtain ⟨t, ht, same, size⟩ := ih
    by_cases redundant : markedIntersection H s ≤ hitFlat H c.2 c.1
    · refine ⟨t, ht.trans (Finset.subset_insert _ _), ?_, ?_⟩
      · rwa [markedIntersection_insert, inf_eq_right.mpr redundant]
      · rwa [markedIntersection_insert, inf_eq_right.mpr redundant]
    · have cut : markedIntersection H (insert c s) < markedIntersection H s := by
        rw [markedIntersection_insert]
        exact lt_of_le_of_ne inf_le_right (fun eq => redundant (inf_eq_right.mp eq))
      have drop := Submodule.finrank_lt_finrank_of_lt cut
      refine ⟨insert c t, Finset.insert_subset_insert _ ht, ?_, ?_⟩
      · rw [markedIntersection_insert, markedIntersection_insert, same]
      · rw [Finset.card_insert_of_notMem (fun hc => fresh (ht hc))]
        omega

/-- All violating patterns occur on a nonzero intersection. In syndrome
dimension R the uniform test can therefore use at most 2R−1 conditions. -/
theorem worstBadCount_le_iff_small_markedIntersections [FiniteDimensional F V]
    (C : BlockCode ι F) (H : (ι → F) →ₗ[F] V)
    (hker : ∀ w, H w = 0 ↔ C.Codeword w) (onto : Function.Surjective H)
    (r T : ℕ) :
    C.worstBadCount r ≤ T ↔ ∀ conditions : Finset (F × Finset ι),
      conditions.card ≤ 2 * Module.finrank F V - 1 →
      (∀ c ∈ conditions, c.2.card ≤ r) →
      (survivingMarks H r (markedIntersection H conditions)).card ≤ T := by
  classical
  rw [worstBadCount_le_iff_markedIntersections C H hker onto r T]
  refine ⟨fun test s _ => test s, ?_⟩
  intro test s bounded
  obtain ⟨t, ht, same, size⟩ := exists_small_markedIntersection H s
  by_cases empty : survivingMarks H r (markedIntersection H s) = ∅
  · simp [empty]
  · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨E, _, _, escapes⟩ := (mem_survivingMarks _ _ _ _).mp hg
    have nonzero : markedIntersection H s ≠ ⊥ := fun h => escapes (h ▸ bot_le)
    have positive : 0 < Module.finrank F (markedIntersection H s) := by
      simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nonzero)
    rw [← same]
    exact test t (by omega) (fun c hc => bounded c (ht hc))

end ProximityCoding.BlockCode.Syndrome

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode BlockCode.Syndrome

/-- For a prescribed RS code, testing the bit budget at a count radius uses
its canonical parity quotient and the finite family of support intersections. -/
theorem pairMCASecureAtBits_iff_small_markedIntersections
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
    (P : Parameters F ι) (hk : 0 < P.degreeBound) (bits r : ℕ) :
    let H := P.quotientSyndrome hk
    P.toBlockCode.PairMCASecureAtBits bits r ↔ ∀ conditions : Finset (F × Finset ι),
      conditions.card ≤ 2 * Module.finrank F ((ι → F) ⧸
        codeSubmodule (P.fAdditive_of_degreeBound_pos hk).toFAdditiveCode) - 1 →
      (∀ c ∈ conditions, c.2.card ≤ r) →
      (survivingMarks H r (markedIntersection H conditions)).card ≤ Fintype.card F / 2^bits := by
  let additive := (P.fAdditive_of_degreeBound_pos hk).toFAdditiveCode
  unfold BlockCode.PairMCASecureAtBits
  rw [Nat.mul_comm (2^bits), ← Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ)^bits)]
  exact worstBadCount_le_iff_small_markedIntersections P.toBlockCode (P.quotientSyndrome hk)
    (quotient_zero_iff additive) (codeSubmodule additive).mkQ_surjective _ _

end ProximityCoding.ReedSolomon.Parameters
