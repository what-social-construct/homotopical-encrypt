module

public import Proximity.MCA.AnchoredEliminant
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

/-! # Polynomial certificates for a fixed family of MCA supports -/

set_option autoImplicit false

namespace ProximityCoding.BlockCode.MCAChart

open MvPolynomial

variable {F ι τ κ : Type*} [Field F] [Fintype ι]

/-- The affine line, distinct challenge parameters, and witnesses to the open
conditions of a chart. -/
inductive Variable (ι τ : Type*)
  | base : ι → Variable ι τ
  | direction : ι → Variable ι τ
  | challenge : τ → Variable ι τ
  | distinctInverse : τ → τ → Variable ι τ
  | pivotInverse : τ → Variable ι τ

/-- Polynomial coordinates for a linear agreement check. -/
noncomputable def linearForm
    (check : Word ι F →ₗ[F] F) (coord : ι → Variable ι τ) :
    MvPolynomial (Variable ι τ) F := by
  classical
  exact ∑ i, C (check (Pi.single i 1)) * X (coord i)

private theorem eval_linearForm
    (check : Word ι F →ₗ[F] F) (coord : ι → Variable ι τ)
    (x : Variable ι τ → F) :
    aeval x (linearForm check coord) = check (fun i => x (coord i)) := by
  classical
  simp only [linearForm, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_X]
  calc
    _ = ∑ i, check (Pi.single i (x (coord i))) := by
      apply Finset.sum_congr rfl
      intro i _
      have single : Pi.single i (x (coord i)) = x (coord i) • Pi.single i (1 : F) := by
        simpa only [smul_eq_mul, mul_one] using (Pi.single_smul' i (x (coord i)) (1 : F))
      rw [single, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [← map_sum, LinearMap.sum_single_apply]

/-- For each support, impose scalar agreement and invert one nonzero row of
the direction's check. Invert every challenge difference. -/
noncomputable def equations
    (checks : τ → κ → Word ι F →ₗ[F] F) (pivot : τ → κ) :
    Set (MvPolynomial (Variable ι τ) F) :=
  Set.range (fun a : τ × κ =>
    linearForm (checks a.1 a.2) Variable.base +
      X (Variable.challenge a.1) * linearForm (checks a.1 a.2) Variable.direction) ∪
  Set.range (fun a : τ =>
    X (Variable.pivotInverse a) * linearForm (checks a (pivot a)) Variable.direction - 1) ∪
  Set.range (fun a : {p : τ × τ // p.1 ≠ p.2} =>
    X (Variable.distinctInverse a.val.1 a.val.2) *
      (X (Variable.challenge a.val.1) - X (Variable.challenge a.val.2)) - 1)

private theorem satisfies_equations_iff
    (checks : τ → κ → Word ι F →ₗ[F] F) (pivot : τ → κ) (x : Variable ι τ → F) :
    (∀ p ∈ equations checks pivot, aeval x p = 0) ↔
      (∀ a j, checks a j (fun i =>
        x (Variable.base i) + x (Variable.challenge a) * x (Variable.direction i)) = 0) ∧
      (∀ a, x (Variable.pivotInverse a) *
        checks a (pivot a) (fun i => x (Variable.direction i)) = 1) ∧
      (∀ a b : τ, a ≠ b → x (Variable.distinctInverse a b) *
        (x (Variable.challenge a) - x (Variable.challenge b)) = 1) := by
  simp only [equations, Set.forall_mem_union, Set.forall_mem_range, Prod.forall, Subtype.forall,
    map_add, map_mul, map_sub, map_one, aeval_X, eval_linearForm, sub_eq_zero]
  constructor
  · rintro ⟨⟨hclose, hpivot⟩, hdifferent⟩
    exact ⟨fun a j => by
      change checks a j ((fun i => x (Variable.base i)) +
        x (Variable.challenge a) • (fun i => x (Variable.direction i))) = 0
      simpa only [map_add, map_smul, smul_eq_mul] using hclose a j,
      hpivot, hdifferent⟩
  · rintro ⟨hclose, hpivot, hdifferent⟩
    refine ⟨⟨fun a j => ?_, hpivot⟩, hdifferent⟩
    have h := hclose a j
    change checks a j ((fun i => x (Variable.base i)) +
      x (Variable.challenge a) • (fun i => x (Variable.direction i))) = 0 at h
    simpa only [map_add, map_smul, smul_eq_mul] using h

/-- A solution on one of the pivot charts is exactly a line with distinct
challenges bad on the specified supports. The linear forms specify the scalar
agreement checks outside each support. -/
theorem exists_solution_iff [DecidableEq ι]
    (C : BlockCode ι F) (E : τ → Finset ι)
    (checks : τ → κ → Word ι F →ₗ[F] F)
    (checks_exact : ∀ a w, (∀ j, checks a j w = 0) ↔
      C.CloseOnSet w (Finset.univ \ E a)) :
    (∃ (pivot : τ → κ) (x : Variable ι τ → F),
      ∀ p ∈ equations checks pivot, aeval x p = 0) ↔
    ∃ (L : AffineLine ι F) (γ : τ → F), Function.Injective γ ∧
      ∀ a, C.BadOnSet L (γ a) (Finset.univ \ E a) := by
  classical
  have pairClose (L : AffineLine ι F) (S : Finset ι) :
      C.PairCloseOnSet L S ↔ C.CloseOnSet L.base S ∧ C.CloseOnSet L.direction S := by
    rw [BlockCode.pairCloseOnSet_iff]
    constructor
    · rintro ⟨p, valid, agrees⟩
      exact ⟨⟨fun i => p i 0, valid 0, fun i hi => by
        simpa only [pairWord_zero] using congrFun (agrees i hi) 0⟩,
        ⟨fun i => p i 1, valid 1, fun i hi => by
          simpa only [pairWord_one] using congrFun (agrees i hi) 1⟩⟩
    · rintro ⟨⟨b, hb, fitb⟩, ⟨d, hd, fitd⟩⟩
      refine ⟨fun i j => if j = 0 then b i else d i, ?_, ?_⟩
      · intro j
        fin_cases j <;> simp [hb, hd]
      · intro i hi
        funext j
        fin_cases j
        · simpa [pairWord_zero] using fitb i hi
        · simpa [pairWord_one] using fitd i hi
  constructor
  · rintro ⟨pivot, x, solution⟩
    obtain ⟨hits, proper, different⟩ := (satisfies_equations_iff checks pivot x).mp solution
    let L : AffineLine ι F := ⟨fun i => x (Variable.base i), fun i => x (Variable.direction i)⟩
    let γ : τ → F := fun a => x (Variable.challenge a)
    refine ⟨L, γ, ?_, fun a => ⟨(checks_exact a _).mp (hits a), ?_⟩⟩
    · intro a b equal
      by_contra unequal
      have h := different a b unequal
      change x (Variable.distinctInverse a b) * (γ a - γ b) = 1 at h
      simp [equal] at h
    · intro both
      have zero := (checks_exact a _).mpr ((pairClose L _).mp both).2 (pivot a)
      have h := proper a
      change x (Variable.pivotInverse a) * checks a (pivot a) L.direction = 1 at h
      simp [zero] at h
  · rintro ⟨L, γ, injective, hits⟩
    have proper (a : τ) : ∃ j, checks a j L.direction ≠ 0 := by
      by_contra! zero
      have sumZero := (checks_exact a _).mpr (hits a).1
      have baseZero (j : κ) : checks a j L.base = 0 := by
        have h := sumZero j
        change checks a j (L.base + γ a • L.direction) = 0 at h
        simpa only [map_add, map_smul, zero j, smul_zero, add_zero] using h
      exact (hits a).2 ((pairClose L _).mpr
        ⟨(checks_exact a _).mp baseZero, (checks_exact a _).mp zero⟩)
    choose pivot nonzero using proper
    let x : Variable ι τ → F
      | .base i => L.base i
      | .direction i => L.direction i
      | .challenge a => γ a
      | .distinctInverse a b => (γ a - γ b)⁻¹
      | .pivotInverse a => (checks a (pivot a) L.direction)⁻¹
    refine ⟨pivot, x, (satisfies_equations_iff checks pivot x).mpr ⟨?_, ?_, ?_⟩⟩
    · exact fun a => (checks_exact a _).mpr (hits a).1
    · exact fun a => inv_mul_cancel₀ (nonzero a)
    · exact fun a b different => inv_mul_cancel₀ (sub_ne_zero.mpr (injective.ne different))

/-- Adding field equations keeps exactly the solutions over the challenge
field when the system is considered over an algebraic closure. -/
def overField {σ : Type*} [Fintype F] (system : Set (MvPolynomial σ F)) :
    Set (MvPolynomial σ F) :=
  system ∪ Set.range (fun i : σ => X i ^ Fintype.card F - X i)

/-- Every solution over the challenge field satisfies its field equations. -/
theorem satisfies_overField_iff {σ : Type*} [Fintype F]
    (system : Set (MvPolynomial σ F)) (x : σ → F) :
    (∀ p ∈ overField system, aeval x p = 0) ↔ ∀ p ∈ system, aeval x p = 0 := by
  constructor
  · exact fun solutions p hp => solutions p (Or.inl hp)
  · intro solutions p hp
    rcases hp with hp | ⟨i, rfl⟩
    · exact solutions p hp
    · simp only [map_sub, map_pow, aeval_X, FiniteField.pow_card, sub_self]

/-- Ideal membership of one rejects any solution. The certificate may use
the finite-field equations in addition to the original chart equations. -/
theorem no_solution_of_unit {σ : Type*} [Fintype F]
    {system : Set (MvPolynomial σ F)} (unit : 1 ∈ Ideal.span (overField system)) :
    ¬ ∃ x : σ → F, ∀ p ∈ system, aeval x p = 0 := by
  rintro ⟨x, h⟩
  have included : Ideal.span (overField system) ≤ RingHom.ker (aeval x).toRingHom :=
    Ideal.span_le.mpr ((satisfies_overField_iff system x).mpr h)
  have zero := included unit
  change aeval x (1 : MvPolynomial σ F) = 0 at zero
  simp at zero

private theorem exists_algebraMap_eq_of_pow_card
    {K : Type*} [Field K] [Algebra F K] [Fintype F] (x : K)
    (fixed : x ^ Fintype.card F = x) : ∃ a : F, algebraMap F K a = x := by
  let h : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
  have degree := FiniteField.X_pow_card_sub_X_natDegree_eq F
    (p := Fintype.card F) Fintype.one_lt_card
  have rootCount : h.roots.card = h.natDegree := by
    change (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).roots.card =
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).natDegree
    rw [FiniteField.roots_X_pow_card_sub_X, degree, ← Finset.card_def, Finset.card_univ]
  have mapped : h.map (algebraMap F K) = Polynomial.X ^ Fintype.card F - Polynomial.X := by
    simp [h]
  have root : x ∈ (h.map (algebraMap F K)).roots := by
    rw [mapped, Polynomial.mem_roots
      (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)]
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using fixed
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (algebraMap F K).injective rootCount] at root
  obtain ⟨a, _, same⟩ := Multiset.mem_map.mp root
  exact ⟨a, same⟩

/-- The unit-ideal test with field equations decides existence over the
challenge field itself. -/
theorem exists_solution_overField_iff {σ : Type*} [Finite σ] [Fintype F]
    (system : Set (MvPolynomial σ F)) :
    (∃ x : σ → F, ∀ p ∈ system, aeval x p = 0) ↔ 1 ∉ Ideal.span (overField system) := by
  constructor
  · intro solution unit
    exact no_solution_of_unit unit solution
  · intro proper
    let I := Ideal.span (overField system)
    have notTop : I ≠ ⊤ := I.ne_top_iff_one.mpr proper
    obtain ⟨M, maximal, included⟩ := I.exists_le_maximal notTop
    obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure F) maximal
    have vanishes (p : MvPolynomial σ F) (hp : p ∈ overField system) : aeval y p = 0 :=
      (mem_vanishingIdeal_singleton_iff y p).mp (hy ▸ included (Ideal.subset_span hp))
    have fixed (i : σ) : y i ^ Fintype.card F = y i := by
      have hp := vanishes _ (Or.inr (Set.mem_range_self i) :
        X i ^ Fintype.card F - X i ∈ overField system)
      simpa only [map_sub, map_pow, aeval_X, sub_eq_zero] using hp
    choose x hx using fun i => exists_algebraMap_eq_of_pow_card (y i) (fixed i)
    refine ⟨x, fun p hp => (algebraMap F (AlgebraicClosure F)).injective ?_⟩
    have commute := comp_aeval_apply x (Algebra.ofId F (AlgebraicClosure F)) p
    change algebraMap F (AlgebraicClosure F) (aeval x p) =
      aeval (fun i => algebraMap F (AlgebraicClosure F) (x i)) p at commute
    rw [map_zero, commute]
    simpa only [hx] using vanishes p (Or.inl hp : p ∈ overField system)

/-- A unit-ideal certificate on every pivot chart for every family of
T+1 allowed supports certifies the worst bad-challenge count T. -/
theorem worstBadCount_le_of_unit_charts [Fintype F] [DecidableEq ι]
    (C : BlockCode ι F) (r T : ℕ)
    (checks : Finset ι → κ → Word ι F →ₗ[F] F)
    (checks_exact : ∀ E w, (∀ j, checks E j w = 0) ↔
      C.CloseOnSet w (Finset.univ \ E))
    (excluded : ∀ (E : Fin (T + 1) → Finset ι), (∀ a, (E a).card ≤ r) →
      ∀ pivot : Fin (T + 1) → κ, 1 ∈ Ideal.span (overField
        (equations (fun a => checks (E a)) pivot))) :
    C.worstBadCount r ≤ T := by
  classical
  apply (C.worstBadCount_le_iff r T).mpr
  intro L
  by_contra! exceeds
  let B := C.badChallengeSet r L
  have enough : Fintype.card (Fin (T + 1)) ≤ Fintype.card ↥B := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Nat.succ_le_of_lt exceeds
  obtain ⟨labels⟩ := Function.Embedding.nonempty_of_card_le enough
  let γ (a : Fin (T + 1)) : F := (labels a).val
  have witness (a : Fin (T + 1)) : ∃ E : Finset ι, E.card ≤ r ∧
      C.BadOnSet L (γ a) (Finset.univ \ E) := by
    obtain ⟨S, size, bad⟩ := (C.mem_badChallengeSet r L (γ a)).mp (labels a).property
    refine ⟨Finset.univ \ S, ?_, ?_⟩
    · have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ] at count
      unfold LargeAgreementSet at size
      omega
    · have complement : Finset.univ \ (Finset.univ \ S) = S := by ext i; simp
      rwa [complement]
  choose E size bad using witness
  obtain ⟨pivot, x, solution⟩ := (exists_solution_iff C E
    (fun a => checks (E a)) (fun a => checks_exact (E a))).mpr
    ⟨L, γ, Subtype.val_injective.comp labels.injective, bad⟩
  exact no_solution_of_unit (excluded E size pivot) ⟨x, solution⟩

/-- A polynomial identity in each rational chart ideal bounds the number of
additional challenges on one line. The charts must cover every residual
mark; several witnesses or charts may represent the same mark. -/
theorem finrank_anchoredHitCocycles_le_of_chart_ideals
    [Fintype F] [DecidableEq F] [DecidableEq ι] {J : Type*} {σ : J → Type*}
    (C : BlockCode ι F) (r : ℕ) (line : AffineLine ι F) (anchors : Finset F)
    (system : (j : J) → Set (MvPolynomial (σ j) F))
    (mark : (j : J) → MvPolynomial (σ j) F)
    (covers : ∀ γ ∈ C.anchoredResidualHitCover r line anchors,
      ∃ (j : J) (x : σ j → F), (∀ f ∈ system j, aeval x f = 0) ∧ aeval x (mark j) = γ)
    {p : Polynomial F} (nonzero : p ≠ 0)
    (certificate : ∀ j, Polynomial.aeval (mark j) p ∈ Ideal.span (overField (system j))) :
    Module.finrank F (C.anchoredHitCocycles r line anchors) ≤ p.natDegree := by
  apply C.finrank_anchoredHitCocycles_le_natDegree_of_vanishing r line anchors nonzero
  intro γ hit
  obtain ⟨j, x, solution, rfl⟩ := covers γ hit
  have vanishes : Ideal.span (overField (system j)) ≤ RingHom.ker (aeval x).toRingHom :=
    Ideal.span_le.mpr ((satisfies_overField_iff (system j) x).mpr solution)
  have zero := vanishes (certificate j)
  change aeval x (Polynomial.aeval (mark j) p) = 0 at zero
  rw [← Polynomial.aeval_algHom_apply (aeval x)] at zero
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval] using zero

end ProximityCoding.BlockCode.MCAChart
