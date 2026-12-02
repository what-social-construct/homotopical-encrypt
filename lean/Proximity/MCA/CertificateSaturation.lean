module

public import Proximity.MCA.Pair
public import Proximity.Capacity.SubspaceAvoidance

@[expose] public section

/-! # Attaining the compressed-certificate count at the last agreement shell

This formalizes the RS endpoint construction of Sunghyeon Jo, “Reed–Solomon
Mutual Correlated Agreement Beyond the Johnson Radius,” Theorem 4.3
(IACR ePrint 2026/1432), allowing an arbitrary selected certificate family.

The degree-`k` interpolation coefficient on a `(k+1)`-set is a linear
functional supported on precisely that set. With the monomial direction
`X^k`, the negative of the functional on the base is a bad challenge.
Avoiding collisions realizes every selected certificate at a distinct mark.
-/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon.Parameters

open Finset Polynomial BlockCode

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private noncomputable def certificateRow (P : Parameters F ι) (S : Finset ι) :
    (ι → F) →ₗ[F] F := (lcoeff F P.degreeBound).comp (Lagrange.interpolate S P.domain.point)

private theorem certificateRow_injective (P : Parameters F ι) {S T : Finset ι}
    (hs : S.card = P.degreeBound + 1) (ht : T.card = P.degreeBound + 1)
    (different : S ≠ T) : certificateRow P S ≠ certificateRow P T := by
  classical
  have outside : ¬ S ⊆ T := fun sub => different (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨i, hi, notT⟩ := Finset.not_subset.mp outside
  let w : ι → F := fun j => if j = i then 1 else 0
  have spikes : Lagrange.interpolate S P.domain.point w = Lagrange.basis S P.domain.point i := by
    simp [Lagrange.interpolate_apply, w, hi, apply_ite]
  have vanishes : Lagrange.interpolate T P.domain.point w = 0 := by
    simp [Lagrange.interpolate_apply, w, notT, apply_ite]
  intro same
  have zero := LinearMap.congr_fun same w
  change (Lagrange.interpolate S P.domain.point w).coeff P.degreeBound =
    (Lagrange.interpolate T P.domain.point w).coeff P.degreeBound at zero
  have degree : (Lagrange.basis S P.domain.point i).natDegree = P.degreeBound := by
    rw [Lagrange.natDegree_basis P.domain.injective_point.injOn hi, hs]; omega
  rw [spikes, vanishes, coeff_zero, ← degree, coeff_natDegree] at zero
  exact (leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero P.domain.injective_point.injOn hi)) zero

private theorem certificateRow_zero_iff (P : Parameters F ι) (hk : 0 < P.degreeBound)
    (S : Finset ι) (hs : S.card = P.degreeBound + 1) (w : ι → F) :
    certificateRow P S w = 0 ↔ P.toBlockCode.CloseOnSet w S := by
  let p := Lagrange.interpolate S P.domain.point w
  have deg : p.degree < (S.card : WithBot ℕ) := Lagrange.degree_interpolate_lt w P.domain.injective_point.injOn
  change p.coeff P.degreeBound = 0 ↔ _
  constructor
  · intro zero
    have low : p.natDegree < P.degreeBound := by
      by_cases h : p = 0
      · simpa [h] using hk
      have bound := (natDegree_lt_iff_degree_lt h).2 deg
      by_contra! high
      have eqn : P.degreeBound = p.natDegree := by omega
      rw [eqn, coeff_natDegree] at zero
      exact (leadingCoeff_ne_zero.mpr h) zero
    exact ⟨fun i => p.eval (P.domain.point i), ⟨p, low, fun _ => rfl⟩,
      fun i hi => (Lagrange.eval_interpolate_at_node w P.domain.injective_point.injOn hi).symm⟩
  · rintro ⟨c, ⟨f, low, values⟩, agrees⟩
    have small : f.degree < (S.card : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show f.natDegree < S.card by omega))
    have eqn : f = p := Lagrange.eq_interpolate_of_eval_eq w P.domain.injective_point.injOn small
      (fun i hi => (values i).symm.trans (agrees i hi).symm)
    rw [← eqn]
    exact coeff_eq_zero_of_natDegree_lt low

private theorem certificateRow_direction (P : Parameters F ι) (S : Finset ι)
    (hs : S.card = P.degreeBound + 1) :
    certificateRow P S (fun i => P.domain.point i ^ P.degreeBound) = 1 := by
  have small : (X ^ P.degreeBound : F[X]).degree < (S.card : WithBot ℕ) := by
    rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (show P.degreeBound < S.card by omega)
  have same := Lagrange.eq_interpolate (f := (X ^ P.degreeBound : F[X]))
    P.domain.injective_point.injOn small
  change (Lagrange.interpolate S P.domain.point _).coeff P.degreeBound = 1
  simpa using congrArg (fun p : F[X] => p.coeff P.degreeBound) same.symm

private theorem certificate_mark_bad (P : Parameters F ι) (hk : 0 < P.degreeBound)
    (S : Finset ι) (hs : S.card = P.degreeBound + 1) (b : ι → F) :
    P.toBlockCode.BadOnSet ⟨b, fun i => P.domain.point i ^ P.degreeBound⟩
      (-(certificateRow P S b)) S := by
  let v := fun i => P.domain.point i ^ P.degreeBound
  let g := -(certificateRow P S b)
  let L : AffineLine ι F := ⟨b, v⟩
  have mono : certificateRow P S v = 1 := certificateRow_direction P S hs
  change P.toBlockCode.BadOnSet L g S
  constructor
  · apply (certificateRow_zero_iff P hk S hs _).mp
    change certificateRow P S (b + g • v) = 0
    simp [map_add, map_smul, mono, g]
  · rintro ⟨c, valid, fits⟩
    have close : P.toBlockCode.CloseOnSet v S :=
      ⟨fun i => c i 1, valid 1, fun i hi => congrFun (fits i hi) (1 : Fin 2)⟩
    have zero := (certificateRow_zero_iff P hk S hs v).mpr close
    exact zero_ne_one (zero.symm.trans mono)

variable [Fintype F]

/-- An input separates any finite family of distinct linear forms when
there are fewer unordered pairs than field elements. -/
private theorem separates_rows {W J : Type*} [AddCommGroup W] [Module F W] [Fintype J]
    (row : J → W →ₗ[F] F) (faithful : Function.Injective row)
    (room : (Fintype.card J).choose 2 < Fintype.card F) :
    ∃ b : W, Function.Injective fun j => row j b := by
  classical
  let pairs := (univ : Finset J).powersetCard 2
  have endpoints (p : ↥pairs) : ∃ a b : J, a ≠ b ∧ p.val = {a,b} :=
    card_eq_two.mp (mem_powersetCard.mp p.property).2
  choose left right apart covers using endpoints
  let U (p : ↥pairs) := LinearMap.ker (row (left p) - row (right p))
  have proper (p : ↥pairs) : U p ≠ ⊤ := by
    have different : row (left p) ≠ row (right p) := fun eq => apart p (faithful eq)
    simpa [U, LinearMap.ker_eq_top, sub_eq_zero] using different
  have few : Fintype.card ↥pairs < Fintype.card F := by simpa [pairs] using room
  obtain ⟨b, hb⟩ := exists_outside_subspaces U proper few
  refine ⟨b, ?_⟩
  intro i j same
  by_contra diff
  let p : ↥pairs := ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, by simp [diff]⟩⟩
  have endpoints' : ({i,j} : Finset J) = {left p,right p} := covers p
  have mems (x : J) (hx : x = left p ∨ x = right p) : x = i ∨ x = j := by
    simpa using (show x ∈ ({i,j} : Finset J) from endpoints' ▸ (by simp [hx]))
  have leftIn := mems (left p) (Or.inl rfl)
  have rightIn := mems (right p) (Or.inr rfl)
  apply hb p
  change row (left p) b - row (right p) b = 0
  rcases leftIn with l | l <;> rcases rightIn with r | r <;> simp [l,r,same]

/-- Any selected family of certificates is realized with distinct affine
marks on their specified supports, with common direction given by the
evaluation of the degree-`k` monomial. -/
theorem exists_line_for_certificate_family (P : Parameters F ι)
    (positive : 0 < P.degreeBound) (A : Finset (Finset ι))
    (cardSet : ∀ s : ↥A, s.val.card = P.degreeBound + 1)
    (room : A.card.choose 2 < Fintype.card F) :
    ∃ (b : ι → F) (mark : ↥A → F), Function.Injective mark ∧
      ∀ s, P.toBlockCode.BadOnSet ⟨b, fun i => P.domain.point i ^ P.degreeBound⟩
        (mark s) s.val := by
  classical
  let row (s : ↥A) := certificateRow P s.val
  have inj : Function.Injective row := by
    intro a b eq
    by_contra diff
    exact certificateRow_injective P (cardSet a) (cardSet b) (fun h => diff (Subtype.ext h)) eq
  obtain ⟨b, separate⟩ := separates_rows row inj (by simpa using room)
  exact ⟨b, fun s => -(row s b), neg_injective.comp separate,
    fun s => certificate_mark_bad P positive s.val (cardSet s) b⟩

/-- At every count admitting `(k+1)`-site witnesses, any `t` selected
certificates have simultaneously distinct marks on one received line,
provided that the field is larger than the number of possible collisions. -/
theorem le_worstBadCount_of_certificate_pairs (P : Parameters F ι)
    (positive : 0 < P.degreeBound) (_proper : P.degreeBound < Fintype.card ι)
    {r t : ℕ} (late : Fintype.card ι ≤ P.degreeBound + 1 + r)
    (count : t ≤ (Fintype.card ι).choose (P.degreeBound + 1))
    (room : t.choose 2 < Fintype.card F) : t ≤ P.toBlockCode.worstBadCount r := by
  classical
  let allSets := (univ : Finset ι).powersetCard (P.degreeBound + 1)
  have enough : t ≤ allSets.card := by simpa [allSets] using count
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq enough
  have cardSet (s : ↥A) : s.val.card = P.degreeBound + 1 := (mem_powersetCard.mp (sub s.property)).2
  obtain ⟨b, mark, good, bad⟩ := P.exists_line_for_certificate_family positive A cardSet (by rwa [size])
  let L : AffineLine ι F := ⟨b, fun i => P.domain.point i ^ P.degreeBound⟩
  have included : univ.image mark ⊆ P.toBlockCode.badChallengeSet r L := by
    rintro _ h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    apply (P.toBlockCode.mem_badChallengeSet r L _).mpr
    exact ⟨s.val, (by simpa [LargeAgreementSet, cardSet s] using late), bad s⟩
  have lower := (card_le_card included).trans (P.toBlockCode.badChallengeSet_card_le_worstBadCount r L)
  simpa only [card_image_of_injective _ good, card_univ, Fintype.card_coe, size] using lower

/-- The universal MCA upper bound is sharp on every prescribed domain
from `n-k-1` errors onward whenever the field separates every certificate. -/
theorem worstBadCount_eq_choose_of_certificate_pairs (P : Parameters F ι)
    (positive : 0 < P.degreeBound) (proper : P.degreeBound < Fintype.card ι)
    {r : ℕ} (late : Fintype.card ι ≤ P.degreeBound + 1 + r)
    (room : ((Fintype.card ι).choose (P.degreeBound + 1)).choose 2 < Fintype.card F) :
    P.toBlockCode.worstBadCount r = (Fintype.card ι).choose (P.degreeBound + 1) := by
  classical
  apply le_antisymm _ (P.le_worstBadCount_of_certificate_pairs positive proper late le_rfl room)
  exact (P.toBlockCode.worstBadCount_le_iff r _).mpr (P.badChallengeSet_card_le_choose_succ positive proper.le r)

end ProximityCoding.ReedSolomon.Parameters
