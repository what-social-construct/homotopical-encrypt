module

public import Proximity.MCA.EightPointThresholds

@[expose] public section

/-! # Ten concurrent triple-agreement directions on eight repetition coordinates -/

set_option autoImplicit false

namespace ProximityCoding.MCA.EightPointTenHits

open BlockCode Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pick disjoint pairs x,d(x) off the fixed point and zero. The three
sets of previously used labels each rule out at most one choice per pair. -/
private theorem chooseLabels (d : F ≃ F) (f : F)
    (fixed : ∀ x, d x = x ↔ x = f) (size : 13 ≤ Fintype.card F)
    (j : ℕ) (small : j ≤ 4) :
    ∃ s : Finset F, s.card = j ∧ Disjoint s (s.image d) ∧
      ∀ x ∈ s, x ≠ 0 ∧ d x ≠ 0 ∧ x ≠ f ∧ d x ≠ f := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨s, card, apart, clean⟩ := ih (by omega)
    let forbidden := ({0, d.symm 0, f} : Finset F) ∪ s ∪ s.image d ∪ s.image d.symm
    have few : forbidden.card < (univ : Finset F).card := by
      have base := card_le_three (a := (0 : F)) (b := d.symm 0) (c := f)
      have step₁ := card_union_le ({0, d.symm 0, f} : Finset F) s
      have step₂ := card_union_le (({0, d.symm 0, f} : Finset F) ∪ s) (s.image d)
      have step₃ := card_union_le ((({0, d.symm 0, f} : Finset F) ∪ s) ∪ s.image d) (s.image d.symm)
      have left := card_image_le (s := s) (f := (d : F → F))
      have right := card_image_le (s := s) (f := (d.symm : F → F))
      dsimp only [forbidden]
      rw [card_univ]
      omega
    obtain ⟨x, _, outside⟩ := exists_mem_notMem_of_card_lt_card few
    simp only [forbidden, mem_union, mem_insert, mem_singleton, not_or] at outside
    obtain ⟨⟨⟨⟨x0, xd0, xf⟩, xs⟩, xi⟩, xback⟩ := outside
    have dxs : d x ∉ s := fun h => xback (mem_image.mpr ⟨d x, h, d.symm_apply_apply x⟩)
    have dx0 : d x ≠ 0 := fun h => xd0 (d.symm_apply_eq.mpr h.symm).symm
    have dxf : d x ≠ f := fun h => xf (d.injective (h.trans ((fixed f).mpr rfl).symm))
    refine ⟨insert x s, by rw [card_insert_of_notMem xs, card], ?_, ?_⟩
    · rw [image_insert, disjoint_left]
      intro y hy1 hy2
      rcases mem_insert.mp hy1 with rfl | old
      · exact (mem_insert.mp hy2).elim (fun h => xf ((fixed _).mp h.symm)) xi
      · exact (mem_insert.mp hy2).elim (fun h => dxs (h ▸ old)) (disjoint_left.mp apart old)
    · intro y hy
      exact (mem_insert.mp hy).elim (fun h => h ▸ ⟨x0, dx0, xf, dxf⟩) (clean y)

omit [DecidableEq F] in
/-- Three sites with equal projected symbols, two with different directions,
witness a bad challenge on the repetition code. -/
private theorem bad_of_triple (P : ReedSolomon.Parameters F (Fin 8)) (hk : P.degreeBound = 1)
    (L : AffineLine (Fin 8) F) (g : F) (a b j : Fin 8) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (abVal : L.point g a = L.point g b) (ajVal : L.point g a = L.point g j)
    (different : L.direction a ≠ L.direction j) :
    g ∈ P.toBlockCode.badChallengeSet 5 L := by
  apply (P.toBlockCode.mem_badChallengeSet _ _ _).mpr
  refine ⟨{a, b, j}, ?_, ?_, ?_⟩
  · simp [LargeAgreementSet, ab, aj, bj]
  · let v := L.point g a
    refine ⟨fun _ => v, ⟨Polynomial.C v, by simp [hk], fun _ => by simp⟩, ?_⟩
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact abVal.symm
    · exact ajVal.symm
  · rintro ⟨word, valid, agrees⟩
    obtain ⟨p, low, values⟩ := valid (1 : Fin 2)
    rw [hk] at low
    obtain ⟨v, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    have same (i : Fin 8) (mem : i ∈ ({a,b,j} : Finset _)) : L.direction i = v := by
      simpa using (congrFun (agrees i mem) (1 : Fin 2)).trans (values i)
    exact different ((same a (by simp)).trans (same j (by simp)).symm)

end ProximityCoding.MCA.EightPointTenHits

namespace ProximityCoding.ReedSolomon.Parameters

open BlockCode Finset MCA.EightPointTenHits

variable {F : Type*} [Field F] [Fintype F]

/-- Two doubled rows and four singleton rows collinear at challenge zero
give ten distinct bad challenges on one received line over every field of
size at least thirteen, independently of the eight evaluation sites. -/
theorem ten_le_worstBadCount_five_of_card (P : Parameters F (Fin 8))
    (degreeOne : P.degreeBound = 1) (size : 13 ≤ Fintype.card F) :
    10 ≤ P.toBlockCode.worstBadCount 5 := by
  classical
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (card_le_two.trans_lt (by rw [card_univ]; omega) :
      ({0, 1} : Finset F).card < (univ : Finset F).card)
  simp only [mem_insert, mem_singleton, not_or] at hc
  have c0 := hc.1
  have diff : (1:F) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc.2)
  let d : F ≃ F :=
    ⟨fun x => (x-1)/c, fun x => 1+c*x,
      fun x => by field_simp; ring, fun x => by field_simp; ring⟩
  let f := (1-c)⁻¹
  have fixed (x : F) : d x = x ↔ x = f := by
    change (x-1)/c = x ↔ x = (1-c)⁻¹
    rw [div_eq_iff c0, ← one_div (1-c), eq_div_iff diff]
    constructor <;> intro h <;> linear_combination h
  obtain ⟨s, sizeS, disj, clean⟩ := chooseLabels d f fixed size 4 le_rfl
  let e : Fin 4 ≃ ↥s := (s.equivFinOfCardEq sizeS).symm
  let t (i : Fin 4) : F := (e i).val
  let L : AffineLine (Fin 8) F := ⟨Fin.append (![1,1,c,c] : Fin 4 → F) (fun _ : Fin 4 => 0),
    Fin.append (![0,0,1,1] : Fin 4 → F) t⟩
  let single (i : Fin 4) : Fin 8 := Fin.natAdd 4 i
  have sbase (i) : L.base (single i) = 0 := Fin.append_right (![1,1,c,c] : Fin 4 → F) (fun _ : Fin 4 => (0 : F)) i
  have sdir (i) : L.direction (single i) = t i := Fin.append_right (![0,0,1,1] : Fin 4 → F) t i
  have singleLarge (i : Fin 4) : 4 ≤ (single i).val := by simp [single]
  let hits := P.toBlockCode.badChallengeSet 5 L
  have singles (z : F) (hz : z ∈ s) : z⁻¹ ∈ hits ∧ (d z)⁻¹ ∈ hits := by
    obtain ⟨i, hi⟩ := e.surjective ⟨z,hz⟩
    have hz' : t i = z := congrArg Subtype.val hi
    have above := singleLarge i
    have neq (a : Fin 8) (h : a.val < 4) : a ≠ single i :=
      fun eq => by rw [eq] at h; omega
    have z0 := (clean z hz).1
    have dz0 := (clean z hz).2.1
    have zm1 : z - 1 ≠ 0 := fun h => dz0 (by change (z-1)/c = 0; rw [h, zero_div])
    constructor
    · apply bad_of_triple P degreeOne L _ 0 1 (single i) (by decide) (neq _ (by decide))
        (neq _ (by decide)) rfl
      · simp only [AffineLine.point_apply, sbase, sdir, hz']
        change 1 + z⁻¹ * 0 = 0 + z⁻¹ * z
        simp [z0]
      · rw [sdir, hz']; exact Ne.symm z0
    · apply bad_of_triple P degreeOne L _ 2 3 (single i) (by decide) (neq _ (by decide))
        (neq _ (by decide)) rfl
      · simp only [AffineLine.point_apply, sbase, sdir, hz']
        change c + ((z-1)/c)⁻¹ * 1 = 0 + ((z-1)/c)⁻¹*z
        rw [inv_div]; field_simp; ring
      · rw [sdir, hz']; exact Ne.symm (sub_ne_zero.mp zm1)
  have parallelMark : (0 : F) ∈ hits := by
    apply bad_of_triple P degreeOne L _ (single 0) (single 1) (single 2)
      (by decide) (by decide) (by decide)
    · simp [sbase]
    · simp [sbase]
    · rw [sdir, sdir]
      exact fun eq => (by decide : (0 : Fin 4) ≠ 2) (e.injective (Subtype.ext eq))
  have doubleMark : f⁻¹ ∈ hits := by
    apply bad_of_triple P degreeOne L _ 0 1 2 (by decide) (by decide) (by decide) rfl
    · change 1 + f⁻¹ * 0 = c + f⁻¹ * 1
      simp [f]
    · exact zero_ne_one
  let labels := insert f (s ∪ s.image d)
  have finv : f ≠ (0 : F) := inv_ne_zero diff
  have cleanUnion (z : F) (hz : z ∈ s ∪ s.image d) : z ≠ 0 ∧ z ≠ f := by
    rcases mem_union.mp hz with left | right
    · exact ⟨(clean z left).1,(clean z left).2.2.1⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp right
      exact ⟨(clean x hx).2.1,(clean x hx).2.2.2⟩
  have nine : labels.card = 9 := by
    dsimp [labels]
    rw [card_insert_of_notMem (fun h => (cleanUnion f h).2 rfl),
      card_union_of_disjoint disj, card_image_of_injective _ d.injective, sizeS]
  let marks := insert 0 (labels.image (fun z : F => z⁻¹))
  have ten : marks.card = 10 := by
    have nz : 0 ∉ labels.image (fun z : F => z⁻¹) := by
      rintro h
      obtain ⟨z,hz,ez⟩ := mem_image.mp h
      have zero := inv_eq_zero.mp ez
      rcases mem_insert.mp hz with rfl | rest
      · exact finv zero
      · exact (cleanUnion z rest).1 zero
    dsimp [marks]
    rw [card_insert_of_notMem nz, card_image_of_injective _ inv_injective, nine]
  have subset : marks ⊆ hits := by
    intro g hg
    rcases mem_insert.mp hg with rfl | other
    · exact parallelMark
    obtain ⟨x,hx,rfl⟩ := mem_image.mp other
    rcases mem_insert.mp hx with rfl | hx
    · exact doubleMark
    rcases mem_union.mp hx with left | right
    · exact (singles x left).1
    obtain ⟨u,hu,rfl⟩ := mem_image.mp right
    exact (singles u hu).2
  exact ten ▸ (card_le_card subset).trans (P.toBlockCode.badChallengeSet_card_le_worstBadCount _ _)

/-- At 128 bits the safe/unsafe crossing is four/five for every budget
from six to nine on any eight-site repetition code. -/
theorem eightPoint_128_certificate_of_budget_six_to_nine (P : Parameters F (Fin 8))
    (degreeOne : P.degreeBound = 1) (lower : 6 ≤ Fintype.card F / 2 ^ 128)
    (upper : Fintype.card F / 2 ^ 128 ≤ 9) :
    FiniteThreshold.ExactGridCertificate (Fintype.card (Fin 8))
      (P.toBlockCode.PairMCASecureAtBits 128) 4 := by
  have ten := P.ten_le_worstBadCount_five_of_card degreeOne (by omega)
  apply P.toBlockCode.pairMCAExactGridCertificate (by decide)
  · unfold BlockCode.PairMCASecureAtBits
    rw [P.worstBadCount_four_eq_six_of_degree_one degreeOne, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp lower
  · unfold BlockCode.PairMCASecureAtBits
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide)]
    change ¬ P.toBlockCode.worstBadCount 5 ≤ Fintype.card F / 2^128
    omega

end ProximityCoding.ReedSolomon.Parameters
