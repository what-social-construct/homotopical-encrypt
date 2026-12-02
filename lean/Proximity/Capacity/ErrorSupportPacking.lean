module

public import Proximity.Capacity.AgreementPacking
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Packing padded error supports

In a ball of radius `r`, pad each member's error support to exactly `r` sites.
If a common `t`-subset leaves at least `k` agreements outside the union,
it determines at most one member. Fixing one fewer site bounds the number
of extensions by packing disjoint residual supports.
-/

set_option autoImplicit false

namespace ProximityCoding.CapacityList

open BlockCode

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem paddedErrorSupports
    (C : BlockCode ι α) {k r t : ℕ} (det : DeterminedBy C k)
    (hr : r ≤ Fintype.card ι) (room : k + 2 * r ≤ Fintype.card ι + t)
    (w : Word ι α) :
    ∃ E : {c : Word ι α // c ∈ C.Ball r w} → Finset ι,
      (∀ c, (E c).card = r) ∧
      ∀ c d (S : Finset ι), S.card = t → S ⊆ E c → S ⊆ E d → c = d := by
  classical
  let BallWord := {c : Word ι α // c ∈ C.Ball r w}
  let errors (c : BallWord) := Finset.univ.filter fun i => c.val i ≠ w i
  have pad (c : BallWord) : ∃ E : Finset ι, errors c ⊆ E ∧ E.card = r := by
    obtain ⟨E, sub, _, h⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (errors c)) (show (errors c).card ≤ r from c.property.2)
      (by simpa using hr)
    exact ⟨E, sub, h⟩
  choose E sub size using pad
  refine ⟨E, size, ?_⟩
  intro c d S hS hc hd
  have hinter := Finset.card_le_card (Finset.subset_inter hc hd)
  have hunion := Finset.card_union_add_card_inter (E c) (E d)
  rw [size, size] at hunion
  have hfree : k ≤ ((E c ∪ E d)ᶜ).card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq hfree
  apply Subtype.ext (det c.property.1 d.property.1 T hTk ?_)
  intro i hi
  have hout := Finset.mem_compl.mp (hT hi)
  have same (b : BallWord) (hb : i ∉ E b) : b.val i = w i := by
    by_contra h
    exact hb (sub b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact (same c (fun h => hout (Finset.mem_union_left _ h))).trans
    (same d (fun h => hout (Finset.mem_union_right _ h))).symm

private theorem countSubsets {β : Type*} [Fintype β] [DecidableEq ι]
    (E : β → Finset ι) {r j M : ℕ} (size : ∀ b, (E b).card = r)
    (multiplicity : ∀ S : Finset ι, S.card = j →
      (Finset.univ.filter (fun b => S ⊆ E b)).card ≤ M) :
    Fintype.card β * r.choose j ≤ (Fintype.card ι).choose j * M := by
  classical
  let subsets := (Finset.univ : Finset ι).powersetCard j
  have above (b : β) :
      subsets.bipartiteAbove (fun b S => S ⊆ E b) b = (E b).powersetCard j := by
    ext S
    simp [subsets, Finset.bipartiteAbove, Finset.mem_powersetCard, and_comm]
  have count := Finset.card_mul_le_card_mul (s := (Finset.univ : Finset β)) (t := subsets)
    (fun b S => S ⊆ E b)
    (m := r.choose j) (n := M)
    (fun b _ => by rw [above, Finset.card_powersetCard, size])
    (fun S hS => multiplicity S (Finset.mem_powersetCard.mp hS).2)
  simpa [subsets, Finset.card_powersetCard] using count

/-- Any `t` sites determine at most one padded support when
`k + 2r ≤ n+t`. This also gives the unique-list bound when `t=0`. -/
theorem ballCard_mul_choose_errorSupport_le
    (C : BlockCode ι α) {k r t : ℕ} (det : DeterminedBy C k)
    (hr : r ≤ Fintype.card ι) (room : k + 2 * r ≤ Fintype.card ι + t)
    (w : Word ι α) :
    C.ballCard r w * r.choose t ≤ (Fintype.card ι).choose t := by
  classical
  obtain ⟨E, size, unique⟩ := paddedErrorSupports C det hr room w
  let BallWord := {c : Word ι α // c ∈ C.Ball r w}
  let : Fintype BallWord := Fintype.ofFinite _
  have bound := countSubsets E (j := t) (M := 1) size (by
    intro S hS
    apply Finset.card_le_one.mpr
    intro c hc d hd
    exact unique c d S hS (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2)
  simpa [BallWord, BlockCode.ballCard, Nat.card_eq_fintype_card] using bound

/-- Around a fixed `j`-set, the padded supports have pairwise disjoint
residuals when every `j+1` sites determine at most one support. -/
theorem ballCard_mul_choose_errorSupport_oneStep_le
    (C : BlockCode ι α) {k r j : ℕ} (det : DeterminedBy C k)
    (hr : r ≤ Fintype.card ι) (hj : j < r)
    (room : k + 2 * r ≤ Fintype.card ι + (j+1)) (w : Word ι α) :
    C.ballCard r w * r.choose j ≤ (Fintype.card ι).choose j *
      ((Fintype.card ι - j) / (r-j)) := by
  classical
  obtain ⟨E, size, unique⟩ := paddedErrorSupports C det hr room w
  let BallWord := {c : Word ι α // c ∈ C.Ball r w}
  let : Fintype BallWord := Fintype.ofFinite _
  have bound := countSubsets E (j := j) size (M := (Fintype.card ι - j) / (r-j)) (by
    intro S hS
    let through := (Finset.univ : Finset BallWord).filter fun c => S ⊆ E c
    have incidence := Finset.card_mul_le_card_mul (s := through) (t := Sᶜ)
      (fun c i => i ∈ E c) (m := r-j) (n := 1) (by
        intro c hc
        have hcont := (Finset.mem_filter.mp hc).2
        have above : Sᶜ.bipartiteAbove (fun c i => i ∈ E c) c = E c \ S := by
          ext i
          simp [Finset.bipartiteAbove, and_comm]
        rw [above, Finset.card_sdiff_of_subset hcont, size, hS])
      (by
        intro i hi
        apply Finset.card_le_one.mpr
        intro c hc d hd
        obtain ⟨hcS, hic⟩ := Finset.mem_filter.mp hc
        obtain ⟨hdS, hid⟩ := Finset.mem_filter.mp hd
        refine unique c d (insert i S) ?_ ?_ ?_
        · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), hS]
        · exact Finset.insert_subset hic (Finset.mem_filter.mp hcS).2
        · exact Finset.insert_subset hid (Finset.mem_filter.mp hdS).2)
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hj)).mpr
    simpa [through, Finset.card_compl, hS] using incidence)
  simpa [BallWord, BlockCode.ballCard, Nat.card_eq_fintype_card] using bound

end ProximityCoding.CapacityList

namespace ProximityCoding.ReedSolomon.Parameters

open CapacityList

/-- At six errors on a half-rate sixteen-site domain, each error triple
occurs in at most four padded supports. All interleaved lists have size at most 112. -/
theorem vectorListSizeBound_sixteen_six
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (P : Parameters F ι) (σ : Type*) [Fintype σ]
    (length_eq : P.length = 16) (degree_eq : P.degreeBound = 8) :
    (P.vectorBlockCode σ).ListSizeBound 6 112 := by
  classical
  intro w
  change Fintype.card ι = 16 at length_eq
  have bound := ballCard_mul_choose_errorSupport_oneStep_le (P.vectorBlockCode σ)
    (r := 6) (j := 3) (P.vectorDeterminedBy_degreeBound σ)
    (by omega) (by decide) (by omega) w
  rw [length_eq] at bound
  norm_num [Nat.choose] at bound
  omega

end ProximityCoding.ReedSolomon.Parameters
