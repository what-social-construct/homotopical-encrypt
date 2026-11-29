module

public import Proximity.MCA.Syndrome.Sixteen.LocatorCensus
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Normalizing disjoint triples for the length-sixteen locator census -/

namespace ProximityCoding.MCA.Syndrome.Sixteen.LocatorCensus

/-- Cyclic translation sends the omitted site to index zero. -/
def rotate (shift i : Fin 16) : Fin 16 := i - shift

theorem rotate_injective (shift : Fin 16) : Function.Injective (rotate shift) := by
  intro i j eq
  exact sub_left_inj.mp eq

private theorem card_union_of_triples (E : Fin 5 → Finset (Fin 16))
    (apart : Pairwise (fun i j => Disjoint (E i) (E j))) (size : ∀ i, (E i).card = 3) :
    (Finset.univ.biUnion E).card = 15 := by
  have disjoint : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint E := by
    intro i _ j _ different
    exact apart different
  rw [Finset.card_biUnion disjoint]
  simp [size]

private theorem exists_ordered_triple (s : Finset (Fin 16)) (size : s.card = 3) :
    ∃ t : Triple, ordered t ∧ support t = s := by
  let embed := s.orderEmbOfFin size
  refine ⟨(embed 0, embed 1, embed 2), ⟨embed.strictMono (by decide), embed.strictMono (by decide)⟩, ?_⟩
  have all : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  calc
    support (embed 0, embed 1, embed 2) = Finset.univ.image embed := by
      rw [all]
      simp [support]
    _ = s := s.image_orderEmbOfFin_univ size

/-- Five disjoint triples exhaust all but one site. Rotate the omitted site to
zero, then take the unique triple containing index one as the census anchor. -/
theorem exists_normalized_triples (E : Fin 5 → Finset (Fin 16))
    (apart : Pairwise (fun i j => Disjoint (E i) (E j))) (size : ∀ i, (E i).card = 3) :
    ∃ (shift : Fin 16) (anchor : Fin 5) (triples : Fin 5 → Triple),
      (triples anchor).1 = 1 ∧ ∀ i, ordered (triples i) ∧ (triples i).1 ≠ 0 ∧
        support (triples i) = (E i).image (rotate shift) := by
  classical
  have proper : (Finset.univ.biUnion E).card < (Finset.univ : Finset (Fin 16)).card := by
    rw [card_union_of_triples E apart size, Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨shift, _, omitted⟩ := Finset.exists_mem_notMem_of_card_lt_card proper
  let rotated i := (E i).image (rotate shift)
  have rotatedSize (i : Fin 5) : (rotated i).card = 3 := by
    rw [Finset.card_image_of_injective _ (rotate_injective shift), size i]
  have rotatedApart : Pairwise (fun i j => Disjoint (rotated i) (rotated j)) := by
    intro i j different
    exact (Finset.disjoint_image (rotate_injective shift)).mpr (apart different)
  have avoidsZero (i : Fin 5) : (0 : Fin 16) ∉ rotated i := by
    intro contains
    obtain ⟨x, hx, xZero⟩ := Finset.mem_image.mp contains
    have xShift : x = shift := sub_eq_zero.mp xZero
    exact omitted (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, xShift ▸ hx⟩)
  have union : Finset.univ.biUnion rotated = (Finset.univ : Finset (Fin 16)).erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, member⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨fun zero => avoidsZero i (zero ▸ member), Finset.mem_univ x⟩
    · rw [card_union_of_triples rotated rotatedApart rotatedSize,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have oneCovered : (1 : Fin 16) ∈ Finset.univ.biUnion rotated := by rw [union]; decide
  obtain ⟨anchor, _, oneMem⟩ := Finset.mem_biUnion.mp oneCovered
  choose triples inOrder covers using fun i => exists_ordered_triple (rotated i) (rotatedSize i)
  have firstNonzero (i : Fin 5) : (triples i).1 ≠ 0 := by
    intro zero
    have member : (triples i).1 ∈ support (triples i) := by simp [support]
    rw [zero, covers i] at member
    exact avoidsZero i member
  have anchorFirst : (triples anchor).1 = 1 := by
    rw [← covers anchor] at oneMem
    have positive : (triples anchor).1 ≠ 0 := firstNonzero anchor
    have increasing := inOrder anchor
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at oneMem
    unfold ordered at increasing
    rcases oneMem with h | h | h <;> omega
  exact ⟨shift, anchor, triples, anchorFirst, fun i => ⟨inOrder i, firstNonzero i, covers i⟩⟩

end ProximityCoding.MCA.Syndrome.Sixteen.LocatorCensus
