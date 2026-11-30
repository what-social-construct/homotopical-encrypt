module

public import Proximity.MCA.RepeatedDirections

@[expose] public section

/-! # Four labels with six distinct secant directions -/

set_option autoImplicit false

namespace ProximityCoding

namespace MCA.RepeatedDirections

/-- In any finite field of order at least seven there are four labels with
pairwise distinct unordered pair sums. After choosing `0, 1, c`, only six
values must be excluded for the fourth label. -/
theorem exists_four_labels {F : Type*} [Field F] [Fintype F]
    (size : 7 ≤ Fintype.card F) :
    ∃ x : Fin 4 → F, Function.Injective x ∧
      Function.Injective (fun m : Fin 6 => x (pairLeft m) + x (pairRight m)) := by
  classical
  have room : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card :=
    Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨c, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
  obtain ⟨c0, c1⟩ := outside
  let forbidden : Finset F := {0, 1, c, 1 + c, c - 1, 1 - c}
  have room' : forbidden.card < (Finset.univ : Finset F).card :=
    Finset.card_le_six.trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨d, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card room'
  simp only [forbidden, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
  obtain ⟨d0, d1, dc, plus, subLeft, subRight⟩ := outside
  let x : Fin 4 → F := ![0, 1, c, d]
  refine ⟨x, ?_, ?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp [x] at eq
    all_goals grind
  · intro i j eq
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp [x, pairLeft, pairRight] at eq
    all_goals grind

end MCA.RepeatedDirections

namespace ReedSolomon.Parameters

/-- At eight distinct evaluation sites, every dimension-one RS code has a
single received line with at least six bad radius-four challenges. -/
theorem six_le_worstBadCount_four_of_degree_one {F : Type*} [Field F] [Fintype F]
    (P : Parameters F (Fin 8)) (degreeOne : P.degreeBound = 1) :
    6 ≤ P.toBlockCode.worstBadCount 4 := by
  have sites := Fintype.card_le_of_injective P.domain.point P.domain.injective_point
  rw [Fintype.card_fin] at sites
  obtain ⟨x, distinct, sums⟩ := MCA.RepeatedDirections.exists_four_labels (F := F) (by omega)
  exact MCA.RepeatedDirections.six_bad_of_distinct_pair_sums P degreeOne x distinct sums

end ReedSolomon.Parameters

end ProximityCoding
