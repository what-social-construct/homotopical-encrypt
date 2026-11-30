module

public import Proximity.MCA.Pair
public import Proximity.MCA.Threshold
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-! # Pulling same-set MCA witnesses back along a polynomial map of evaluation domains -/

set_option autoImplicit false

namespace ProximityCoding.ReedSolomon

open BlockCode

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {P : Parameters F ι} {Q : Parameters F κ} {d : ℕ}

/-- A polynomial of degree at most `d` maps each upstairs evaluation point to
its indexed downstairs point. Each fiber has `d` sites and the dimension
bound scales by the same factor. -/
structure PolynomialCover (Q : Parameters F κ) (P : Parameters F ι) (d : ℕ) where
  project : κ → ι
  polynomial : Polynomial F
  degree_le : polynomial.natDegree ≤ d
  eval_site : ∀ j, polynomial.eval (Q.domain.point j) = P.domain.point (project j)
  fiber_card : ∀ i, (Finset.univ.filter (fun j => project j = i)).card = d
  degreeBound_eq : Q.degreeBound = d * P.degreeBound
  positive : 0 < d

namespace PolynomialCover

variable (cover : PolynomialCover Q P d)

/-- Pull back both words of a received line along the same site map. -/
def line (L : AffineLine ι F) : AffineLine κ F :=
  ⟨L.base ∘ cover.project, L.direction ∘ cover.project⟩

def sites (S : Finset ι) : Finset κ := Finset.univ.filter fun j => cover.project j ∈ S

@[simp] theorem mem_sites {S : Finset ι} {j : κ} : j ∈ cover.sites S ↔ cover.project j ∈ S := by
  simp [sites]

theorem card_sites (S : Finset ι) : (cover.sites S).card = d * S.card := by
  rw [sites, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S cover.project]
  simp [cover.fiber_card, Nat.mul_comm]

theorem codeword_comp {w : Word ι F} (valid : P.Codeword w) :
    Q.Codeword (w ∘ cover.project) := by
  obtain ⟨p, low, agrees⟩ := valid
  refine ⟨p.comp cover.polynomial, ?_, fun j => ?_⟩
  · rw [cover.degreeBound_eq, Nat.mul_comm d]
    exact Polynomial.natDegree_comp_le.trans_lt
      ((Nat.mul_le_mul_left p.natDegree cover.degree_le).trans_lt
        (Nat.mul_lt_mul_of_pos_right low cover.positive))
  · simpa [Polynomial.eval_comp, cover.eval_site] using agrees (cover.project j)

/-- Pair agreement upstairs on complete fibers implies pair agreement
downstairs. Interpolation on `k` sites gives a candidate pair; its lift is
uniquely determined by agreement on the `d*k` points above those sites. -/
theorem pairCloseOnSet_of_pullback (positive : 0 < P.degreeBound)
    (fits : P.degreeBound ≤ Fintype.card ι) (L : AffineLine ι F) (S : Finset ι)
    (close : Q.PairCloseOnSet (cover.line L) (cover.sites S)) : P.PairCloseOnSet L S := by
  classical
  by_cases small : S.card ≤ P.degreeBound
  · exact P.pairCloseOnSet_of_card_le positive fits L small
  obtain ⟨T, within, full⟩ := Finset.exists_subset_card_eq (le_of_not_ge small)
  let c := P.interpolatePair T L
  have valid := P.interpolatePair_codeword positive full L
  obtain ⟨w, hw, agrees⟩ := close
  have same : c ∘ cover.project = w := by
    apply Q.vectorDeterminedBy_degreeBound (Fin 2) (fun j => cover.codeword_comp (valid j)) hw
      (cover.sites T)
    · rw [cover.card_sites, full, cover.degreeBound_eq]
    · intro j hj
      have member := cover.mem_sites.mp hj
      exact (P.pairWord_eq_interpolatePair_on T L member).symm.trans
        (agrees j (cover.mem_sites.mpr (within member)))
  refine ⟨c, valid, fun i hi => ?_⟩
  have inhabited : 0 < (Finset.univ.filter (fun j => cover.project j = i)).card := by
    rw [cover.fiber_card]
    exact cover.positive
  obtain ⟨j, hj⟩ := Finset.card_pos.mp inhabited
  have image := (Finset.mem_filter.mp hj).2
  subst i
  exact (agrees j (cover.mem_sites.mpr hi)).trans (congrFun same j).symm

variable [Fintype F]

/-- A bad challenge retains its witness set after pulling the received line
back and multiplying the allowed error count by the fiber size. -/
theorem badChallengeSet_subset (positive : 0 < P.degreeBound)
    (fits : P.degreeBound ≤ Fintype.card ι) (r : ℕ) (L : AffineLine ι F) :
    P.toBlockCode.badChallengeSet r L ⊆ Q.toBlockCode.badChallengeSet (d * r) (cover.line L) := by
  classical
  intro γ bad
  obtain ⟨S, large, ⟨c, valid, agrees⟩, noPair⟩ := (P.toBlockCode.mem_badChallengeSet r L γ).mp bad
  refine (Q.toBlockCode.mem_badChallengeSet _ _ _).mpr ⟨cover.sites S, ?_,
    ⟨c ∘ cover.project, cover.codeword_comp valid, fun j hj => agrees _ (cover.mem_sites.mp hj)⟩,
    fun h => noPair (cover.pairCloseOnSet_of_pullback positive fits L S h)⟩
  have length : Fintype.card κ = d * Fintype.card ι := by
    simpa [sites] using cover.card_sites Finset.univ
  unfold LargeAgreementSet at large ⊢
  rw [length, cover.card_sites, ← Nat.mul_add]
  exact Nat.mul_le_mul_left d large

include cover in
theorem worstBadCount_le (positive : 0 < P.degreeBound)
    (fits : P.degreeBound ≤ Fintype.card ι) (r : ℕ) :
    P.toBlockCode.worstBadCount r ≤ Q.toBlockCode.worstBadCount (d * r) := by
  obtain ⟨L, counts⟩ := P.toBlockCode.exists_badChallengeSet_card_eq_worstBadCount r
  rw [← counts]
  exact (Finset.card_le_card (cover.badChallengeSet_subset positive fits r L)).trans
    (Q.toBlockCode.badChallengeSet_card_le_worstBadCount _ _)

end PolynomialCover
end ProximityCoding.ReedSolomon
