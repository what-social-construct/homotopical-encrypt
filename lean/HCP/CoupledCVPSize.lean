module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import HCP.CoupledCVPScale

@[expose] public section

/-!
# Binary size of the coupled integer CVP lift

The power-of-two scale below depends only on a dense binary input's length.
This lets the reduction shift each signed magnitude by writing zero bits,
and translate the nonnegative threshold by writing one bits.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPSize

open scoped BigOperators

/-- Unary dimensions, a sign/framing symbol and binary magnitude per entry,
and a nonnegative binary threshold. Extra framing symbols may increase the length. -/
def denseSize {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (T : ℕ) : ℕ :=
  1 + m + n + T.size + (∑ r, ∑ c, (1 + (G r c).natAbs.size)) +
    ∑ r, (1 + (t r).natAbs.size)

/-- Number of binary places in the left shift used for each entry. -/
def shiftWidth (L : ℕ) : ℕ := (L + 1) * (15 * L + 2)

def binaryScale (L : ℕ) : ℕ := 2 ^ shiftWidth L

theorem binaryScale_size (L : ℕ) :
    (binaryScale L).size = (L + 1) * (15 * L + 2) + 1 := Nat.size_pow

/-- The product used to clear rational denominators has at most one more
binary digit than the sum of the denominator word lengths, including an
empty product. -/
theorem denominator_product_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    (∏ r, ((t r).den * ∏ c, (G r c).den)) ≤
      2 ^ (∑ r, ((t r).den.size + ∑ c, (G r c).den.size)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro r _
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul (Nat.lt_size_self _).le
  exact Finset.prod_le_prod (fun _ _ => (Nat.lt_size_self _).le)

/-- Each denominator-cleared numerator gains at most the chosen common
denominator's exponent bound in binary digits. -/
theorem cleared_numerator_size_le (q : ℚ) (D L : ℕ) (hD : D ≤ 2^L) :
    (q.num * ((D / q.den : ℕ) : ℤ)).natAbs.size ≤ q.num.natAbs.size + L := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.size_le, pow_add]
  exact (Nat.mul_le_mul_left _ ((Nat.div_le_self D q.den).trans hD)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))

theorem shifted_magnitude_size_le (v p : ℕ) : (2^p * v).size ≤ p + v.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)

theorem translated_cutoff_size_le (T p : ℕ) :
    ((T+1) * 2^(2*p) - 1).size ≤ T.size + 2*p := by
  rw [Nat.size_le, pow_add]
  have h := Nat.mul_le_mul_right (2^(2*p)) (Nat.lt_size_self T)
  change (T + 1) * 2^(2*p) ≤ 2^T.size * 2^(2*p) at h
  have hpos : 0 < 2^T.size * 2^(2*p) := by positivity
  omega

theorem dense_input_bounds {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (T : ℕ) (L : ℕ) (hlen : denseSize G t T ≤ L) :
    m ≤ L ∧ n ≤ L ∧ (∀ r c, (G r c).natAbs.size ≤ L) ∧ (∀ r, (t r).natAbs.size ≤ L) := by
  unfold denseSize at hlen
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro r c
    have hrow := Finset.single_le_sum (f := fun i : Fin m => ∑ j, (1 + (G i j).natAbs.size))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hcol := Finset.single_le_sum (f := fun j : Fin n => 1 + (G r j).natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  · intro r
    have hrow := Finset.single_le_sum (f := fun i : Fin m => 1 + (t i).natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega

/-- A bound on the height used by the Cramer estimate, including empty dimensions. -/
theorem entryHeight_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (T L : ℕ) (hlen : denseSize G t T ≤ L) :
    1 + (∑ r, ∑ c, (G r c).natAbs) + (∑ r, ((t r).natAbs + (t r).natAbs ^ 2)) ≤
      (2 ^ (L + 1)) ^ 6 := by
  obtain ⟨hm, hn, hg, ht⟩ := dense_input_bounds G t T L hlen
  let U := 2 ^ (L + 1)
  have hu : 2 ≤ U := by dsimp [U]; rw [pow_succ]; have := @Nat.one_le_two_pow L; omega
  have hLU : L ≤ U := (@Nat.lt_two_pow_self L).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hg' : ∀ i j, (G i j).natAbs ≤ U :=
    fun i j => (Nat.size_le.mp (hg i j)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have ht' : ∀ i, (t i).natAbs ≤ U :=
    fun i => (Nat.size_le.mp (ht i)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hgSum : (∑ r, ∑ c, (G r c).natAbs) ≤ m * (n * U) := by
    calc
      _ ≤ ∑ _r : Fin m, ∑ _c : Fin n, U := by
        apply Finset.sum_le_sum; intro r _
        apply Finset.sum_le_sum; intro c _; exact hg' r c
      _ = _ := by simp
  have htSum : (∑ r, ((t r).natAbs + (t r).natAbs ^ 2)) ≤ m * (U + U ^ 2) := by
    calc
      _ ≤ ∑ _r : Fin m, (U + U ^ 2) := by
        apply Finset.sum_le_sum; intro r _; gcongr <;> exact ht' r
      _ = _ := by simp
  calc
    _ ≤ 1 + m * (n * U) + m * (U + U^2) := by omega
    _ ≤ 1 + U * (U * U) + U * (U + U^2) := by
      gcongr <;> first | exact hm.trans hLU | exact hn.trans hLU
    _ ≤ U ^ 6 := by
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
      rw [hv]; nlinarith only [Nat.zero_le v, Nat.zero_le (v^2), Nat.zero_le (v^3),
        Nat.zero_le (v^4), Nat.zero_le (v^5), Nat.zero_le (v^6)]

/-- Domination of the complete factorial/height scale. The estimate needs no
rank premise and also covers an empty matrix or an empty coefficient vector. -/
theorem explicitScale_le_binaryScale (m n H L : ℕ) (hm : m ≤ L) (hn : n ≤ L)
    (hH : H ≤ (2 ^ (L + 1)) ^ 6) :
    1 + n * (n.factorial * (2 * m * H ^ 2) ^ n) ≤ binaryScale L := by
  let U := 2 ^ (L + 1)
  have hu : 2 ≤ U := by dsimp [U]; rw [pow_succ]; have := @Nat.one_le_two_pow L; omega
  have hLU : L ≤ U := (@Nat.lt_two_pow_self L).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hfac : n.factorial ≤ U ^ n := n.factorial_le_pow.trans (Nat.pow_le_pow_left (hn.trans hLU) n)
  have hentry : 2 * m * H^2 ≤ U ^ 14 := by
    calc
      _ ≤ U * U * (U ^ 6) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul hu (hm.trans hLU)) (Nat.pow_le_pow_left hH _)
      _ = _ := by ring
  have hcoord : n.factorial * (2*m*H^2)^n ≤ U ^ (15*n) := by
    calc
      _ ≤ U^n * (U^14)^n := Nat.mul_le_mul hfac (Nat.pow_le_pow_left hentry n)
      _ = U ^ (n + 14*n) := by rw [pow_add, pow_mul]
      _ = _ := by congr 1; omega
  have hprod : n * (n.factorial * (2*m*H^2)^n) ≤ U ^ (15*L+1) := by
    calc
      _ ≤ U * U ^ (15*L) := Nat.mul_le_mul (hn.trans hLU)
        (hcoord.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 15 hn)))
      _ = _ := (pow_succ' U (15*L)).symm
  have hpos : 0 < U ^ (15*L+1) := pow_pos (by omega) _
  calc
    _ ≤ 2 * U ^ (15*L+1) := by omega
    _ ≤ U * U ^ (15*L+1) := Nat.mul_le_mul_right _ hu
    _ = binaryScale L := by
      simp only [binaryScale, shiftWidth, pow_mul, U]
      rw [← pow_succ']

/-- The row and column counts and each binary entry are bounded by the
length of the dense input. This is the specialized scale inequality used
with the integer minimizer bound. -/
theorem denseScale_sufficient {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ)
    (t : Fin m → ℤ) (T L : ℕ) (hlen : denseSize G t T ≤ L) :
    let H := 1 + (∑ r, ∑ c, (G r c).natAbs) + ∑ r, ((t r).natAbs + (t r).natAbs ^ 2)
    1 + n * (n.factorial * (2 * m * H ^ 2)^n) ≤ binaryScale L := by
  obtain ⟨hm, hn, _⟩ := dense_input_bounds G t T L hlen
  exact explicitScale_le_binaryScale m n _ L hm hn (entryHeight_le G t T L hlen)

open CoupledCVPLift Sheaf.HCPCoupledFamily

/-- The scale emitted from the input length dominates the geometric scale. -/
theorem scale_le_binaryScale {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (T L : ℕ) (hlen : denseSize G t T ≤ L) : scale G t ≤ binaryScale L := by
  simpa [scale, explicitScale, coordinateBound, entryBound, entryHeight] using
    denseScale_sufficient G t T L hlen

theorem coefficients_solve_at_binaryScale {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ)
    (t : Fin m → ℤ) (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (L : ℕ) (hlen : denseSize G t 0 ≤ L)
    (closest : CVP.AmbientVector (Index (Fin m) (Fin n)))
    (solution : CVP.Solution (scaledInstance G t (binaryScale L)) closest) :
    ∃ z : Fin n → ℤ, CVP.latticeVector (scaledInstance G t (binaryScale L)).lattice z = closest ∧
      ∀ w, sourceCost G t z ≤ sourceCost G t w :=
  coefficients_solve_of_scale_le G t full _ (scale_le_binaryScale G t 0 L hlen) closest solution

theorem threshold_iff_at_binaryScale {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ)
    (t : Fin m → ℤ) (full : Function.Injective (G.map (Int.cast : ℤ → ℝ)).mulVec)
    (T L : ℕ) (hlen : denseSize G t T ≤ L) :
    (∃ z, sourceCost G t z ≤ (T : ℤ)) ↔
      ∃ z, CVP.squaredEuclideanDistance (scaledInstance G t (binaryScale L)).target
        (CVP.latticeVector (scaledInstance G t (binaryScale L)).lattice z) ≤
        (((binaryScale L : ℤ)^2 * ((T : ℤ) + 1) - 1 : ℤ) : ℝ) :=
  source_threshold_iff_of_scale_le G t full _ (scale_le_binaryScale G t T L hlen) T

/-- Little-endian unsigned magnitude; the empty word has value zero.
Redundant high zero bits are permitted. -/
def magnitude : List Bool → ℕ
  | [] => 0
  | b :: bits => 2 * magnitude bits + b.toNat

theorem magnitude_shift (p : ℕ) (bits : List Bool) :
    magnitude (List.replicate p false ++ bits) = 2^p * magnitude bits := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, magnitude, ih, pow_succ']; ring

/-- Prepending 2p one bits turns T into (T+1)·2^(2p)−1 without an addition
or carry propagation on the input word. -/
theorem magnitude_cutoff (p : ℕ) (bits : List Bool) :
    magnitude (List.replicate p true ++ bits) + 1 = 2^p * (magnitude bits + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, magnitude, Bool.toNat_true, pow_succ']
    rw [mul_assoc 2 (2^p) _]
    omega

/-! A sweep reads a cell, advances one input head, and executes a fixed
body for that cell. At the right end it changes direction, walks back to the
left end and exits. Two read-only input heads suffice for the nested loops
below. A head move, boundary test, and output-symbol write each cost a
single step. The trace records all these operations; it has no operations
on binary integers or unbounded-cost arithmetic primitives. -/
inductive Head | outer | inner

inductive Step
  | advance (head : Head)
  | retreat (head : Head)
  | boundary (head : Head)
  | emit (bit : Bool)

def Step.output : Step → Option Bool
  | .emit b => some b
  | _ => none

def sweepCells {α : Type*} (head : Head) (body : List Step) : List α → List Step
  | [] => [.boundary head]
  | _ :: xs => .advance head :: (body ++ sweepCells head body xs ++ [.retreat head])

def sweep {α : Type*} (head : Head) (body : List Step) (word : List α) : List Step :=
  sweepCells head body word ++ [.boundary head]

private theorem sweep_length {α : Type*} (head : Head) (body : List Step) (word : List α) :
    (sweep head body word).length = word.length * (body.length + 2) + 2 := by
  have h : (sweepCells head body word).length = word.length * (body.length + 2) + 1 := by
    induction word with
    | nil => simp [sweepCells]
    | cons x xs ih => simp [sweepCells, ih, Nat.add_mul]; omega
  simp [sweep, h]

private theorem sweep_output {α : Type*} (head : Head) (body : List Step) (word : List α)
    (b : Bool) (k : ℕ) (h : body.filterMap Step.output = List.replicate k b) :
    (sweep head body word).filterMap Step.output = List.replicate (word.length * k) b := by
  have hcells : (sweepCells head body word).filterMap Step.output =
      List.replicate (word.length * k) b := by
    induction word with
    | nil => simp [sweepCells, Step.output]
    | cons x xs ih =>
      simp [sweepCells, Step.output, List.filterMap, h, ih, Nat.succ_mul,
        Nat.add_comm (xs.length * k) k]
  simpa [sweep, Step.output, List.filterMap] using hcells

def innerPass {α : Type*} (word : List α) (b : Bool) : List Step :=
  sweep .inner (List.replicate 15 (.emit b)) word ++ [.emit b, .emit b]

def paddingTrace {α : Type*} (word : List α) (b : Bool) : List Step :=
  sweep .outer (innerPass word b) word ++ innerPass word b

theorem paddingTrace_length {α : Type*} (word : List α) (b : Bool) :
    (paddingTrace word b).length = 17*word.length^2 + 23*word.length + 6 := by
  simp [paddingTrace, innerPass, sweep_length]; ring

theorem paddingTrace_output {α : Type*} (word : List α) (b : Bool) :
    (paddingTrace word b).filterMap Step.output = List.replicate (shiftWidth word.length) b := by
  have h15 : (List.replicate 15 (Step.emit b)).filterMap Step.output = List.replicate 15 b := by
    simp [Step.output]
  have hi : (innerPass word b).filterMap Step.output = List.replicate (word.length*15+2) b := by
    rw [innerPass, List.filterMap_append, sweep_output _ _ word b 15 h15, List.replicate_add]
    simp [Step.output, List.replicate_succ]
  rw [paddingTrace, List.filterMap_append, sweep_output _ _ word b _ hi, hi, ← List.replicate_add]
  congr 1
  simp [shiftWidth]; ring

/-- Emitting the binary scale itself needs only a final one after the shift
zeros. Both the value and the quadratic transition count follow from the same trace. -/
def scaleTrace {α : Type*} (word : List α) : List Step :=
  paddingTrace word false ++ [.emit true]

theorem scaleTrace_correct_and_time {α : Type*} (word : List α) :
    magnitude ((scaleTrace word).filterMap Step.output) = binaryScale word.length ∧
      (scaleTrace word).length = 17*word.length^2 + 23*word.length + 7 := by
  constructor
  · simp [scaleTrace, paddingTrace_output, Step.output, magnitude_shift, magnitude, binaryScale]
  · simp [scaleTrace, paddingTrace_length]

end HomotopicalEncryption.HCP.CoupledCVPSize
