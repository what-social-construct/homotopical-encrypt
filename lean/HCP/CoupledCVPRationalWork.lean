module

public import HCP.CoupledCVPRationalSize
public import HCP.CoupledCVPBitArithmetic
public import HCP.CoupledCVPWireLift

@[expose] public section

/-!
# Bit circuits for clearing a rational basis and target

For a fixed input shape and word width, each output takes its own signed
numerator and multiplies it by the positive denominators at all other
addresses. The address lists describe circuit wiring. The gate counts
start with the signed numerator and positive denominator words loaded.
-/

namespace HomotopicalEncryption.HCP.CoupledCVPRationalWork

open CoupledCVPLift CoupledCVPSize CoupledCVPBitArithmetic
open scoped BigOperators

variable {m n : ℕ}

/-- The first cell of each row holds the target. The remaining cells hold
the basis entries in column order. -/
abbrev Cell (m n : ℕ) := Fin m × Fin (n+1)

def entry (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (j : Cell m n) : ℚ :=
  Fin.cases (t j.1) (G j.1) j.2

def cells (m n : ℕ) : List (Cell m n) :=
  (List.ofFn fun r : Fin m => List.ofFn fun c : Fin (n+1) => (r, c)).flatten

private theorem mem_cells (j : Cell m n) : j ∈ cells m n := by
  obtain ⟨r, c⟩ := j
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩

private theorem cells_length : (cells m n).length = m*(n+1) := by
  simp [cells, List.length_flatten, List.map_ofFn, Function.comp_def]

def factors (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (j : Cell m n) : List ℕ :=
  ((cells m n).erase j).map fun i => (entry G t i).den

private theorem full_product (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    ((cells m n).map fun i => (entry G t i).den).prod = denominatorProduct G t := by
  simp only [cells, List.map_flatten, List.map_ofFn, Function.comp_def, List.prod_flatten,
    List.prod_ofFn, denominatorProduct]
  apply Finset.prod_congr rfl
  intro r _
  rw [Fin.prod_univ_succ]
  rfl

private theorem factors_product (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (j : Cell m n) :
    (factors G t j).prod = denominatorProduct G t / (entry G t j).den := by
  have h := List.prod_map_erase (fun i => (entry G t i).den) (mem_cells j)
  rw [full_product G t] at h
  rw [← h]
  exact (Nat.mul_div_cancel_left _ (entry G t j).den_pos).symm

/-- Multiply a loaded word successively by the listed denominator words.
The accumulator and every individual multiplier use the same width. -/
def multiplyChain (w : ℕ) (acc : BitVec w) : List ℕ → Result w
  | [] => ⟨acc, 0⟩
  | d :: ds =>
    let step := multiplyRows acc (BitVec.ofInt w (d : ℤ)) w
    let rest := multiplyChain w step.bits ds
    ⟨rest.bits, step.gates + rest.gates⟩

theorem multiplyChain_spec (w : ℕ) (a : ℤ) (ds : List ℕ) :
    multiplyChain w (BitVec.ofInt w a) ds =
      ⟨BitVec.ofInt w (a * (ds.prod : ℤ)), ds.length * (8*w^2)⟩ := by
  induction ds generalizing a with
  | nil => simp [multiplyChain]
  | cons d ds ih =>
    simp only [multiplyChain, multiplyRows_spec, ← BitVec.ofInt_mul, ih, List.prod_cons,
      List.length_cons, Nat.cast_mul, mul_assoc, Nat.succ_mul, Nat.add_comm]

def normalizeCell (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (j : Cell m n) :
    Result (rationalInputSize G t + 1) :=
  multiplyChain _ (BitVec.ofInt _ (entry G t j).num) (factors G t j)

private theorem cleared_entry_size (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (j : Cell m n) :
    (clearEntry (denominatorProduct G t) (entry G t j)).natAbs.size ≤ rationalInputSize G t := by
  let A := denseSize (G.map Rat.num) (fun r => (t r).num) 0
  have ⟨_, _, hm, ht⟩ := dense_input_bounds (G.map Rat.num) (fun r => (t r).num) 0 A (le_refl _)
  have he : (entry G t j).num.natAbs.size ≤ A := by
    rcases j with ⟨r,c⟩
    exact Fin.cases (ht r) (hm r) c
  exact (cleared_numerator_size_le _ _ _ (denominator_product_le G t)).trans
    (Nat.add_le_add_right he _)

/-- Every partial product, including the original numerator, fits in the
signed accumulator. This statement also covers negative numerators and zero. -/
theorem prefix_size_le (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (j : Cell m n)
    (done remaining : List ℕ) (split : factors G t j = done ++ remaining) :
    ((entry G t j).num * (done.prod : ℤ)).natAbs.size ≤ rationalInputSize G t := by
  have positive : 0 < remaining.prod := by
    apply List.prod_pos
    intro a ha
    have mem : a ∈ factors G t j := split ▸ List.mem_append_right _ ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact (entry G t i).den_pos
  have partialProd : done.prod ≤ (factors G t j).prod := by
    rw [split, List.prod_append]
    exact Nat.le_mul_of_pos_right _ positive
  have h := cleared_entry_size G t j
  unfold clearEntry at h
  rw [← factors_product G t j, Int.natAbs_mul, Int.natAbs_natCast] at h
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.size_le_size (Nat.mul_le_mul_left _ partialProd)).trans h

theorem normalizeCell_spec (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (j : Cell m n) :
    (normalizeCell G t j).bits.toInt = clearEntry (denominatorProduct G t) (entry G t j) ∧
    (normalizeCell G t j).gates = (m*(n+1)-1) * (8*(rationalInputSize G t+1)^2) := by
  rw [normalizeCell, multiplyChain_spec, factors_product]
  constructor
  · change (BitVec.ofInt _ (clearEntry _ _)).toInt = _
    have h := Nat.size_le.mp (cleared_entry_size G t j)
    have bound : |clearEntry (denominatorProduct G t) (entry G t j)| <
        (2 : ℤ)^rationalInputSize G t := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) (abs_lt.mp bound).1.le (abs_lt.mp bound).2
  · simp [factors, List.length_erase_of_mem (mem_cells j), cells_length]

def totalGates (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : ℕ :=
  ∑ r : Fin m, ∑ c : Fin (n+1), (normalizeCell G t (r,c)).gates

private theorem cell_count_le (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    m*(n+1) ≤ rationalInputSize G t := by
  have hm : m*n ≤ ∑ r, ∑ c, (1 + (G r c).num.natAbs.size) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun (r : Fin m) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (c : Fin n) _ =>
        Nat.le_add_right 1 (G r c).num.natAbs.size)
  unfold rationalInputSize denseSize
  simp only [Matrix.map_apply, Nat.mul_succ]
  omega

/-- The output words decode to every entry of the denominator-cleared
basis and target. All cell circuits together use at most
`8 L² (L+1)²` Boolean gates for arithmetic on the loaded words. -/
theorem normalization_spec (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    (∀ r c, (normalizeCell G t (r, c.succ)).bits.toInt = clearedBasis G t r c) ∧
    (∀ r, (normalizeCell G t (r, 0)).bits.toInt = clearedTarget G t r) ∧
    totalGates G t ≤ 8*(rationalInputSize G t)^2*(rationalInputSize G t+1)^2 := by
  refine ⟨fun r c => (normalizeCell_spec G t (r,c.succ)).1,
    fun r => (normalizeCell_spec G t (r,0)).1, ?_⟩
  let K := m*(n+1)
  let L := rationalInputSize G t
  have hk : K ≤ L := cell_count_le G t
  calc
    totalGates G t = K * ((K-1) * (8*(L+1)^2)) := by
      simp [totalGates, fun j => (normalizeCell_spec G t j).2, K, L, Nat.mul_assoc]
    _ ≤ L * (L * (8*(L+1)^2)) := by gcongr; omega
    _ = _ := by ring

open CoupledCVPSubsetEncoding CoupledCVPWireLift

/-- Serialize the signed outputs of the normalization circuits in the dense
integer search format. The search query uses zero for the threshold field. -/
def normalizedDense (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : Dense where
  rows := m
  cols := n
  matrix := fun r c => signedBits (normalizeCell G t (r,c.succ)).bits.toInt
  target := fun r => signedBits (normalizeCell G t (r,0)).bits.toInt
  threshold := []

private theorem matrix_word (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (r : Fin m) (c : Fin n) :
    signedValue ((normalizedDense G t).matrix r c) = clearedBasis G t r c := by
  simpa only [normalizedDense, signedValue_signedBits] using (normalization_spec G t).1 r c

private theorem target_word (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (r : Fin m) :
    signedValue ((normalizedDense G t).target r) = clearedTarget G t r := by
  simpa only [normalizedDense, signedValue_signedBits] using (normalization_spec G t).2.1 r

/-- The normalized wire input is at most quadratic in the original rational
input measure, including the exact field framing used by the transducer. -/
theorem normalized_wire_length (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    (writeDense (normalizedDense G t)).length ≤
      2 * (rationalInputSize G t * (1 + rationalInputSize G t)) + 1 := by
  have rewriteSum (k : ℕ) (f : Fin k → ℕ) :
      (∑ i, (2*f i + 2)) = 2 * ∑ i, (1 + f i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by omega
  have hm : (∑ r, ∑ c, (2*(clearedBasis G t r c).natAbs.size + 2)) =
      2 * ∑ r, ∑ c, (1 + (clearedBasis G t r c).natAbs.size) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => rewriteSum n fun c => (clearedBasis G t r c).natAbs.size
  have ht := rewriteSum m fun r => (clearedTarget G t r).natAbs.size
  have h := cleared_dense_size_le G t
  rw [writeDense_length]
  simp only [normalizedDense, signedBits, Nat.size_eq_bits_len, (normalization_spec G t).1,
    (normalization_spec G t).2.1, List.length_nil]
  change (m+1) + (n+1) + 1 + (∑ r : Fin m, ∑ c : Fin n, (2*(clearedBasis G t r c).natAbs.size+2)) +
    (∑ r : Fin m, (2*(clearedTarget G t r).natAbs.size+2)) ≤ _
  rw [hm, ht]
  unfold denseSize at h
  simp only [Nat.size_zero] at h
  omega

/-- The bit stream emitted from the normalized circuit outputs parses as
the graph query below. Every exact solution of that query returns original
rational CVP coefficients; the scale uses the serialized input length. -/
theorem rational_search_on_emitted_query (G : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (lattice : CVP.ExplicitLattice (Fin m) (Fin n))
    (basis_eq : ∀ r c, lattice.basis r c = (G r c : ℝ)) :
    let d := normalizedDense G t
    let word := writeDense d
    let query := scaledDense (shiftWidth word.length) d
    readDense ((trace word).filterMap Move.output) = some query ∧
      ∀ closest, CVP.Solution (graphQuery query) closest →
        ∃ z : Fin n → ℤ, CVP.latticeVector (graphQuery query).lattice z = closest ∧
          CVP.Solution ⟨lattice, fun r => (t r : ℝ)⟩ (CVP.latticeVector lattice z) := by
  let d := normalizedDense G t
  let ell := (writeDense d).length
  let B : Matrix (Fin m) (Fin n) ℤ := fun r c => signedValue (d.matrix r c)
  let y : Fin m → ℤ := fun r => signedValue (d.target r)
  have hB : B = clearedBasis G t := funext fun r => funext fun c => matrix_word G t r c
  have hy : y = clearedTarget G t := funext fun r => target_word G t r
  change readDense ((trace (writeDense d)).filterMap Move.output) = _ ∧ _
  refine ⟨by rw [trace_writeDense, readDense_writeDense], ?_⟩
  have hlen : denseSize (clearedBasis G t) (clearedTarget G t) 0 ≤ ell := by
    have h : denseSize B y 0 ≤ ell := dense_data_size_le d
    rwa [hB, hy] at h
  have heq : graphQuery (scaledDense (shiftWidth ell) d) =
      scaledInstance (clearedBasis G t) (clearedTarget G t) (binaryScale ell) := by
    rw [graphQuery_scaled]
    change scaledInstance B y (2^shiftWidth ell : ℤ) = _
    simp only [hB, hy, binaryScale, Nat.cast_pow, Nat.cast_ofNat]
  intro closest solution
  change CVP.Solution (graphQuery (scaledDense (shiftWidth ell) d)) closest at solution
  change ∃ z, CVP.latticeVector (graphQuery (scaledDense (shiftWidth ell) d)).lattice z =
    closest ∧ _
  rw [heq] at solution ⊢
  exact rational_solution_of_scale_le G t lattice basis_eq _ (scale_le_binaryScale _ _ 0 ell hlen)
    closest solution

end HomotopicalEncryption.HCP.CoupledCVPRationalWork
