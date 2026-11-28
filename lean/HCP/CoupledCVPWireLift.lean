module

public import HCP.CoupledCVPSize
public import HCP.CoupledCVPSubsetEncoding

@[expose] public section

/-!
# Binary transducer for the scaled integer CVP query

A data head reads the dense signed-magnitude input from left to right.
Two other heads sweep the same read-only input to generate each block of
padding. Every instruction reads and advances the data head, tests the end,
moves a sweep head, or writes one output bit. The control only distinguishes
the two dimension headers, the threshold field and the signed scalar fields.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPWireLift

open CoupledCVPSize CoupledCVPSubsetEncoding CoupledCVPDecision CoupledCVPLift

/-- Each continuation/data pair represents one little-endian magnitude bit. -/
def digits (bs : Bits) : Bits := bs.flatMap fun b => [true, b]

private theorem digits_field (bs tail : Bits) :
    digits bs ++ field tail = field (bs ++ tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp_all [digits, field]

inductive Phase | rows | cols | thresholdFlag | thresholdBit | sign | scalarFlag | scalarBit
inductive Pad | skip | zeros | onesTwice

def dispatch : Phase → Bool → Phase × Pad
  | .rows, true => (.rows, .skip)
  | .rows, false => (.cols, .skip)
  | .cols, true => (.cols, .skip)
  | .cols, false => (.thresholdFlag, .onesTwice)
  | .thresholdFlag, true => (.thresholdBit, .skip)
  | .thresholdFlag, false => (.sign, .skip)
  | .thresholdBit, _ => (.thresholdFlag, .skip)
  | .sign, _ => (.scalarFlag, .zeros)
  | .scalarFlag, true => (.scalarBit, .skip)
  | .scalarFlag, false => (.sign, .skip)
  | .scalarBit, _ => (.scalarFlag, .skip)

def insertDigits (p : ℕ) : Pad → Bits
  | .skip => []
  | .zeros => digits (List.replicate p false)
  | .onesTwice => digits (List.replicate (p+p) true)

def transduce (p : ℕ) (phase : Phase) : Bits → Bits
  | [] => []
  | b :: rest =>
    let action := dispatch phase b
    b :: (insertDigits p action.2 ++ transduce p action.1 rest)

inductive Move | readAdvance | endTest | sweep (s : Step)

def Move.output : Move → Option Bool
  | .sweep s => s.output
  | _ => none

/-- Each raw padding output expands to two distinct output writes. -/
def framedStep : Step → List Move
  | .emit b => [.sweep (.emit true), .sweep (.emit b)]
  | s => [.sweep s]

def frame (ss : List Step) : List Move := ss.flatMap framedStep

private theorem frame_output (ss : List Step) :
    (frame ss).filterMap Move.output = digits (ss.filterMap Step.output) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp_all [frame, framedStep, Move.output, Step.output, digits, List.filterMap]

private theorem frame_length (ss : List Step) : (frame ss).length ≤ 2*ss.length := by
  induction ss with
  | nil => simp [frame]
  | cons s ss ih =>
    cases s <;> simp_all [frame, framedStep] <;> omega

def insertMoves (word : Bits) : Pad → List Move
  | .skip => []
  | .zeros => frame (paddingTrace word false)
  | .onesTwice => frame (paddingTrace word true) ++ frame (paddingTrace word true)

private theorem insertMoves_output (word : Bits) (pad : Pad) :
    (insertMoves word pad).filterMap Move.output = insertDigits (shiftWidth word.length) pad := by
  cases pad with
  | skip => rfl
  | zeros => simp only [insertMoves, insertDigits, frame_output, paddingTrace_output]
  | onesTwice =>
    simp only [insertMoves, insertDigits, List.filterMap_append, frame_output, paddingTrace_output,
      List.replicate_add, digits, List.flatMap_append]

private theorem insertMoves_time (word : Bits) (pad : Pad) : (insertMoves word pad).length ≤
    4*(17*word.length^2+23*word.length+6) := by
  have aux (b : Bool) := frame_length (paddingTrace word b)
  simp only [paddingTrace_length] at aux
  cases pad <;> simp [insertMoves] <;> have := aux true <;> have := aux false <;> omega

def run (whole : Bits) (phase : Phase) : Bits → List Move
  | [] => [.endTest]
  | b :: rest =>
    let action := dispatch phase b
    .readAdvance :: .sweep (.emit b) :: (insertMoves whole action.2 ++ run whole action.1 rest)

def trace (input : Bits) : List Move := run input .rows input

private theorem run_output (whole rest : Bits) (phase : Phase) :
    (run whole phase rest).filterMap Move.output = transduce (shiftWidth whole.length) phase rest := by
  induction rest generalizing phase with
  | nil => rfl
  | cons b rest ih => simp [run, transduce, Move.output, Step.output, ih, insertMoves_output, List.filterMap]

/-- A bound for every bit string, including strings that do not parse. -/
theorem trace_time (input : Bits) : (trace input).length ≤
    input.length * (2+4*(17*input.length^2+23*input.length+6)) + 1 := by
  let k := 4*(17*input.length^2+23*input.length+6)
  have bound (phase : Phase) (rest : Bits) :
      (run input phase rest).length ≤ rest.length * (2+k) + 1 := by
    induction rest generalizing phase with
    | nil => simp [run]
    | cons b rest ih =>
      have h := ih (dispatch phase b).1
      have hp : (insertMoves input (dispatch phase b).2).length ≤ k := insertMoves_time _ _
      simp only [run, List.length_cons, List.length_append, Nat.succ_mul]
      omega
  exact bound .rows input

def padSigned (p : ℕ) (s : Signed) : Signed := (s.1, List.replicate p false ++ s.2)

def scaledDense (p : ℕ) (d : Dense) : Dense where
  rows := d.rows
  cols := d.cols
  threshold := List.replicate (p+p) true ++ d.threshold
  matrix := fun i j => padSigned p (d.matrix i j)
  target := fun i => padSigned p (d.target i)

private theorem rows_phase (p n : ℕ) (tail : Bits) :
    transduce p .rows (unary n ++ tail) = unary n ++ transduce p .cols tail := by
  induction n <;> simp [unary, transduce, dispatch, insertDigits, *]

private theorem cols_phase (p n : ℕ) (tail : Bits) :
    transduce p .cols (unary n ++ tail) =
      unary n ++ digits (List.replicate (p+p) true) ++ transduce p .thresholdFlag tail := by
  induction n <;> simp [unary, transduce, dispatch, insertDigits, *, List.append_assoc]

private theorem threshold_phase (p : ℕ) (bs tail : Bits) :
    transduce p .thresholdFlag (field bs ++ tail) = field bs ++ transduce p .sign tail := by
  induction bs <;> simp [field, transduce, dispatch, insertDigits, *]

private theorem scalar_phase (p : ℕ) (bs tail : Bits) :
    transduce p .scalarFlag (field bs ++ tail) = field bs ++ transduce p .sign tail := by
  induction bs <;> simp [field, transduce, dispatch, insertDigits, *]

private theorem sign_phase (p : ℕ) (s : Signed) (tail : Bits) :
    transduce p .sign (signedField s ++ tail) =
      signedField (padSigned p s) ++ transduce p .sign tail := by
  simp [signedField, transduce, dispatch, insertDigits, scalar_phase, padSigned,
    ← List.append_assoc, digits_field]

private theorem fields_phase {α : Type} (p : ℕ) (a b : α → Bits)
    (agreement : ∀ x tail, transduce p .sign (a x ++ tail) = b x ++ transduce p .sign tail)
    (n : ℕ) (xs : Fin n → α) (tail : Bits) :
    transduce p .sign (fields a n xs ++ tail) = fields b n xs ++ transduce p .sign tail := by
  induction n with
  | zero => simp [fields]
  | succ n ih => simp [fields, List.append_assoc, agreement, ih]

private theorem fields_map {α β : Type} (w : β → Bits) (g : α → β) (n : ℕ)
    (f : Fin n → α) : fields (fun x => w (g x)) n f = fields w n (fun i => g (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fields, ih, Function.comp_def]

/-- On every valid dense input, the emitted word is the entire scaled query. -/
theorem trace_writeDense (d : Dense) : (trace (writeDense d)).filterMap Move.output =
    writeDense (scaledDense (shiftWidth (writeDense d).length) d) := by
  let p := shiftWidth (writeDense d).length
  let y := d.target
  let B := d.matrix
  have scalar := fields_phase p signedField (fun s => signedField (padSigned p s)) (sign_phase p)
  have rows (row : Fin d.cols → Signed) (tail : Bits) :
      transduce p .sign (fields signedField d.cols row ++ tail) =
        fields signedField d.cols (fun j => padSigned p (row j)) ++ transduce p .sign tail := by
    simpa only [fields_map] using scalar d.cols row tail
  have hs := fields_phase p _ _ rows d.rows B (fields signedField d.rows y)
  have hy := scalar d.rows y []
  simp only [List.append_nil, transduce] at hy
  change (run (writeDense d) .rows (writeDense d)).filterMap _ = _
  rw [run_output]
  change transduce p .rows (writeDense d) = writeDense (scaledDense p d)
  simp only [writeDense, scaledDense, List.append_assoc, rows_phase, cols_phase, threshold_phase]
  rw [hs, hy]
  have hm := fields_map (fields signedField d.cols)
    (fun (row : Fin d.cols → Signed) j => padSigned p (row j)) d.rows B
  have ht := fields_map signedField (padSigned p) d.rows y
  rw [hm, ht]
  simp only [← List.append_assoc, digits_field, B, y]

private theorem value_eq_magnitude (bs : Bits) : value bs = magnitude bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [value, magnitude, ih, Nat.bit, two_mul]

private theorem signedValue_padSigned (p : ℕ) (s : Signed) :
    signedValue (padSigned p s) = (2^p : ℤ) * signedValue s := by
  rcases s with ⟨sign, bs⟩
  cases sign <;> simp [padSigned, signedValue, value_eq_magnitude, magnitude_shift]

private theorem cutoff_value (p : ℕ) (bs : Bits) :
    (value (List.replicate (p+p) true ++ bs) : ℤ) =
      (2^p : ℤ)^2 * ((value bs : ℤ)+1)-1 := by
  have h := magnitude_cutoff (p+p) bs
  rw [pow_add, ← sq] at h
  have h' : (magnitude (List.replicate (p+p) true ++ bs) : ℤ)+1 =
      (2^p : ℤ)^2 * ((magnitude bs : ℤ)+1) := by exact_mod_cast h
  rw [value_eq_magnitude, value_eq_magnitude]
  omega

private theorem cost_scaled {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ)
    (z : Fin n → ℤ) (M : ℤ) :
    cost (fun r c => M * G r c) (fun r => M * t r) z =
      M^2 * sourceCost G t z + coefficientCost z := by
  unfold cost sourceCost
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h : (∑ c, (M * G r c) * z c) = M * (∑ c, G r c * z c) := by
    simp [Finset.mul_sum, mul_assoc]
  rw [h, ← mul_sub, mul_pow]

/-- The complete bit query has the same yes/no answer on each encoded
full-column-rank integer source, including signed zero and padded magnitudes. -/
theorem decision_iff_output (d : Dense)
    (full : Function.Injective (Matrix.mulVec (Matrix.map
      (fun (r : Fin d.rows) (c : Fin d.cols) => signedValue (d.matrix r c)) (Int.cast : ℤ → ℝ)))) :
    (∃ z, sourceCost (fun r c => signedValue (d.matrix r c))
      (fun r => signedValue (d.target r)) z ≤ (value d.threshold : ℤ)) ↔
        targetLanguage ((trace (writeDense d)).filterMap Move.output) := by
  let p := shiftWidth (writeDense d).length
  let G : Matrix (Fin d.rows) (Fin d.cols) ℤ := fun r c => signedValue (d.matrix r c)
  let t : Fin d.rows → ℤ := fun r => signedValue (d.target r)
  have h := threshold_iff_at_binaryScale G t full (value d.threshold) (writeDense d).length
    (dense_data_size_le d)
  simp only [squaredDistance_eq_scaledCost, Int.cast_le] at h
  rw [trace_writeDense]
  simp only [targetLanguage, readDense_writeDense, Option.some.injEq, exists_eq_left',
    ParityDecision, scaledDense, signedValue_padSigned, cutoff_value]
  change (∃ z, sourceCost G t z ≤ (value d.threshold : ℤ)) ↔
    ∃ z, cost (fun r c => (2^p : ℤ) * G r c) (fun r => (2^p : ℤ) * t r) z ≤
      (2^p : ℤ)^2 * ((value d.threshold : ℤ)+1)-1
  simp only [cost_scaled G t]
  simpa only [binaryScale, Nat.cast_pow, Nat.cast_ofNat, p] using h


/-- Interpret the emitted matrix and parity target as a closest-vector query. -/
noncomputable def graphQuery (d : Dense) :=
  scaledInstance (fun r c => signedValue (d.matrix r c)) (fun r => signedValue (d.target r)) 1

theorem graphQuery_scaled (d : Dense) (p : ℕ) : graphQuery (scaledDense p d) =
    scaledInstance (fun r c => signedValue (d.matrix r c))
      (fun r => signedValue (d.target r)) (2^p : ℤ) := by
  unfold graphQuery scaledInstance
  congr 1
  · apply congrArg CoupledCVP.graphLattice
    ext r c
    change (1 : ℤ) • signedValue ((scaledDense p d).matrix r c) =
      (2^p : ℤ) • signedValue (d.matrix r c)
    simp [scaledDense, signedValue_padSigned]
  · simp [scaledTarget, scaledDense, signedValue_padSigned]

/-- The exact solver on the emitted graph query returns the cochain with
information coefficients minimizing the original integer source objective. -/
theorem search_output_coefficients (d : Dense)
    (full : Function.Injective (Matrix.mulVec (Matrix.map
      (fun (r : Fin d.rows) (c : Fin d.cols) => signedValue (d.matrix r c)) (Int.cast : ℤ → ℝ))))
    (closest : CVP.AmbientVector (Sheaf.HCPCoupledFamily.Index (Fin d.rows) (Fin d.cols)))
    (solution : CVP.Solution (graphQuery (scaledDense (shiftWidth (writeDense d).length) d)) closest) :
    ∃ z : Fin d.cols → ℤ,
      CVP.latticeVector (graphQuery (scaledDense (shiftWidth (writeDense d).length) d)).lattice z =
        closest ∧ ∀ w, sourceCost (fun r c => signedValue (d.matrix r c))
          (fun r => signedValue (d.target r)) z ≤
          sourceCost (fun r c => signedValue (d.matrix r c)) (fun r => signedValue (d.target r)) w := by
  let G : Matrix (Fin d.rows) (Fin d.cols) ℤ := fun r c => signedValue (d.matrix r c)
  let t : Fin d.rows → ℤ := fun r => signedValue (d.target r)
  have hlen : denseSize G t 0 ≤ (writeDense d).length := by
    refine le_trans ?_ (dense_data_size_le d)
    change denseSize G t 0 ≤ denseSize G t (value d.threshold)
    simp [denseSize]
  rw [graphQuery_scaled] at solution ⊢
  change CVP.Solution (scaledInstance G t (2^(shiftWidth (writeDense d).length) : ℤ)) closest at solution
  change ∃ z : Fin d.cols → ℤ,
    CVP.latticeVector (scaledInstance G t (2^(shiftWidth (writeDense d).length) : ℤ)).lattice z =
      closest ∧ ∀ w, sourceCost G t z ≤ sourceCost G t w
  have h := coefficients_solve_at_binaryScale G t full (writeDense d).length hlen closest
  simpa only [binaryScale, Nat.cast_pow, Nat.cast_ofNat] using h (by
    simpa only [binaryScale, Nat.cast_pow, Nat.cast_ofNat, G, t] using solution)

end HomotopicalEncryption.HCP.CoupledCVPWireLift
