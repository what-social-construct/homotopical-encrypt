module

public import HCP.CoupledCVPDecision
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Binary strings for the subset-sum reduction

Dimensions are unary. A little-endian magnitude uses one continuation bit
before each data bit and a zero terminator. A signed field adds a sign bit.
The syntax permits zero padding and signed zero. Parsing rejects truncated
fields, incorrect field counts, and trailing data. On malformed subset-sum
inputs the reduction emits the empty string, a malformed target instance.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPSubsetEncoding

open CoupledCVPDecision
open scoped BigOperators

abbrev Bits := List Bool
abbrev Reader (α : Type) := Bits → Option (α × Bits)
abbrev Signed := Bool × Bits

def value : Bits → ℕ
  | [] => 0
  | b :: rest => Nat.bit b (value rest)

@[simp] theorem value_bits (x : ℕ) : value x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => simp [value]
  | bit b a h ih => rw [Nat.bits_append_bit _ _ h]; simp [value, ih]

def signedValue (s : Signed) : ℤ :=
  if s.1 then -(value s.2 : ℤ) else (value s.2 : ℤ)

def signedBits (x : ℤ) : Signed := (decide (x < 0), x.natAbs.bits)

@[simp] theorem signedValue_signedBits (x : ℤ) : signedValue (signedBits x) = x := by
  cases x <;> simp [signedValue, signedBits]
  omega

def unary : ℕ → Bits
  | 0 => [false]
  | n+1 => true :: unary n

def readUnary : Reader ℕ
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, tail) => (n+1, tail)

@[simp] theorem readUnary_append (n : ℕ) (tail : Bits) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n <;> simp [unary, readUnary, *]

def field : Bits → Bits
  | [] => [false]
  | b :: rest => true :: b :: field rest

def readField : Reader Bits
  | [] | [true] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest => (readField rest).map fun (word, tail) => (b :: word, tail)

@[simp] theorem readField_append (word tail : Bits) :
    readField (field word ++ tail) = some (word, tail) := by
  induction word <;> simp [field, readField, *]

def signedField (s : Signed) : Bits := s.1 :: field s.2

def readSigned : Reader Signed
  | [] => none
  | sign :: rest => (readField rest).map fun (word, tail) => ((sign, word), tail)

@[simp] theorem readSigned_append (word : Signed) (tail : Bits) :
    readSigned (signedField word ++ tail) = some (word, tail) := by
  cases word
  simp [signedField, readSigned]

def fields {α : Type} (write : α → Bits) : (n : ℕ) → (Fin n → α) → Bits
  | 0, _ => []
  | n+1, f => write (f 0) ++ fields write n (f ∘ Fin.succ)

def readFields {α : Type} (read : Reader α) : (n : ℕ) → Reader (Fin n → α)
  | 0, input => some (Fin.elim0, input)
  | n+1, input => do
    let (head, tail) ← read input
    let (remaining, last) ← readFields read n tail
    return (Fin.cases head remaining, last)

theorem readFields_append {α : Type} (write : α → Bits) (read : Reader α)
    (inverse : ∀ a tail, read (write a ++ tail) = some (a, tail)) (n : ℕ)
    (f : Fin n → α) (tail : Bits) :
    readFields read n (fields write n f ++ tail) = some (f, tail) := by
  induction n with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → α) = f := funext fun i => i.elim0
    simp [fields, readFields, eq]
  | succ n ih =>
    have same : Fin.cases (f 0) (f ∘ Fin.succ) = f := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp [fields, List.append_assoc, readFields, inverse, ih, same]

structure Source where
  items : ℕ
  target : Bits
  weights : Fin items → Bits

structure Dense where
  rows : ℕ
  cols : ℕ
  threshold : Bits
  matrix : Matrix (Fin rows) (Fin cols) Signed
  target : Fin rows → Signed

def writeSource (s : Source) : Bits :=
  unary s.items ++ field s.target ++ fields field s.items s.weights

def readSource (input : Bits) : Option Source := do
  let (n, tail) ← readUnary input
  let (t, rest) ← readField tail
  let (w, []) ← readFields readField n rest | none
  return ⟨n, t, w⟩

@[simp] theorem readSource_writeSource (s : Source) : readSource (writeSource s) = some s := by
  obtain ⟨n, t, w⟩ := s
  have last : readFields readField n (fields field n w) = some (w, []) := by
    simpa using readFields_append field readField readField_append n w []
  simp [writeSource, readSource, List.append_assoc, last]

private theorem readUnary_sound {input tail : Bits} {n : ℕ}
    (h : readUnary input = some (n, tail)) : unary n ++ tail = input := by
  induction input generalizing n tail with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases e : readUnary xs with
      | none => simp [readUnary, e] at h
      | some p =>
        rcases p with ⟨m, ys⟩
        simp [readUnary, e] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [unary] using congrArg (List.cons true) (ih e)

private theorem readField_sound : ∀ {input tail word : Bits},
    readField input = some (word, tail) → field word ++ tail = input
  | [], _, _, h => by simp [readField] at h
  | [true], _, _, h => by simp [readField] at h
  | false :: xs, _, _, h => by
    simp [readField] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: b :: xs, _, _, h => by
    cases e : readField xs with
    | none => simp [readField, e] at h
    | some p =>
      rcases p with ⟨ds, ys⟩
      simp [readField, e] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [field, readField_sound e]

private theorem readFields_sound {α : Type} (write : α → Bits) (read : Reader α)
    (sound : ∀ {input a tail}, read input = some (a, tail) → write a ++ tail = input)
    (n : ℕ) {input tail : Bits} {values : Fin n → α}
    (h : readFields read n input = some (values, tail)) :
    fields write n values ++ tail = input := by
  induction n generalizing input tail with
  | zero =>
    simp [readFields] at h
    simpa [fields] using h.2.symm
  | succ n ih =>
    cases head : read input with
    | none => simp [readFields, head] at h
    | some p =>
      rcases p with ⟨a, rest⟩
      cases more : readFields read n rest with
      | none => simp [readFields, head, more] at h
      | some q =>
        rcases q with ⟨remaining, last⟩
        simp [readFields, head, more] at h
        obtain ⟨rfl, rfl⟩ := h
        have tailEq := ih more
        simpa [fields, Function.comp_def, List.append_assoc, tailEq] using sound head

theorem readSource_sound {input : Bits} {s : Source} (h : readSource input = some s) :
    writeSource s = input := by
  cases first : readUnary input with
  | none => simp [readSource, first] at h
  | some p =>
    rcases p with ⟨n, rest⟩
    cases second : readField rest with
    | none => simp [readSource, first, second] at h
    | some q =>
      rcases q with ⟨t, last⟩
      cases third : readFields readField n last with
      | none => simp [readSource, first, second, third] at h
      | some r =>
        rcases r with ⟨w, trailing⟩
        cases trailing with
        | cons _ _ => simp [readSource, first, second, third] at h
        | nil =>
          simp [readSource, first, second, third] at h
          subst s
          have wEq := readFields_sound field readField readField_sound n third
          simp only [List.append_nil] at wEq
          simpa [writeSource, List.append_assoc, wEq, readField_sound second]
            using readUnary_sound first

def writeDense (d : Dense) : Bits :=
  unary d.rows ++ unary d.cols ++ field d.threshold ++
    fields (fields signedField d.cols) d.rows d.matrix ++ fields signedField d.rows d.target

def readDense (input : Bits) : Option Dense := do
  let (m, tail) ← readUnary input
  let (n, tail) ← readUnary tail
  let (s, rest) ← readField tail
  let (B, rest) ← readFields (readFields readSigned n) m rest
  let (y, []) ← readFields readSigned m rest | none
  return ⟨m, n, s, B, y⟩

@[simp] theorem readDense_writeDense (d : Dense) : readDense (writeDense d) = some d := by
  obtain ⟨m, n, s, B, y⟩ := d
  have rowInv := readFields_append signedField readSigned readSigned_append n
  have matrixInv := readFields_append (fields signedField n) (readFields readSigned n) rowInv m
  have last : readFields readSigned m (fields signedField m y) = some (y, []) := by
    simpa using readFields_append signedField readSigned readSigned_append m y []
  simp [readDense, writeDense, List.append_assoc, matrixInv B (fields signedField m y), last]

private theorem readSigned_sound {input tail : Bits} {s : Signed}
    (h : readSigned input = some (s, tail)) : signedField s ++ tail = input := by
  cases input with
  | nil => simp [readSigned] at h
  | cons b xs =>
    cases e : readField xs with
    | none => simp [readSigned, e] at h
    | some p =>
      rcases p with ⟨ds, rest⟩
      simp [readSigned, e] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [signedField, readField_sound e]

/-- Parsing preserves the exact padded words and signs, including signed zero. -/
theorem readDense_sound {input : Bits} {d : Dense} (h : readDense input = some d) :
    writeDense d = input := by
  cases mRead : readUnary input with
  | none => simp [readDense, mRead] at h
  | some p =>
    rcases p with ⟨m, afterM⟩
    cases nRead : readUnary afterM with
    | none => simp [readDense, mRead, nRead] at h
    | some q =>
      rcases q with ⟨n, afterN⟩
      cases tRead : readField afterN with
      | none => simp [readDense, mRead, nRead, tRead] at h
      | some r =>
        rcases r with ⟨t, afterT⟩
        cases bRead : readFields (readFields readSigned n) m afterT with
        | none => simp [readDense, mRead, nRead, tRead, bRead] at h
        | some b =>
          rcases b with ⟨B, afterB⟩
          cases yRead : readFields readSigned m afterB with
          | none => simp [readDense, mRead, nRead, tRead, bRead, yRead] at h
          | some y =>
            rcases y with ⟨Y, tail⟩
            cases tail with
            | cons _ _ => simp [readDense, mRead, nRead, tRead, bRead, yRead] at h
            | nil =>
              simp [readDense, mRead, nRead, tRead, bRead, yRead] at h
              subst d
              have ys := readFields_sound signedField readSigned readSigned_sound m yRead
              simp only [List.append_nil] at ys
              have bs := readFields_sound _ _ (readFields_sound _ _ readSigned_sound n) m bRead
              simpa [writeDense, List.append_assoc, ys, bs, readField_sound tRead, readUnary_sound nRead]
                using readUnary_sound mRead

/-- Copy the input weight and target words. The new identity rows contain
only literal binary zeros and ones. Numeric input values are never expanded. -/
def reduceSource (s : Source) : Dense where
  rows := s.items + 1
  cols := s.items
  threshold := s.items.bits
  matrix := Fin.cases (fun j => (false, s.weights j))
    (fun i j => (false, if i = j then [true] else []))
  target := Fin.cases (false, s.target) (fun _ => (false, [true]))

def sourceLanguage (input : Bits) : Prop :=
  ∃ s, readSource input = some s ∧ SubsetSum (fun j => value (s.weights j)) (value s.target)

def targetLanguage (input : Bits) : Prop :=
  ∃ d, readDense input = some d ∧ ParityDecision
    (fun i j => signedValue (d.matrix i j)) (fun i => signedValue (d.target i))
    (value d.threshold)

def reduce (input : Bits) : Bits :=
  match readSource input with
  | none => []
  | some s => writeDense (reduceSource s)

private theorem reduced_matrix (s : Source) :
    (fun i j => signedValue ((reduceSource s).matrix i j)) =
      subsetSumCoupling (fun j => value (s.weights j)) := by
  funext i j
  change Fin s.items at j
  change Fin (s.items+1) at i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · change signedValue (false, if k = j then [true] else []) = (if k = j then 1 else 0)
    by_cases eq : k = j <;> simp [eq, signedValue, value]

private theorem reduced_target (s : Source) :
    (fun i => signedValue ((reduceSource s).target i)) = subsetSumTarget s.items (value s.target) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · rfl

/-- On all bit strings, including malformed source data, the reduction
preserves the yes/no answer for the two encoded decision languages. -/
theorem sourceLanguage_iff_targetLanguage (input : Bits) :
    sourceLanguage input ↔ targetLanguage (reduce input) := by
  cases h : readSource input with
  | none => simp [sourceLanguage, targetLanguage, reduce, h, readDense, readUnary]
  | some s =>
    simp only [sourceLanguage, targetLanguage, reduce, h, readDense_writeDense, Option.some.injEq,
      exists_eq_left', reduced_matrix, reduced_target]
    rw [show value (reduceSource s).threshold = s.items from value_bits s.items]
    exact subsetSum_iff_parityDecision (fun j => value (s.weights j)) (value s.target)

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n+1 := by
  induction n <;> simp [unary, *]

@[simp] theorem field_length (s : Bits) : (field s).length = 2*s.length+1 := by
  induction s <;> simp [field, *]
  omega

@[simp] theorem signedField_length (s : Signed) : (signedField s).length = 2*s.2.length+2 := by
  simp [signedField]

theorem fields_length {α : Type} (write : α → Bits) (n : ℕ) (f : Fin n → α) :
    (fields write n f).length = ∑ j, (write (f j)).length := by
  induction n with
  | zero => simp [fields]
  | succ n ih => simp [fields, ih, Fin.sum_univ_succ, Function.comp_def]

theorem value_size_le (word : Bits) : (value word).size ≤ word.length := by
  apply Nat.size_le.mpr
  induction word with
  | nil => simp [value]
  | cons b rest ih =>
    cases b <;> simp [value, Nat.bit, pow_succ] <;> omega

theorem signedValue_size_le (s : Signed) : (signedValue s).natAbs.size ≤ s.2.length := by
  rcases s with ⟨b, ds⟩
  cases b <;> simpa [signedValue] using value_size_le ds

theorem writeSource_length (s : Source) : (writeSource s).length =
    (s.items+1) + (2*s.target.length+1) + ∑ j, (2*(s.weights j).length+1) := by
  simp [writeSource, fields_length, Nat.add_assoc]

theorem writeDense_length (d : Dense) : (writeDense d).length =
    (d.rows+1) + (d.cols+1) + (2*d.threshold.length+1) +
      (∑ r, ∑ c, (2*(d.matrix r c).2.length+2)) + ∑ r, (2*(d.target r).2.length+2) := by
  have matrixLen := fields_length (fields signedField d.cols) d.rows d.matrix
  simp only [fields_length signedField, signedField_length] at matrixLen
  simp [writeDense, matrixLen, fields_length, Nat.add_assoc]

/-- Actual dense bit length dominates dimension, sign and magnitude sizes
even when an integer input field contains padding. -/
theorem dense_data_size_le (d : Dense) :
    1 + d.rows + d.cols + (value d.threshold).size +
      (∑ r, ∑ c, (1+(signedValue (d.matrix r c)).natAbs.size)) +
      ∑ r, (1+(signedValue (d.target r)).natAbs.size) ≤ (writeDense d).length := by
  rw [writeDense_length]
  have hm :
      (∑ r, ∑ c, (1+(signedValue (d.matrix r c)).natAbs.size)) ≤
        ∑ r, ∑ c, (2*(d.matrix r c).2.length+2) := by
    apply Finset.sum_le_sum; intro r _
    apply Finset.sum_le_sum; intro c _
    have := signedValue_size_le (d.matrix r c); omega
  have hy : (∑ r, (1+(signedValue (d.target r)).natAbs.size)) ≤
      ∑ r, (2*(d.target r).2.length+2) := by
    apply Finset.sum_le_sum; intro r _
    have := signedValue_size_le (d.target r); omega
  have := value_size_le d.threshold
  omega

end HomotopicalEncryption.HCP.CoupledCVPSubsetEncoding
