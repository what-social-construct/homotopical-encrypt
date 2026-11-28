module

public import HCP.CoupledCVPSubsetEncoding

@[expose] public section

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPSubsetEncoding

open scoped BigOperators

private theorem reduced_length_bound (s : Source) :
    (writeDense (reduceSource s)).length ≤ 12 * ((writeSource s).length+1)^2 := by
  have idrow (i : Fin s.items) :
      (∑ j : Fin s.items, (2*(if i = j then [true] else ([] : Bits)).length+2)) ≤ 4*s.items := by
    calc
      _ ≤ ∑ _j : Fin s.items, 4 := by
        apply Finset.sum_le_sum; intro j _
        split <;> decide
      _ = _ := by simp [Nat.mul_comm]
  have allId :
      (∑ i : Fin s.items, ∑ j : Fin s.items, (2*(if i = j then [true] else ([] : Bits)).length+2))
        ≤ s.items*(4*s.items) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => idrow i)
  have entries : (∑ j, (2*(s.weights j).length+2)) =
      (∑ j, (2*(s.weights j).length+1)) + s.items := by
    calc
      _ = ∑ j, ((2*(s.weights j).length+1)+1) := rfl
      _ = _ := by simp [Finset.sum_add_distrib]
  have nle : s.items ≤ (writeSource s).length := by rw [writeSource_length]; omega
  have width : s.items.size ≤ s.items := Nat.size_le.mpr (@Nat.lt_two_pow_self _)
  have nsq := Nat.pow_le_pow_left nle 2
  have matrixLen : (∑ i : Fin (s.items+1), ∑ j : Fin s.items,
      (2*((reduceSource s).matrix i j).2.length+2)) =
      (∑ j, (2*(s.weights j).length+2)) +
        ∑ i : Fin s.items, ∑ j : Fin s.items, (2*(if i = j then [true] else ([] : Bits)).length+2) := by
    rw [Fin.sum_univ_succ]; rfl
  have targetLen : (∑ i : Fin (s.items+1), (2*((reduceSource s).target i).2.length+2)) =
      (2*s.target.length+2) + s.items*4 := by
    rw [Fin.sum_univ_succ]
    change 2*s.target.length+2 + (∑ _i : Fin s.items, 4) = _
    simp
  rw [writeDense_length]
  change (s.items+1+1) + (s.items+1) + (2*s.items.bits.length+1) +
    (∑ i : Fin (s.items+1), ∑ j : Fin s.items, (2*((reduceSource s).matrix i j).2.length+2)) +
    (∑ i : Fin (s.items+1), (2*((reduceSource s).target i).2.length+2)) ≤ _
  rw [matrixLen, targetLen, entries, Nat.size_eq_bits_len]
  have len := writeSource_length s
  nlinarith only [len, width, nle, nsq, allId, Nat.zero_le (writeSource s).length]

/-- Every input, including a malformed prefix, produces at most a quadratic
number of output bits. Output size alone imposes no bound on computation. -/
theorem reduce_length (input : Bits) :
    (reduce input).length ≤ 12*(input.length+1)^2 := by
  cases h : readSource input with
  | none => simp [reduce, h]
  | some s =>
    simpa only [reduce, h, readSource_sound h] using reduced_length_bound s

/-- A streaming parser returns its result and the number of input bits it
inspected. Empty input contains no bit to inspect. -/
abbrev Scan (α : Type) := Bits → Option (α × Bits) × ℕ

def unread {α : Type} : Option (α × Bits) → ℕ
  | none => 0
  | some (_, rest) => rest.length

def conserving {α : Type} (p : Scan α) : Prop :=
  ∀ input, (p input).2 + unread (p input).1 ≤ input.length

def scanPure {α : Type} (a : α) : Scan α := fun input => (some (a, input), 0)

def thenScan {α β : Type} (p : Scan α) (next : α → Scan β) : Scan β := fun input =>
  match p input with
  | (none, k) => (none, k)
  | (some (a, rest), k) =>
    let (r, l) := next a rest
    (r, k+l)

private theorem pure_conserves {α : Type} (a : α) : conserving (scanPure a) := by
  simp [conserving, scanPure, unread]

private theorem then_conserves {α β : Type} {p : Scan α} {f : α → Scan β}
    (hp : conserving p) (hf : ∀ a, conserving (f a)) : conserving (thenScan p f) := by
  intro input
  have e := hp input
  cases h : p input with
  | mk r k =>
    cases r with
    | none => simpa [thenScan, h, unread] using e
    | some p =>
      rcases p with ⟨a, tail⟩
      have e' := hf a tail
      simp [h, unread] at e
      simp [thenScan, h]
      omega

def scanUnary : Scan ℕ
  | [] => (none, 0)
  | false :: xs => (some (0, xs), 1)
  | true :: xs =>
    let (r, k) := scanUnary xs
    (r.map (fun (n, tail) => (n+1, tail)), k+1)

def scanField : Scan Bits
  | [] => (none, 0)
  | [true] => (none, 1)
  | false :: xs => (some ([], xs), 1)
  | true :: b :: xs =>
    let (r, k) := scanField xs
    (r.map (fun (word, tail) => (b::word, tail)), k+2)

private theorem unary_correct (input : Bits) : (scanUnary input).1 = readUnary input := by
  induction input with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [scanUnary, readUnary, ih]

private theorem field_correct : ∀ input : Bits, (scanField input).1 = readField input
  | [] | [true] | false :: _ => rfl
  | true :: b :: xs => by simp [scanField, readField, field_correct xs]

private theorem map_unread {α β : Type} (f : α → β) (r : Option (α × Bits)) :
    unread (r.map (fun (a, tail) => (f a, tail))) = unread r := by
  cases r <;> rfl

private theorem unary_conserves : conserving scanUnary := by
  intro input
  induction input with
  | nil => decide
  | cons b xs ih =>
    cases b
    · simp [scanUnary, unread, Nat.add_comm]
    · cases e : (scanUnary xs).1 with
      | none => simp [scanUnary, e, unread] at *; omega
      | some p => rcases p with ⟨n, rest⟩; simp [scanUnary, e, unread] at *; omega

private theorem field_conserves : ∀ input : Bits,
    (scanField input).2 + unread (scanField input).1 ≤ input.length
  | [] | [true] => by decide
  | false :: xs => by simp [scanField, unread, Nat.add_comm]
  | true :: b :: xs => by
    simpa [scanField, map_unread, Nat.add_right_comm] using
      Nat.add_le_add_right (field_conserves xs) 2

def scanFields : (n : ℕ) → Scan (Fin n → Bits)
  | 0 => scanPure Fin.elim0
  | n+1 => thenScan scanField fun b =>
      thenScan (scanFields n) fun bs => scanPure (Fin.cases b bs)

private theorem fields_correct (n : ℕ) (input : Bits) :
    (scanFields n input).1 = readFields readField n input := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases h : scanField input with
    | mk r k =>
      have h' := field_correct input
      rw [h] at h'
      cases r with
      | none => simp [scanFields, thenScan, readFields, h, ← h']
      | some p =>
        rcases p with ⟨b, xs⟩
        cases e : scanFields n xs with
        | mk q l =>
          have e' := ih xs
          rw [e] at e'
          cases q with
          | none => simp [scanFields, thenScan, readFields, h, e, ← h', ← e']
          | some q => rcases q with ⟨bs, tail⟩; simp [scanFields, thenScan, readFields, scanPure, h, e, ← h', ← e']

private theorem fields_conserves (n : ℕ) : conserving (scanFields n) := by
  induction n with
  | zero => exact pure_conserves _
  | succ n ih =>
    exact then_conserves field_conserves (fun b => then_conserves ih (fun bs => pure_conserves _))

def scanEnd : Scan Unit
  | [] => (some ((), []), 0)
  | _ :: _ => (none, 1)

private theorem end_conserves : conserving scanEnd := by
  intro input
  cases input <;> simp [scanEnd, unread]

def scanSource : Scan Source :=
  thenScan scanUnary fun n => thenScan scanField fun t =>
    thenScan (scanFields n) fun ws => thenScan scanEnd fun _ => scanPure ⟨n, t, ws⟩

theorem scanSource_correct (input : Bits) :
    ((scanSource input).1.map Prod.fst) = readSource input := by
  cases u : scanUnary input with
  | mk r k =>
    have u' := unary_correct input
    rw [u] at u'
    cases r with
    | none => simp [scanSource, thenScan, readSource, u, ← u']
    | some p =>
      rcases p with ⟨n, xs⟩
      cases t : scanField xs with
      | mk r l =>
        have t' := field_correct xs
        rw [t] at t'
        cases r with
        | none => simp [scanSource, thenScan, readSource, u, t, ← u', ← t']
        | some p =>
          rcases p with ⟨target, ys⟩
          cases w : scanFields n ys with
          | mk r j =>
            have w' := fields_correct n ys
            rw [w] at w'
            cases r with
            | none => simp [scanSource, thenScan, readSource, u, t, w, ← u', ← t', ← w']
            | some p =>
              rcases p with ⟨ws, tail⟩
              cases tail <;> simp [scanSource, thenScan, scanEnd, scanPure, readSource,
                u, t, w, ← u', ← t', ← w']

theorem scanSource_work (input : Bits) : (scanSource input).2 ≤ input.length := by
  have h : conserving scanSource := then_conserves unary_conserves (fun _ =>
    then_conserves field_conserves (fun _ => then_conserves (fields_conserves _)
      (fun _ => then_conserves end_conserves (fun _ => pure_conserves _))))
  have := h input
  omega

/-- Little-endian binary increment. Each step examines one digit or the
end of the word and changes that position. The suffix after the carry is shared. -/
def carry : Bits → Bits × ℕ
  | [] => ([true], 1)
  | false :: bs => (true :: bs, 1)
  | true :: bs =>
    let (ds, k) := carry bs
    (false :: ds, k+1)

theorem carry_bits (n : ℕ) : (carry n.bits).1 = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b a h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b with
    | false => simp [carry, Nat.bit]
    | true =>
      have eq : Nat.bit true a + 1 = 2*(a+1) := by simp [Nat.bit]; omega
      rw [eq, Nat.bit0_bits _ (Nat.succ_ne_zero _)]
      simp [carry, ih]

theorem carry_work (w : Bits) : (carry w).2 ≤ w.length+1 := by
  induction w with
  | nil => decide
  | cons b bs ih => cases b <;> simp [carry]; omega

/-- Count a unary dimension into a binary threshold by repeated increment. -/
def countBinary : ℕ → Bits × ℕ
  | 0 => ([], 0)
  | n+1 =>
    let (word, k) := countBinary n
    let (out, l) := carry word
    (out, k+l+1)

theorem countBinary_bits (n : ℕ) : (countBinary n).1 = n.bits := by
  induction n <;> simp [countBinary, *, carry_bits]

theorem countBinary_work (n : ℕ) : (countBinary n).2 ≤ (n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hc := carry_work (countBinary n).1
    have hw : n.size ≤ n := Nat.size_le.mpr (@Nat.lt_two_pow_self _)
    rw [countBinary_bits, Nat.size_eq_bits_len] at hc
    simp only [countBinary, countBinary_bits]
    nlinarith

theorem thenScan_result {α β : Type} (p : Scan α) (f : α → Scan β) (input : Bits) :
    (thenScan p f input).1 = (p input).1.bind (fun (a, tail) => (f a tail).1) := by
  cases h : p input with
  | mk r k => cases r <;> simp [thenScan, h]

/-- Rewind to the first weight by scanning just the two header fields. -/
def scanHeader : Scan Unit := thenScan scanUnary fun _ => thenScan scanField fun _ => scanPure ()

theorem header_at_weights (s : Source) :
    (scanHeader (writeSource s)).1 = some ((), fields field s.items s.weights) := by
  simp [scanHeader, thenScan_result, unary_correct, field_correct, writeSource,
    List.append_assoc, scanPure]

theorem header_work (w : Bits) : (scanHeader w).2 ≤ w.length := by
  have h : conserving scanHeader :=
    then_conserves unary_conserves (fun _ => then_conserves field_conserves (fun _ => pure_conserves _))
  have := h w
  omega

/-- Copy the weight row directly from the wire. The sole state bit indicates
whether the next input position starts a new field and needs a positive sign.
The counter measures inspected input bits. -/
def copySigned (start : Bool) : Bits → Bits × ℕ
  | [] => ([], 0)
  | [true] => ([], 1)
  | false :: tail =>
    let (rest, k) := copySigned true tail
    ((if start then [false] else []) ++ false :: rest, k+1)
  | true :: b :: tail =>
    let (rest, k) := copySigned false tail
    ((if start then [false] else []) ++ true :: b :: rest, k+2)

theorem copySigned_work : ∀ (start : Bool) (w : Bits), (copySigned start w).2 = w.length
  | _, [] | _, [true] => rfl
  | _, false :: tail => by simp [copySigned, copySigned_work true tail]
  | _, true :: _ :: tail => by simp [copySigned, copySigned_work false tail]

theorem copySigned_field (w rest : Bits) (start : Bool) :
    (copySigned start (field w ++ rest)).1 =
      (if start then [false] else []) ++ field w ++ (copySigned true rest).1 := by
  induction w generalizing start with
  | nil => simp [field, copySigned, List.append_assoc]
  | cons b bs ih => simp [field, copySigned, ih, List.append_assoc]

theorem copySigned_row (n : ℕ) (ws : Fin n → Bits) :
    (copySigned true (fields field n ws)).1 =
      fields signedField n (fun j => (false, ws j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [fields, copySigned_field, ih, signedField, Function.comp_def]

/-- Unary comparison of the two cell positions, charging one visit for each
pair of cursor positions examined. -/
def samePosition : ℕ → ℕ → Bool × ℕ
  | 0, 0 => (true, 1)
  | 0, _+1 | _+1, 0 => (false, 1)
  | i+1, j+1 => let (b,k) := samePosition i j; (b,k+1)

theorem samePosition_ok (i j : ℕ) : (samePosition i j).1 = decide (i=j) := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih => cases j <;> simp [samePosition, ih]

theorem samePosition_work (i j : ℕ) : (samePosition i j).2 ≤ i+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [samePosition]
  | succ i ih => cases j with
    | zero => simp [samePosition]
    | succ j => simpa [samePosition] using Nat.succ_le_succ (ih j)

/-- Visit a row or column in order, joining successive output streams and
charging one control visit for each loop test. -/
def wireLoop : (n : ℕ) → (Fin n → Bits × ℕ) → Bits × ℕ
  | 0, _ => ([], 1)
  | n+1, op =>
    let (head, k) := op 0
    let (tail, l) := wireLoop n (op ∘ Fin.succ)
    (head ++ tail, k+l+1)

theorem wireLoop_out {α : Type} (n : ℕ) (op : Fin n → Bits × ℕ) (enc : α → Bits)
    (data : Fin n → α) (h : ∀ i, (op i).1 = enc (data i)) :
    (wireLoop n op).1 = fields enc n data := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wireLoop, fields, h 0, ih (op ∘ Fin.succ) (data ∘ Fin.succ) (fun i => h i.succ)]

theorem wireLoop_work (n c : ℕ) (op : Fin n → Bits × ℕ) (h : ∀ i, (op i).2 ≤ c) :
    (wireLoop n op).2 ≤ n*(c+1)+1 := by
  induction n with
  | zero => simp [wireLoop]
  | succ n ih =>
    have tail := ih (op ∘ Fin.succ) (fun i => h i.succ)
    have head := h 0
    simp only [wireLoop]
    nlinarith

def identityCell (i j : ℕ) : Bits × ℕ :=
  let (b,k) := samePosition i j
  (signedField (false, if b then [true] else []), k)

def identityGrid (n : ℕ) : Bits × ℕ :=
  wireLoop n fun i => wireLoop n fun j => identityCell i.val j.val

theorem identityGrid_out (n : ℕ) :
    (identityGrid n).1 = fields (fields signedField n) n
      (fun i j : Fin n => (false, if i = j then [true] else [])) := by
  apply wireLoop_out
  intro i
  apply wireLoop_out
  intro j
  simp [identityCell, samePosition_ok, Fin.ext_iff]

theorem identityGrid_work (n : ℕ) :
    (identityGrid n).2 ≤ n*(n*(n+1)+2)+1 := by
  apply wireLoop_work
  intro i
  apply wireLoop_work
  intro j
  have bound := samePosition_work i.val j.val
  have hi := i.isLt
  simpa [identityCell] using (show (samePosition i.val j.val).2 ≤ n by omega)

def layout (n : ℕ) (t binaryN weights grid : Bits) : Bits :=
  unary (n+1) ++ unary n ++ field binaryN ++ weights ++ grid ++ signedField (false,t) ++
    fields signedField n (fun _ => (false,[true]))

private theorem layout_eq (s : Source) :
    layout s.items s.target s.items.bits
      (fields signedField s.items (fun j => (false, s.weights j)))
      (fields (fields signedField s.items) s.items
        (fun i j : Fin s.items => (false, if i=j then [true] else []))) =
    writeDense (reduceSource s) := by
  simp [layout, writeDense, reduceSource, fields, Function.comp_def, List.append_assoc]

/-- An output-stream cost model. The counter charges binary carry visits,
weight input bits read, unary cursor comparisons and row/column loop tests,
one write per emitted bit, unary header and parity-loop control, and visits
to the two magnitude words while encoding the threshold and parity target.
Stream juxtaposition means sequential output to the same sink. -/
def emitSource (s : Source) (rawWeights : Bits) : Bits × ℕ :=
  let n := s.items
  let (binaryN, carrySteps) := countBinary n
  let (weights, copySteps) := copySigned true rawWeights
  let (grid, gridSteps) := identityGrid n
  let out := layout n s.target binaryN weights grid
  (out, carrySteps + copySteps + gridSteps + out.length + 4*n + binaryN.length + s.target.length + 8)

theorem emitSource_out (s : Source) :
    (emitSource s (fields field s.items s.weights)).1 = writeDense (reduceSource s) := by
  simp only [emitSource, countBinary_bits, copySigned_row, identityGrid_out, layout_eq]

theorem emitSource_work (s : Source) :
    (emitSource s (fields field s.items s.weights)).2 ≤ 30*((writeSource s).length+1)^3 := by
  let n := s.items
  let L := (writeSource s).length
  have nle : n ≤ L := by simp [n,L,writeSource]; omega
  have targetLen : s.target.length ≤ L := by simp [L,writeSource]; omega
  have weightsLen : (fields field s.items s.weights).length ≤ L := by simp [L,writeSource]; omega
  have carries := countBinary_work n
  have grid := identityGrid_work n
  have out := reduced_length_bound s
  have magnitude : n.bits.length ≤ n := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (@Nat.lt_two_pow_self _)
  have nsq := Nat.pow_le_pow_left nle 2
  have ncu := Nat.pow_le_pow_left nle 3
  change (countBinary n).2 + (copySigned true _).2 + (identityGrid n).2 +
    (emitSource s _).1.length + 4*n + (countBinary n).1.length + s.target.length + 8 ≤ 30*(L+1)^3
  rw [copySigned_work, emitSource_out, countBinary_bits]
  change (writeDense (reduceSource s)).length ≤ 12*(L+1)^2 at out
  nlinarith only [carries, grid, out, nle, targetLen, weightsLen, magnitude, nsq, ncu, Nat.zero_le L]

/-- Parse the source, rewind through its header, and stream the target. On a
malformed input only the parsing pass is charged. -/
def run (input : Bits) : Bits × ℕ :=
  let (r, scanned) := scanSource input
  match r.map Prod.fst with
  | none => ([], scanned)
  | some s =>
    let (h, headerSteps) := scanHeader input
    match h with
    | none => ([], scanned+headerSteps)
    | some (_, rawWeights) =>
      let (out, emitSteps) := emitSource s rawWeights
      (out, scanned+headerSteps+emitSteps)

/-- The metered bit-stream construction realizes the reduction on every
binary string and has a cubic operation bound in this stream model. -/
theorem run_correct_and_work (input : Bits) :
    (run input).1 = reduce input ∧ (run input).2 ≤ 32*(input.length+1)^3 := by
  cases h : readSource input with
  | none =>
    simp [run, scanSource_correct, reduce, h]
    have hs := scanSource_work input
    nlinarith only [hs, Nat.zero_le input.length, Nat.zero_le (input.length^2), Nat.zero_le (input.length^3)]
  | some s =>
    rw [← readSource_sound h]
    simp only [run, scanSource_correct, readSource_writeSource, header_at_weights, emitSource_out, reduce, true_and]
    have hs := scanSource_work (writeSource s)
    have hh := header_work (writeSource s)
    have he := emitSource_work s
    nlinarith only [hs, hh, he, Nat.zero_le (writeSource s).length, Nat.zero_le ((writeSource s).length^2),
      Nat.zero_le ((writeSource s).length^3)]

end HomotopicalEncryption.HCP.CoupledCVPSubsetEncoding
