module

public import HCP.CoupledCVPWordVerifier
public import Init.Data.BitVec.Bitblast

@[expose] public section

/-!
# Bit circuits for the parity-target distance computation

This accounts for two-input Boolean gates and NOT gates. Constants,
fan-out and shifts by a position fixed by the circuit are wires. The
bounds concern the distance computation after the input words are loaded.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPBitArithmetic

variable {w m n : ℕ}

structure Result (w : ℕ) where
  bits : BitVec w
  gates : ℕ

/-- One bit of a full adder takes three ANDs, two ORs and two XORs.
The second component of the carry state counts these gates as they are used. -/
def ripple (x y : BitVec w) (carry : Bool) : (Bool × ℕ) × BitVec w :=
  BitVec.iunfoldr (fun (i : Fin w) (s : Bool × ℕ) =>
    let bit := BitVec.adcb (x.getLsbD i) (y.getLsbD i) s.1
    ((bit.1, s.2 + 7), bit.2)) (carry, 0)

theorem ripple_spec (x y : BitVec w) (carry : Bool) :
    ripple x y carry = ((BitVec.carry w x y carry, 7*w),
      x + y + (BitVec.ofBool carry).setWidth w) := by
  apply BitVec.iunfoldr_replace (fun i => (BitVec.carry i x y carry, 7*i))
  · cases carry <;> simp [BitVec.carry, Nat.mod_one]
  · intro i
    simp [BitVec.adcb, BitVec.carry_succ, BitVec.getElem_add_add_bool, Nat.mul_succ]

/-- A fixed left shift is wiring; each output bit of a partial product gets
one AND with the selected multiplier bit. -/
def partialProduct (x y : BitVec w) (k : ℕ) : Result w :=
  let shift := x <<< k
  let (gates, bits) := BitVec.iunfoldr (fun (i : Fin w) (g : ℕ) =>
    (g+1, y.getLsbD k && shift.getLsbD i)) 0
  ⟨bits, gates⟩

theorem partialProduct_spec (x y : BitVec w) (k : ℕ) :
    partialProduct x y k = ⟨if y.getLsbD k then x <<< k else 0, w⟩ := by
  have done : BitVec.iunfoldr (fun (i : Fin w) (g : ℕ) =>
      (g+1, y.getLsbD k && (x <<< k).getLsbD i)) 0 =
      (w, if y.getLsbD k then x <<< k else 0) := by
    apply BitVec.iunfoldr_replace (fun i => i) _ 0 rfl
    intro i; cases y.getLsbD k <;> simp [BitVec.getLsbD_eq_getElem]
  simp only [partialProduct, done]

def multiplyRows (x y : BitVec w) : ℕ → Result w
  | 0 => ⟨0, 0⟩
  | k+1 =>
    let prev := multiplyRows x y k
    let row := partialProduct x y k
    let sum := ripple prev.bits row.bits false
    ⟨sum.2, prev.gates + row.gates + sum.1.2⟩

private theorem multiplyRows_succ (x y : BitVec w) (k : ℕ) :
    multiplyRows x y (k+1) = ⟨BitVec.mulRec x y k, (k+1)*(8*w)⟩ := by
  induction k with
  | zero => simp [multiplyRows, partialProduct_spec, ripple_spec, BitVec.mulRec]; omega
  | succ k ih =>
    rw [multiplyRows, ih, partialProduct_spec, ripple_spec, BitVec.mulRec_succ_eq]
    simp; ring

theorem multiplyRows_spec (x y : BitVec w) :
    multiplyRows x y w = ⟨x*y, 8*w^2⟩ := by
  cases w with
  | zero => simp [multiplyRows, Subsingleton.elim (x*y) 0]
  | succ k =>
    rw [multiplyRows_succ, BitVec.mulRec_eq_mul_signExtend_setWidth]
    simp
    ring

inductive Instruction | add | sub | mul

def Instruction.run : Instruction → BitVec w → BitVec w → Result w
  | .add, x, y =>
    let sum := ripple x y false
    ⟨sum.2, sum.1.2⟩
  | .sub, x, y =>
    let sum := ripple x (~~~y) true
    ⟨sum.2, w + sum.1.2⟩
  | .mul, x, y => multiplyRows x y w

def Instruction.value : Instruction → BitVec w → BitVec w → BitVec w
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y

/-- Every arithmetic instruction used by the distance evaluator has a correct
bit circuit with at most `8*(w+1)^2` gates at word width `w`. -/
theorem instruction_correct (op : Instruction) (x y : BitVec w) :
    (op.run x y).bits = op.value x y ∧ (op.run x y).gates ≤ 8*(w+1)^2 := by
  cases op <;> constructor
  · simp [Instruction.run, Instruction.value, ripple_spec]
  · simp [Instruction.run, ripple_spec]; nlinarith
  · simp [Instruction.run, Instruction.value, ripple_spec, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1)]
  · simp [Instruction.run, ripple_spec]; nlinarith
  · simp [Instruction.run, Instruction.value, multiplyRows_spec]
  · simp only [Instruction.run, multiplyRows_spec]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ w) 2)

/-- Negating the second operand's bits costs one NOT per bit. Reading the
signs for signed comparison adds an XNOR (two gates), an XOR and a NOT. -/
def signedCompare (x y : BitVec w) : Bool × ℕ :=
  let final := ripple y (~~~x) true
  (!((x.msb == y.msb).xor final.1.1), w + final.1.2 + 4)

theorem signedCompare_spec (x y : BitVec w) :
    signedCompare x y = (x.sle y, 8*w + 4) := by
  simp [signedCompare, ripple_spec, BitVec.sle_eq_carry]; omega

private theorem compare_ofInt_spec (x : BitVec w) (v : ℤ)
    (fits : (BitVec.ofInt w v).toInt = v) :
    (signedCompare x (BitVec.ofInt w v)).1 = true ↔ x.toInt ≤ v := by
  rw [signedCompare_spec]
  exact BitVec.sle_iff_toInt_le.trans (by rw [fits])

/-- The last signed comparison, including the threshold word, agrees with
the binary-witness specification for every supplied bit string. -/
theorem verify_iff_gate_compare (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ)
    (S : ℕ) (bits : List Bool) :
    let L := CoupledCVPSize.denseSize B y S
    let W := 10*(L+1)+2
    let z := CoupledCVPCertificate.coefficients (CoupledCVPCertificate.wordWidth S) n bits
    CoupledCVPCertificate.verify B y S bits = true ↔
      bits.length = n * CoupledCVPCertificate.wordWidth S ∧
        (signedCompare (CoupledCVPWordVerifier.evaluate W B y z).value (BitVec.ofInt W S)).1 = true := by
  let L := CoupledCVPSize.denseSize B y S
  let W := 10*(L+1)+2
  have hS : S.size ≤ L := by unfold L CoupledCVPSize.denseSize; omega
  have hn : S < (2 : ℕ)^(W-1) :=
    (Nat.lt_size_self S).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega))
  have castS : (BitVec.ofInt W (S : ℤ)).toInt = S :=
    BitVec.toInt_ofInt_eq_self (by dsimp [W]; omega)
      ((neg_nonpos.mpr (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _)).trans (Nat.cast_nonneg _))
      (by exact_mod_cast hn)
  let x := (CoupledCVPWordVerifier.evaluate W B y
    (CoupledCVPCertificate.coefficients (CoupledCVPCertificate.wordWidth S) n bits)).value
  change _ ↔ _ ∧ (signedCompare x (BitVec.ofInt W (S : ℤ))).1 = true
  rw [compare_ofInt_spec x _ castS]
  exact CoupledCVPWordVerifier.verify_iff_word B y S bits

def constant (z : ℤ) : Result w := ⟨BitVec.ofInt w z, 0⟩

def binary (op : Instruction) (a b : Result w) : Result w :=
  let out := op.run a.bits b.bits
  ⟨out.bits, a.gates + b.gates + out.gates⟩

def square (a : Result w) : Result w :=
  let out := Instruction.mul.run a.bits a.bits
  ⟨out.bits, a.gates + out.gates⟩

def sumBits (xs : List (Result w)) : Result w := xs.foldr (binary .add) (constant 0)

/-- The schoolbook implementation of the entire distance circuit. Squaring a
computed value feeds the same wires to both inputs of one multiplication. -/
def distance (w : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (z : Fin n → ℤ) : Result w :=
  let dot i := sumBits (List.ofFn (fun j => binary .mul (constant (B i j)) (constant (z j))))
  binary .add (sumBits (List.ofFn (fun i => square (binary .sub (constant (y i)) (dot i)))))
    (sumBits (List.ofFn (fun j => square (constant (z j)))))

private def Refines (a : Result w) (x : CoupledCVPWordVerifier.Run w) : Prop :=
  a.bits = x.value ∧ a.gates ≤ x.instructions * (8*(w+1)^2)

private theorem literal_refines (z : ℤ) : Refines (w := w) (constant z) (CoupledCVPWordVerifier.literal z) :=
  ⟨rfl, by simp [constant, CoupledCVPWordVerifier.literal]⟩

private def wordOp : Instruction → CoupledCVPWordVerifier.Run w → CoupledCVPWordVerifier.Run w →
    CoupledCVPWordVerifier.Run w
  | .add => CoupledCVPWordVerifier.add
  | .sub => CoupledCVPWordVerifier.sub
  | .mul => CoupledCVPWordVerifier.mul

private theorem binary_refines (op : Instruction) {a b : Result w} {x y : CoupledCVPWordVerifier.Run w}
    (hx : Refines a x) (hy : Refines b y) : Refines (binary op a b) (wordOp op x y) := by
  obtain ⟨ha, hx⟩ := hx
  obtain ⟨hb, hy⟩ := hy
  obtain ⟨eqv, size⟩ := instruction_correct op a.bits b.bits
  constructor
  · change (op.run a.bits b.bits).bits = _
    rw [eqv, ha, hb]; cases op <;> rfl
  · change a.gates + b.gates + (op.run a.bits b.bits).gates ≤ _
    have bound := add_le_add (add_le_add hx hy) size
    have steps : (wordOp op x y).instructions = x.instructions + y.instructions + 1 := by
      cases op <;> rfl
    rw [steps, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact bound

private theorem square_refines {a : Result w} {x : CoupledCVPWordVerifier.Run w}
    (h : Refines a x) : Refines (square a) (CoupledCVPWordVerifier.square x) := by
  obtain ⟨eqv, size⟩ := instruction_correct .mul a.bits a.bits
  constructor
  · change (Instruction.mul.run a.bits a.bits).bits = x.value*x.value
    rw [eqv, h.1]; rfl
  · change a.gates + (Instruction.mul.run a.bits a.bits).gates ≤ (x.instructions+1)*_
    simpa only [Nat.add_mul, Nat.one_mul] using add_le_add h.2 size

private theorem sum_refines {k : ℕ} (f : Fin k → Result w) (g : Fin k → CoupledCVPWordVerifier.Run w)
    (h : ∀ j, Refines (f j) (g j)) :
    Refines (sumBits (List.ofFn f)) (CoupledCVPWordVerifier.sumWords (List.ofFn g)) := by
  induction k with
  | zero => exact literal_refines 0
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact binary_refines .add (h 0) (ih _ _ (fun j => h j.succ))

/-- Each computed bit agrees with the word evaluator and the measured gate
count is polynomial in the input length. Constants and loaded inputs are wires. -/
theorem distance_correct_and_gates (w : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ)
    (z : Fin n → ℤ) :
    (distance w B y z).bits = (CoupledCVPWordVerifier.evaluate w B y z).value ∧
      (distance w B y z).gates ≤ (m*(2*n+3)+2*n+1) * (8*(w+1)^2) := by
  have h : Refines (distance w B y z) (CoupledCVPWordVerifier.evaluate w B y z) := by
    apply binary_refines .add
    · apply sum_refines; intro i
      apply square_refines
      apply binary_refines .sub (literal_refines _)
      apply sum_refines; intro j
      exact binary_refines .mul (literal_refines _) (literal_refines _)
    · apply sum_refines; intro j; exact square_refines (literal_refines _)
  exact ⟨h.1, by simpa only [CoupledCVPWordVerifier.evaluate_instructions] using h.2⟩

/-- Equality with the certificate verifier and a polynomial bound on all gates
for squared distance and the threshold comparison, for the input-derived width. -/
theorem certificate_gate_bound (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S : ℕ)
    (bits : List Bool) :
    let L := CoupledCVPSize.denseSize B y S
    let W := 10*(L+1)+2
    let z := CoupledCVPCertificate.coefficients (CoupledCVPCertificate.wordWidth S) n bits
    let out := distance W B y z
    let compared := signedCompare out.bits (BitVec.ofInt W S)
    (CoupledCVPCertificate.verify B y S bits = true ↔
      bits.length = n * CoupledCVPCertificate.wordWidth S ∧ compared.1 = true) ∧
      out.gates + compared.2 ≤ (L*(2*L+3)+2*L+1)*(8*(W+1)^2) + (8*W+4) := by
  let L := CoupledCVPSize.denseSize B y S
  let W := 10*(L+1)+2
  let z := CoupledCVPCertificate.coefficients (CoupledCVPCertificate.wordWidth S) n bits
  obtain ⟨result, gates⟩ := distance_correct_and_gates W B y z
  obtain ⟨hm, hn, _, _⟩ := CoupledCVPSize.dense_input_bounds B y S L (le_refl _)
  constructor
  · change _ ↔ _ ∧ (signedCompare (distance W B y z).bits (BitVec.ofInt W S)).1 = true
    rw [result]
    exact verify_iff_gate_compare B y S bits
  · change (distance W B y z).gates + (signedCompare _ _).2 ≤ _
    rw [signedCompare_spec]
    change (distance W B y z).gates + (8*W+4) ≤
      (L*(2*L+3)+2*L+1)*(8*(W+1)^2) + (8*W+4)
    exact Nat.add_le_add_right (gates.trans (by gcongr)) _

end HomotopicalEncryption.HCP.CoupledCVPBitArithmetic
