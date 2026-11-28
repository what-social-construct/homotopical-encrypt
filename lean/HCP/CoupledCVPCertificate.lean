module

public import HCP.CoupledCVPDecision
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Binary certificates for integer parity-target decision

A certificate concatenates fixed-width two's-complement coefficients, least
significant bit first within each word, in column order. Verification uses
integer arithmetic on the supplied dense matrix and parity target.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPCertificate

open CoupledCVPDecision

variable {m n : ℕ}

def wordBits {w : ℕ} (word : BitVec w) : List Bool :=
  List.ofFn (fun i : Fin w => word.getLsbD i)

private theorem readWord_wordBits {w : ℕ} (word : BitVec w) :
    (BitVec.ofBoolListLE (wordBits word)).toInt = word.toInt := by
  have len : (wordBits word).length = w := List.length_ofFn
  have eqv : (BitVec.ofBoolListLE (wordBits word)).cast len = word := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
    simp only [wordBits, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
  have cast_toInt {a b : ℕ} (h : a = b) (x : BitVec a) : (x.cast h).toInt = x.toInt := by
    subst b
    rfl
  exact (cast_toInt len _).symm.trans (congrArg BitVec.toInt eqv)

/-- The width includes a sign bit, even at zero threshold. -/
def wordWidth (S : ℕ) : ℕ := S.size + 1

def encode (S : ℕ) : {n : ℕ} → (Fin n → ℤ) → List Bool
  | 0, _ => []
  | n + 1, z => wordBits (BitVec.ofInt (wordWidth S) (z 0)) ++ encode S (n := n) (z ∘ Fin.succ)

def coefficients (w : ℕ) : (n : ℕ) → List Bool → Fin n → ℤ
  | 0, _ => Fin.elim0
  | n + 1, bits => Fin.cases (BitVec.ofBoolListLE (bits.take w)).toInt
      (coefficients w n (bits.drop w))

@[simp] theorem encode_length (S : ℕ) (z : Fin n → ℤ) :
    (encode S z).length = n * wordWidth S := by
  induction n with
  | zero => simp [encode]
  | succ n ih => simp [encode, wordBits, ih, Nat.succ_mul, Nat.add_comm]

private theorem signed_roundtrip (S : ℕ) (v : ℤ) (h : v.natAbs ≤ S) :
    (BitVec.ofInt (wordWidth S) v).toInt = v := by
  have bound : (v.natAbs : ℤ) < (2 : ℤ) ^ S.size := by
    exact_mod_cast h.trans_lt (Nat.lt_size_self S)
  rw [← Int.abs_eq_natAbs] at bound
  obtain ⟨lo, hi⟩ := abs_lt.mp bound
  exact BitVec.toInt_ofInt_eq_self (Nat.succ_pos _) lo.le hi

private theorem coefficients_encode (S : ℕ) (z : Fin n → ℤ) (hz : ∀ j, (z j).natAbs ≤ S) :
    coefficients (wordWidth S) n (encode S z) = z := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext j
    let head := wordBits (BitVec.ofInt (wordWidth S) (z 0))
    have len : head.length = wordWidth S := List.length_ofFn
    change Fin.cases _ _ j = z j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (BitVec.ofBoolListLE ((head ++ _).take (wordWidth S))).toInt = z 0
      rw [← len, List.take_left, readWord_wordBits, signed_roundtrip S _ (hz 0)]
    · change coefficients _ n ((head ++ _).drop (wordWidth S)) k = z k.succ
      rw [← len, List.drop_left, len, ih (z ∘ Fin.succ) (fun i => hz i.succ)]
      rfl

/-- A Boolean verifier for arbitrary witness strings. It checks the exact
length and compares the squared distance using unbounded signed arithmetic. -/
def verify (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S : ℕ) (bits : List Bool) : Bool :=
  bits.length == n * wordWidth S &&
    let z := coefficients (wordWidth S) n bits
    let residual := fun i => y i - (List.ofFn (fun j => B i j * z j)).sum
    decide ((List.ofFn (fun i => (residual i)^2)).sum + (List.ofFn (fun j => (z j)^2)).sum ≤ (S : ℤ))

theorem verify_iff (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S : ℕ) (bits : List Bool) :
    verify B y S bits = true ↔ bits.length = n * wordWidth S ∧
      cost B y (coefficients (wordWidth S) n bits) ≤ (S : ℤ) := by
  simp [verify, cost, CoupledCVPLift.sourceCost, CoupledCVPLift.coefficientCost, List.sum_ofFn]

/-- The checked verifier accepts some finite bit string exactly on yes instances. -/
theorem parityDecision_iff_certificate (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S : ℕ) :
    ParityDecision B y S ↔ ∃ bits, verify B y S bits = true := by
  constructor
  · intro yes
    obtain ⟨z, bounded, within⟩ := (parityDecision_iff_bounded B y S).mp yes
    refine ⟨encode S z, (verify_iff ..).mpr ⟨encode_length .., ?_⟩⟩
    rwa [coefficients_encode S z bounded]
  · rintro ⟨bits, accepted⟩
    exact ⟨_, ((verify_iff ..).mp accepted).2⟩

/-- In a dense input that records the column count and the binary threshold,
every accepted witness occupies at most a quadratic number of bits. -/
theorem accepted_length_le (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S L : ℕ)
    (columns : n ≤ L) (threshold : S.size ≤ L) {bits : List Bool} (accepted : verify B y S bits = true) :
    bits.length ≤ L * (L + 1) := by
  rw [((verify_iff ..).mp accepted).1]
  exact Nat.mul_le_mul columns (Nat.succ_le_succ threshold)

end HomotopicalEncryption.HCP.CoupledCVPCertificate
