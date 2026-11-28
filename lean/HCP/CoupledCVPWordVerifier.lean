module

public import HCP.CoupledCVPCertificate
public import HCP.CoupledCVPSize

@[expose] public section

/-!
# Fixed-width arithmetic for the parity-target verifier

The evaluation below records one instruction per word addition, subtraction
or multiplication. The word width grows linearly with the dense input length.
The final comparison agrees with the unbounded integer verifier. The count
concerns the arithmetic after reading the input and certificate.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.HCP.CoupledCVPWordVerifier

open CoupledCVPDecision CoupledCVPCertificate
open scoped BigOperators

structure Run (w : ℕ) where
  value : BitVec w
  instructions : ℕ

variable {w m n : ℕ}

def literal (a : ℤ) : Run w := ⟨BitVec.ofInt w a, 0⟩
def add (a b : Run w) : Run w := ⟨a.value + b.value, a.instructions + b.instructions + 1⟩
def sub (a b : Run w) : Run w := ⟨a.value - b.value, a.instructions + b.instructions + 1⟩
def mul (a b : Run w) : Run w := ⟨a.value * b.value, a.instructions + b.instructions + 1⟩
def square (a : Run w) : Run w := ⟨a.value * a.value, a.instructions + 1⟩

def sumWords (xs : List (Run w)) : Run w := xs.foldr add (literal 0)

private theorem sum_value {k : ℕ} (f : Fin k → Run w) (g : Fin k → ℤ)
    (h : ∀ i, (f i).value = BitVec.ofInt w (g i)) :
    (sumWords (List.ofFn f)).value = BitVec.ofInt w (∑ i, g i) := by
  induction k with
  | zero => simp [sumWords, literal]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (f 0).value + (sumWords _).value = _
    rw [h, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ), BitVec.ofInt_add]

private theorem sum_instructions {k : ℕ} (f : Fin k → Run w) (c : ℕ)
    (h : ∀ i, (f i).instructions = c) :
    (sumWords (List.ofFn f)).instructions = k * (c + 1) := by
  induction k with
  | zero => simp [sumWords, literal]
  | succ k ih =>
    rw [List.ofFn_succ]
    change (f 0).instructions + (sumWords _).instructions + 1 = _
    rw [h, ih (fun i => f i.succ) (fun i => h i.succ), Nat.succ_mul]
    omega

def evaluate (w : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (z : Fin n → ℤ) : Run w :=
  let dot i := sumWords (List.ofFn (fun j => mul (literal (B i j)) (literal (z j))))
  add (sumWords (List.ofFn (fun i => square (sub (literal (y i)) (dot i)))))
    (sumWords (List.ofFn (fun j => square (literal (z j)))))

theorem evaluate_instructions (w : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ)
    (z : Fin n → ℤ) : (evaluate w B y z).instructions = m * (2*n+3) + 2*n + 1 := by
  simp only [evaluate, add]
  rw [sum_instructions _ (2*n+2), sum_instructions _ 1]
  · ring
  · intro j; rfl
  · intro i
    simp only [square, sub, literal, Nat.zero_add]
    rw [sum_instructions _ 1 (fun _ => rfl)]
    ring

theorem evaluate_value (w : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ)
    (z : Fin n → ℤ) : (evaluate w B y z).value = BitVec.ofInt w (cost B y z) := by
  have dot i : (sumWords (List.ofFn fun j => mul (literal (B i j)) (literal (z j))) : Run w).value =
      BitVec.ofInt w (∑ j, B i j * z j) :=
    sum_value _ _ (fun _ => (BitVec.ofInt_mul ..).symm)
  have rows i : (square (sub (literal (y i)) (sumWords (List.ofFn fun j =>
      mul (literal (B i j)) (literal (z j))))) : Run w).value =
      BitVec.ofInt w ((y i - ∑ j, B i j * z j)^2) := by
    simp only [square, sub]
    rw [dot i]
    simp only [literal, pow_two, BitVec.ofInt_mul, Int.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  have cols j : (square (literal (z j)) : Run w).value = BitVec.ofInt w ((z j)^2) := by
    simp only [square, literal, pow_two, BitVec.ofInt_mul]
  exact ((congrArg₂ (· + ·) (sum_value _ _ rows) (sum_value _ _ cols)).trans
    (BitVec.ofInt_add ..).symm)

private theorem abs_sum_bound {k : ℕ} (f : Fin k → ℤ) (A : ℤ) (h : ∀ j, |f j| ≤ A) :
    |∑ j, f j| ≤ (k : ℤ) * A :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))

private theorem cost_bound (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (z : Fin n → ℤ)
    (U : ℤ) (hu : 2 ≤ U) (hm : (m : ℤ) ≤ U) (hn : (n : ℤ) ≤ U)
    (hB : ∀ i j, |B i j| ≤ U) (hy : ∀ i, |y i| ≤ U) (hz : ∀ j, |z j| ≤ U) :
    0 ≤ cost B y z ∧ cost B y z ≤ U^10 := by
  have hpow (a b : ℕ) (h : a ≤ b) : U^a ≤ U^b := pow_le_pow_right₀ (by omega) h
  have dots i : |∑ j, B i j * z j| ≤ U^3 := by
    refine (abs_sum_bound _ (U^2) (fun j => ?_)).trans ?_
    · rw [abs_mul, pow_two]; gcongr <;> first | exact hB i j | exact hz j
    · calc
        _ ≤ U * U^2 := by gcongr
        _ = _ := by ring
  have row i : (y i - ∑ j, B i j * z j)^2 ≤ U^8 := by
    have h : |y i - ∑ j, B i j * z j| ≤ U^4 := calc
      _ ≤ |y i| + |∑ j, B i j * z j| := abs_sub _ _
      _ ≤ U + U^3 := add_le_add (hy i) (dots i)
      _ ≤ U^3 + U^3 := by gcongr; simpa using hpow 1 3 (by decide)
      _ ≤ U^4 := by nlinarith only [mul_nonneg (by omega : 0 ≤ U-2) (by positivity : 0 ≤ U^3)]
    calc
      _ = |y i - ∑ j, B i j * z j|^2 := (sq_abs _).symm
      _ ≤ (U^4)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  have col j : (z j)^2 ≤ U^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hz j) 2
  unfold cost CoupledCVPLift.sourceCost CoupledCVPLift.coefficientCost
  constructor
  · positivity
  · calc
      _ ≤ (m : ℤ)*U^8 + (n : ℤ)*U^2 := by
        simpa using add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
          (Finset.sum_le_sum (s := Finset.univ) (fun j _ => col j))
      _ ≤ U*U^8 + U*U^8 := add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul hn (hpow 2 8 (by decide)) (by positivity) (by omega))
      _ ≤ U^10 := by nlinarith only [mul_nonneg (by omega : 0 ≤ U-2) (by positivity : 0 ≤ U^9)]

/-- Reading the computed word as a signed integer yields the exact squared
distance whenever the dimensions fit in L and the operands have magnitude at
most 2^(L+1). This width includes the sign of the nonnegative output. -/
theorem evaluate_exact (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (z : Fin n → ℤ)
    (L : ℕ) (hm : m ≤ L) (hn : n ≤ L) (hB : ∀ i j, |B i j| ≤ (2 : ℤ)^(L+1))
    (hy : ∀ i, |y i| ≤ (2 : ℤ)^(L+1)) (hz : ∀ j, |z j| ≤ (2 : ℤ)^(L+1)) :
    (evaluate (10*(L+1)+2) B y z).value.toInt = cost B y z := by
  let U : ℤ := 2^(L+1)
  have hu : 2 ≤ U := by dsimp [U]; rw [pow_succ]; have := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := L); omega
  have hnU : L ≤ (2 : ℕ)^(L+1) :=
    (@Nat.lt_two_pow_self L).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hLU : (L : ℤ) ≤ U := by dsimp [U]; exact_mod_cast hnU
  obtain ⟨lo, hi⟩ := cost_bound B y z U hu ((by exact_mod_cast hm : (m : ℤ) ≤ L).trans hLU)
    ((by exact_mod_cast hn : (n : ℤ) ≤ L).trans hLU) hB hy hz
  rw [evaluate_value]
  apply BitVec.toInt_ofInt_eq_self (by omega)
  · exact (neg_nonpos.mpr (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _)).trans lo
  · change cost B y z < (2 : ℤ)^(10*(L+1)+1)
    have expand : U^10 = (2 : ℤ)^(10*(L+1)) := by dsimp [U]; rw [← pow_mul, Nat.mul_comm]
    rw [pow_succ]
    have pos : 0 < U^10 := pow_pos (by omega) _
    omega

private theorem decoded_le (w n : ℕ) (bits : List Bool) (j : Fin n) :
    |coefficients w n bits j| ≤ (2 : ℤ)^w := by
  induction n generalizing bits with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ih _ k) j
    let a := BitVec.ofBoolListLE (bits.take w)
    change |a.toInt| ≤ _
    have hlen : (bits.take w).length ≤ w := by simp
    have hp : (2 : ℤ)^((bits.take w).length-1) ≤ 2^w :=
      pow_le_pow_right₀ (by decide) (by omega)
    have lo := BitVec.le_toInt a
    have hi := BitVec.toInt_le (x := a)
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- The fixed-width program and the signed certificate verifier agree on every
certificate string, with the word width determined by the instance alone. -/
theorem verify_iff_word (B : Matrix (Fin m) (Fin n) ℤ) (y : Fin m → ℤ) (S : ℕ)
    (bits : List Bool) :
    let L := CoupledCVPSize.denseSize B y S
    verify B y S bits = true ↔ bits.length = n * wordWidth S ∧
      (evaluate (10*(L+1)+2) B y (coefficients (wordWidth S) n bits)).value.toInt ≤ (S : ℤ) := by
  let L := CoupledCVPSize.denseSize B y S
  have hS : S.size ≤ L := by unfold L CoupledCVPSize.denseSize; omega
  obtain ⟨hm, hn, hB, hy⟩ := CoupledCVPSize.dense_input_bounds B y S L (le_refl _)
  have magnitude (a : ℤ) (h : a.natAbs.size ≤ L) : |a| ≤ (2 : ℤ)^(L+1) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Nat.size_le.mp h).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ L))
  have hz j := (decoded_le (wordWidth S) n bits j).trans
    (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.succ_le_succ hS))
  change verify B y S bits = true ↔ bits.length = n * wordWidth S ∧
    (evaluate (10*(L+1)+2) B y (coefficients (wordWidth S) n bits)).value.toInt ≤ (S : ℤ)
  rw [evaluate_exact B y _ L hm hn (fun i j => magnitude _ (hB i j)) (fun i => magnitude _ (hy i)) hz]
  exact verify_iff B y S bits

end HomotopicalEncryption.HCP.CoupledCVPWordVerifier
