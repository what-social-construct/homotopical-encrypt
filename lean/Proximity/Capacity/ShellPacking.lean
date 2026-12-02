module

public import Proximity.Capacity.ErrorSupportPacking

@[expose] public section

/-!
# Packing at prescribed agreement sizes

At `k+s` agreements, counting interpolation sets and counting padded
error sets give two bounds with the same binomial numerator.
-/

set_option autoImplicit false

namespace ProximityCoding.CapacityList

open BlockCode

private theorem extendPacking {n a t size : ℕ} (hta : t ≤ a)
    (packed : size * a.choose t ≤ n.choose t) :
    size * (n-t).choose (a-t) ≤ n.choose a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hta)
  calc
    size * (n-t).choose (a-t) * a.choose t =
        size * a.choose t * (n-t).choose (a-t) := by ac_rfl
    _ ≤ n.choose t * (n-t).choose (a-t) := Nat.mul_le_mul_right _ packed
    _ = n.choose a * a.choose t := (Nat.choose_mul hta).symm

/-- For `k+2s ≤ n`, pack either `k` agreement sites or `n-k-2s` padded
error sites. Both bounds count subsets of `k+s` coordinates after taking
complements on the error side. The result applies to any code determined
by `k` sites, over any finite alphabet. -/
theorem ballCard_mul_choose_shell_le
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : BlockCode ι α) {k s : ℕ} (det : DeterminedBy C k)
    (room : k + 2*s ≤ Fintype.card ι) (w : Word ι α) :
    let n := Fintype.card ι
    C.ballCard (n-(k+s)) w * (max (n-k) (k+2*s)).choose s ≤ n.choose (k+s) := by
  let n := Fintype.card ι
  let r := n-(k+s)
  let t := n-(k+2*s)
  let size := C.ballCard r w
  change k + 2*s ≤ n at room
  change size * (max (n-k) (k+2*s)).choose s ≤ n.choose (k+s)
  have agree := ballCard_mul_choose_agreement_le C det r w
  change size * (n-r).choose k ≤ n.choose k at agree
  rw [show n-r = k+s by dsimp [r]; omega] at agree
  have agr := extendPacking (by omega : k ≤ k+s) agree
  rw [show k+s-k = s by omega] at agr
  have error := ballCard_mul_choose_errorSupport_le C (r := r) (t := t) det
    (by change r ≤ n; exact Nat.sub_le _ _) (by change k+2*r ≤ n+t; dsimp [r,t]; omega) w
  change size * r.choose t ≤ n.choose t at error
  have err := extendPacking (by dsimp [t,r]; omega : t ≤ r) error
  rw [show n-t = k+2*s by dsimp [t]; omega, show r-t = s by dsimp [r,t]; omega,
    Nat.choose_symm_of_eq_add (n := n) (a := r) (b := k+s) (by dsimp [r]; omega)] at err
  rcases le_total (n-k) (k+2*s) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- For a coset of index `h` in the multiplicative group of the field of
size `b = h*n+1`, compare the number `n*b^(s-1)` of possible locator
labels with the shell packing denominator. -/
theorem shellLabelCount_lt_packingFactor {n k s h : ℕ}
    (room : k + 2*s ≤ n) (hs : 0 < s) (hh : 0 < h) :
    n * (h*n+1)^(s-1) <
      2^s * s.factorial * h^(s-1) * (max (n-k) (k+2*s)).choose s := by
  let M := max (n-k) (k+2*s)
  have left : n-k ≤ M := le_max_left _ _
  have right : k+2*s ≤ M := le_max_right _ _
  have half : n+1 ≤ 2*(M+1-s) := by omega
  have scale : h*n+1 ≤ h*(n+1) := by rw [Nat.mul_add_one]; omega
  have falling := M.pow_sub_le_descFactorial s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at falling
  calc
    n * (h*n+1)^(s-1) ≤ n * (h*(n+1))^(s-1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
    _ = h^(s-1) * (n*(n+1)^(s-1)) := by rw [mul_pow]; ac_rfl
    _ < h^(s-1) * ((n+1)*(n+1)^(s-1)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n)
        (pow_pos (by omega) _)) (pow_pos hh _)
    _ = h^(s-1) * (n+1)^s := by
      rw [← pow_succ', show s-1+1 = s by omega]
    _ ≤ h^(s-1) * (2*(M+1-s))^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left half _)
    _ ≤ h^(s-1) * (2^s * (s.factorial * M.choose s)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ falling)
    _ = 2^s * s.factorial * h^(s-1) * M.choose s := by ac_rfl

end ProximityCoding.CapacityList
