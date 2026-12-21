module

public import Axioms.Heyting

@[expose] public section

/-!
# Vertra spectral calibration, version 1

The input is a nonnegative integer number of ticks, each worth √2 / 200.
The closed window [100,400] therefore has the exact PoV endpoints. One
tick immediately outside either endpoint is held. No rounding is defined
for an off-grid value. The evidence source must establish the input.

`Axioms.OracleModality` proves agreement with the real-valued oracle rule.
-/

namespace HomotopicalEncryption.Axioms.SpectralV1

def profile : String := "vertra/spectral/v1"

/-- Recompute the public verdict from a tick count. -/
def judgment (ticks : Nat) : Heyting3 :=
  if 100 ≤ ticks ∧ ticks ≤ 400 then .Valid
  else if ticks = 99 ∨ ticks = 401 then .Undetermined
  else .Invalid

/-- A correct report of an invalid observation verifies. Only Valid can settle. -/
def verify (ticks : Nat) (claimed : Heyting3) : Bool :=
  decide (claimed = judgment ticks)

theorem verify_iff (ticks : Nat) (claimed : Heyting3) :
    verify ticks claimed = true ↔ claimed = judgment ticks := by
  simp [verify]

theorem verifies_unique (ticks : Nat) {a b : Heyting3}
    (ha : verify ticks a = true) (hb : verify ticks b = true) : a = b :=
  ((verify_iff ticks a).mp ha).trans ((verify_iff ticks b).mp hb).symm

theorem valid_iff (ticks : Nat) :
    judgment ticks = .Valid ↔ 100 ≤ ticks ∧ ticks ≤ 400 := by
  unfold judgment
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by split <;> decide) ‹_›

example : verify 98 .Invalid ∧ verify 99 .Undetermined ∧ verify 100 .Valid ∧
    verify 200 .Valid ∧ verify 400 .Valid ∧ verify 401 .Undetermined ∧
    verify 402 .Invalid := by decide

example : verify 99 .Valid = false ∧ verify 100 .Undetermined = false ∧
    verify 401 .Invalid = false ∧ verify 402 .Valid = false := by decide

end HomotopicalEncryption.Axioms.SpectralV1
