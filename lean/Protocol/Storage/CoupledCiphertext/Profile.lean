module

public import Protocol.Transfer.PathSignature.NativeSignSampler

@[expose] public section

/-! Public admission of a dimensioned ciphertext, with a separate wallet profile
for the direct fresh-sign sampler at positive width, A = I, d = 1 and a = 0. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.CoupledCiphertext.Profile

open CoupledCodec (Bytes encodeNat encodeEntries parseNat parseEntries)

/-- Keep decoded coordinates in wire order for linear scans over the public blocks. -/
structure Coordinates where
  rows : ℕ
  cols : ℕ
  values : List ℤ
  shape : values.length = 1 + cols + rows

def Coordinates.bytes (c : Coordinates) : Bytes :=
  domain ++ encodeNat c.rows (encodeNat c.cols
    (encodeNat c.values.length (encodeNat 1 (encodeEntries c.values []))))

/-- Check dimensions before reading the coordinate vector. The public dimensions
and packet shape come from untrusted bytes. Each integer needs at least two bytes. -/
def parseCoordinates (bytes : Bytes) : Option Coordinates := do
  guard (domain.isPrefixOf bytes)
  let (rows, rest) ← parseNat (bytes.drop domain.length)
  let (cols, rest) ← parseNat rest
  let (count, rest) ← parseNat rest
  let (columns, payload) ← parseNat rest
  guard (count = 1 + cols + rows ∧ columns = 1 ∧ 2 * count ≤ payload.length)
  let (values, tail) ← parseEntries count payload
  guard tail.isEmpty
  if shape : values.length = 1 + cols + rows then some ⟨rows, cols, values, shape⟩ else none

/-- Canonical round-trip validation checks the domain and every integer frame. -/
def decode? (bytes : Bytes) : Option Coordinates := do
  let c ← parseCoordinates bytes
  if bytes = c.bytes then some c else none

/-- The full canonical V1 cochain language, including previously stored records. -/
def canonical (bytes : Bytes) : Bool := (decode? bytes).isSome

/-- Return the encoded wallet width only for the exact direct-unit profile. -/
def unitSignWidth? (bytes : Bytes) : Option ℕ := do
  let c ← decode? bytes
  if 0 < c.cols ∧ c.rows = c.cols ∧
      (c.values.take (1 + c.cols)).all (· == 0) ∧
      (c.values.drop (1 + c.cols)).all (fun z => z == 2 || z == -2) then
    some c.cols
  else none

private theorem encoded_lower_bound (zs : List ℤ) :
    2 * zs.length ≤ (encodeEntries zs []).length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.length_cons, CoupledCodec.encodeEntries, CoupledCodec.encodeInt_length]
    omega

@[simp] theorem Coordinates.decode_bytes (c : Coordinates) : decode? c.bytes = some c := by
  rcases c with ⟨rows, cols, zs, shape⟩
  simp [decode?, parseCoordinates, Coordinates.bytes, shape.symm, encoded_lower_bound]

theorem decode?_eq_some_iff (bytes : Bytes) (c : Coordinates) :
    decode? bytes = some c ↔ bytes = c.bytes := by
  constructor
  · intro decoded
    cases parsed : parseCoordinates bytes with
    | none => simp [decode?, parsed] at decoded
    | some other =>
      rw [decode?, parsed] at decoded
      change (if bytes = other.bytes then some other else none) = some c at decoded
      split at decoded
      next same => exact (Option.some.inj decoded) ▸ same
      next => contradiction
  · rintro rfl
    exact c.decode_bytes

def Coordinates.ofCochain {rows cols : ℕ} (v : IntegerCochain rows cols) : Coordinates :=
  ⟨rows, cols, entries v, by simp [entries]; omega⟩

@[simp] theorem Coordinates.bytes_ofCochain {rows cols : ℕ} (v : IntegerCochain rows cols) :
    (Coordinates.ofCochain v).bytes = encode v := by
  simp [Coordinates.ofCochain, Coordinates.bytes, encode, encodeBody, CoupledCodec.encodeBody,
    packet, entries, Nat.add_assoc, Nat.add_comm]

@[simp] theorem decode?_encode {rows cols : ℕ} (v : IntegerCochain rows cols) :
    decode? (encode v) = some (Coordinates.ofCochain v) :=
  (decode?_eq_some_iff _ _).mpr (Coordinates.bytes_ofCochain v).symm

/-- Exact coordinate characterization of the shared public gate, on any
canonical ciphertext, including rectangular cochains and the empty wallet. -/
theorem unitSignWidth?_encode_iff {rows cols : ℕ} (v : IntegerCochain rows cols) (w : ℕ) :
    unitSignWidth? (encode v) = some w ↔
      0 < cols ∧ rows = cols ∧ cols = w ∧ v ⟨none, 0⟩ = 0 ∧
      (∀ i, v ⟨some (.inl i), 0⟩ = 0) ∧
      ∀ j, v ⟨some (.inr j), 0⟩ = 2 ∨ v ⟨some (.inr j), 0⟩ = -2 := by
  let info := List.ofFn fun i : Fin cols => v ⟨some (.inl i), 0⟩
  let parity := List.ofFn fun j : Fin rows => v ⟨some (.inr j), 0⟩
  have len : info.length = cols := List.length_ofFn
  have front : (entries v).take (1 + cols) = v ⟨none, 0⟩ :: info := by
    change (v ⟨none, 0⟩ :: (info ++ parity)).take (1 + cols) = _
    rw [Nat.one_add, List.take_succ_cons, List.take_left' len]
  have back : (entries v).drop (1 + cols) = parity := by
    change (v ⟨none, 0⟩ :: (info ++ parity)).drop (1 + cols) = _
    rw [Nat.one_add, List.drop_succ_cons, List.drop_left' len]
  simp [unitSignWidth?, Coordinates.ofCochain, front, back, info, parity,
    and_comm, and_left_comm]

def Coordinates.toCochain (c : Coordinates) : IntegerCochain c.rows c.cols :=
  fun edge => c.values[position edge]'(by rw [c.shape]; exact position_lt edge)

@[simp] theorem Coordinates.entries_toCochain (c : Coordinates) :
    entries c.toCochain = c.values := by
  apply List.ext_getElem
  · simp [entries, c.shape]; omega
  · intro i hi hv
    cases i with
    | zero => rfl
    | succ i =>
      simp only [entries, List.getElem_cons_succ]
      by_cases h : i < c.cols
      · rw [List.getElem_append_left (by simpa using h)]
        simp [Coordinates.toCochain, position, Nat.add_comm]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, Coordinates.toCochain, position, List.length_ofFn]
        congr 1
        omega

theorem Coordinates.bytes_toCochain (c : Coordinates) :
    c.bytes = encode c.toCochain := by
  rw [← Coordinates.bytes_ofCochain]
  simp [Coordinates.ofCochain, Coordinates.bytes]

/-- Generic address-only retrieval and legacy replay accept exactly the
encodings produced by the dimensioned Paper 1 cochain serializer. -/
theorem canonical_iff (bytes : Bytes) : canonical bytes = true ↔
    ∃ rows cols, ∃ v : IntegerCochain rows cols, bytes = encode v := by
  constructor
  · intro accepted
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨c.rows, c.cols, c.toCochain, ((decode?_eq_some_iff _ _).mp hc).trans c.bytes_toCochain⟩
  · rintro ⟨_, _, v, rfl⟩
    simp [canonical]

open Transfer.PathSignature.NativeSignSampler

private theorem unit_parity {w : ℕ} (masked : Fin w → Bool) (i : Fin w) :
    normalObservation (1 : Matrix (Fin w) (Fin w) ℤ) 1 0 masked ⟨some (.inr i), 0⟩ =
      if masked i then 2 else -2 := by
  change (1 + 1) * (∑ j, (1 : Matrix (Fin w) (Fin w) ℤ) i j * sign (masked j)) = _
  have atRow : (∑ j, (1 : Matrix (Fin w) (Fin w) ℤ) i j * sign (masked j)) = sign (masked i) := by
    simp [Matrix.one_apply, ite_mul]
  rw [atRow]
  cases masked i <;> rfl

/-- For any key of the claimed width the admitted bytes are exactly the image
of the direct native sampler, with a nonempty key as in the wallet CLI. -/
theorem unitSignWidth?_eq_some_iff {w : ℕ} (key : Fin w → Bool) (bytes : Bytes) :
    unitSignWidth? bytes = some w ↔ 0 < w ∧
      ∃ message, bytes = ciphertextBytes (1 : Matrix (Fin w) (Fin w) ℤ) 1 0 key message := by
  constructor
  · intro accepted
    have canonicalBytes : canonical bytes = true := by
      cases hc : decode? bytes with
      | none => simp [unitSignWidth?, hc] at accepted
      | some _ => simp [canonical, hc]
    obtain ⟨rows, cols, v, rfl⟩ := (canonical_iff _).1 canonicalBytes
    obtain ⟨pos, same, width, hExact, hInfo, hParity⟩ := (unitSignWidth?_encode_iff _ _).1 accepted
    subst rows; subst cols
    let masked : Fin w → Bool := fun i => decide (v ⟨some (.inr i), 0⟩ = 2)
    have realized : normalObservation (1 : Matrix (Fin w) (Fin w) ℤ) 1 0 masked = v := by
      funext ⟨edge, component⟩
      have hc : component = 0 := Subsingleton.elim _ _
      subst component
      cases edge with
      | none => exact hExact.symm
      | some edge =>
        cases edge with
        | inl i => exact (hInfo i).symm
        | inr i =>
          rw [unit_parity]
          rcases hParity i with h | h <;> simp [masked, h]
    refine ⟨pos, mask key masked, ?_⟩
    have unmask : mask key (mask key masked) = masked := by
      funext i
      change (key i == (key i == masked i)) = masked i
      cases key i <;> cases masked i <;> rfl
    rw [ciphertextBytes_normal _ _ _ (identity_gram w), unmask]
    exact congrArg encode realized.symm
  · rintro ⟨pos, message, rfl⟩
    rw [ciphertextBytes_normal _ _ _ (identity_gram w)]
    apply (unitSignWidth?_encode_iff _ _).2
    refine ⟨pos, rfl, rfl, rfl, fun _ => rfl, fun i => ?_⟩
    rw [unit_parity]
    split <;> simp

end HomotopicalEncryption.Protocol.Storage.CoupledCiphertext.Profile
