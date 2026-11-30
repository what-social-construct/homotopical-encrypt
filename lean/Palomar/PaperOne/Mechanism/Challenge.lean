module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent Paper 1 statements. The section-to-theorem crosswalk is in README.md. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HomotopicalEncryption.Palomar.PaperOne.GeometryEntry

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped BigOperators

/-- The three components are the harmonic cochain and the two orthogonal noise components. -/
theorem uniqueHodgeDecomposition {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq n] [DecidableEq m] [DecidableEq k]
    (d₀ : Matrix m n ℝ) (d₁ : Matrix k m ℝ) (squareZero : d₁ * d₀ = 0) (b : m → ℝ) :
    ∃! p : (m → ℝ) × (m → ℝ) × (m → ℝ),
      b = p.1 + p.2.1 + p.2.2 ∧
      (d₀ * d₀.transpose + d₁.transpose * d₁).mulVec p.1 = 0 ∧
      (∃ x, p.2.1 = d₀.mulVec x) ∧ (∃ y, p.2.2 = d₁.transpose.mulVec y) ∧
      dotProduct p.1 p.2.1 = 0 ∧ dotProduct p.1 p.2.2 = 0 ∧
      dotProduct p.2.1 p.2.2 = 0 := by
  sorry

abbrev Edges (m n : ℕ) := Option (Fin n ⊕ Fin m)
abbrev ScalarCochains (ι : Type) [Fintype ι] := EuclideanSpace ℝ (Σ _ : ι, Fin 1)
abbrev OneCochains (m n : ℕ) := ScalarCochains (Edges m n)

variable {m n : ℕ}

/-- The only nonzero vertex-to-edge differential is the separate exact edge. -/
def coboundaryZero (m n : ℕ) : ScalarCochains Unit →ₗ[ℝ] OneCochains m n where
  toFun a := WithLp.toLp 2 fun p => if p.1 = none then a ⟨(), p.2⟩ else 0
  map_add' _ _ := by
    apply PiLp.ext
    intro p
    by_cases h : p.1 = none <;> simp [h, PiLp.add_apply]
  map_smul' _ _ := by
    apply PiLp.ext
    intro p
    by_cases h : p.1 = none <;> simp [h, PiLp.smul_apply]

/-- The edge-to-face differential sends (a,x,y) to y-Bx. -/
def coboundaryOne (B : Matrix (Fin m) (Fin n) ℤ) :
    OneCochains m n →ₗ[ℝ] ScalarCochains (Fin m) where
  toFun b := WithLp.toLp 2 fun p =>
    b ⟨some (.inr p.1), 0⟩ - ∑ i, (B p.1 i : ℝ) * b ⟨some (.inl i), 0⟩
  map_add' _ _ := by
    apply PiLp.ext
    intro p
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' _ _ := by
    apply PiLp.ext
    intro p
    simp [PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_left_comm]

theorem coboundaryComposite (B : Matrix (Fin m) (Fin n) ℤ) :
    (coboundaryOne B).comp (coboundaryZero m n) = 0 := by
  apply LinearMap.ext
  intro b
  apply PiLp.ext
  intro p
  simp [coboundaryOne, coboundaryZero]

/-- Three-term complex extended by zero outside degrees 0, 1, 2. -/
structure ThreeTerm where
  C0 : ModuleCat.{0} ℝ
  C1 : ModuleCat.{0} ℝ
  C2 : ModuleCat.{0} ℝ
  d0 : C0 ⟶ C1
  d1 : C1 ⟶ C2
  squareZero : d0 ≫ d1 = 0

def ThreeTerm.term (D : ThreeTerm) (i : ℤ) : ModuleCat ℝ :=
  if i = 0 then D.C0 else if i = 1 then D.C1 else if i = 2 then D.C2 else 0

def ThreeTerm.differential (D : ThreeTerm) (i : ℤ) : D.term i ⟶ D.term (i + 1) := by
  by_cases h0 : i = 0
  · subst i
    exact D.d0
  by_cases h1 : i = 1
  · subst i
    exact D.d1
  exact 0

def ThreeTerm.complex (D : ThreeTerm) : CochainComplex (ModuleCat ℝ) ℤ :=
  CochainComplex.of D.term D.differential (by
    intro i
    by_cases h0 : i = 0
    · subst i
      exact D.squareZero
    by_cases h1 : i = 1
    · subst i
      change D.d1 ≫ (0 : D.C2 ⟶ D.term 3) = 0
      simp
    simp [ThreeTerm.differential, h0, h1])

def coupledData (B : Matrix (Fin m) (Fin n) ℤ) : ThreeTerm where
  C0 := ModuleCat.of ℝ (ScalarCochains Unit)
  C1 := ModuleCat.of ℝ (OneCochains m n)
  C2 := ModuleCat.of ℝ (ScalarCochains (Fin m))
  d0 := ModuleCat.ofHom (coboundaryZero m n)
  d1 := ModuleCat.ofHom (coboundaryOne B)
  squareZero := ModuleCat.hom_ext (coboundaryComposite B)

/-- The declared public tests are precisely the degrees of nonzero cohomology. -/
def nonzeroDegrees (X : CochainComplex (ModuleCat.{0} ℝ) ℤ) : Set ℤ :=
  {i | ¬ IsZero (X.homology i)}

def publicClass (B : Matrix (Fin m) (Fin n) ℤ) : Set ℤ := nonzeroDegrees (coupledData B).complex

/-- At fixed dimensions the cellular cochain complexes are isomorphic and
give equal answers to every declared public test. -/
theorem samePublicHomotopyClass (B C : Matrix (Fin m) (Fin n) ℤ) :
    Nonempty ((coupledData B).complex ≅ (coupledData C).complex) ∧
      publicClass B = publicClass C := by
  sorry

/-- The native ciphertext coordinates (a,z-Bᵀu,Bz+u) before serialization. -/
def sample (B : Matrix (Fin m) (Fin n) ℤ) (z : Fin n → ℤ) (a : ℤ) (u : Fin m → ℤ) :
    OneCochains m n :=
  WithLp.toLp 2 fun p => ((match p.1 with
    | none => a
    | some (.inl i) => z i - ∑ r, B r i * u r
    | some (.inr r) => (∑ i, B r i * z i) + u r : ℤ) : ℝ)

/-- The operative Hodge projector uses the adjoints in the fixed Euclidean metric. -/
def projectFrom (d₀ : ScalarCochains Unit →ₗ[ℝ] OneCochains m n)
    (d₁ : OneCochains m n →ₗ[ℝ] ScalarCochains (Fin m)) :
    OneCochains m n →ₗ[ℝ] OneCochains m n :=
  (LinearMap.ker (d₀.comp d₀.adjoint + d₁.adjoint.comp d₁)).starProjection.toLinearMap

def harmonicProjection (B : Matrix (Fin m) (Fin n) ℤ) :
    OneCochains m n →ₗ[ℝ] OneCochains m n := projectFrom (coboundaryZero m n) (coboundaryOne B)

/-- Private projection recovers the full harmonic graph point, whose information
coordinates are exactly the original integer message coefficients. -/
theorem privateProjectionRecoversMessage (B : Matrix (Fin m) (Fin n) ℤ) (z : Fin n → ℤ)
    (a : ℤ) (u : Fin m → ℤ) :
    harmonicProjection B (sample B z a u) =
      WithLp.toLp 2 (fun p => match p.1 with
        | none => 0
        | some (.inl i) => (z i : ℝ)
        | some (.inr r) => ∑ i, (B r i : ℝ) * (z i : ℝ)) := by
  sorry

/-- Two operative witnesses agree on the public class and observed cochain
while giving distinct harmonic targets for that very cochain. -/
theorem publicObservationHasDistinctOperativeTargets :
    ∃ (B C : Matrix (Fin 1) (Fin 1) ℤ) (b : OneCochains 1 1),
      publicClass B = publicClass C ∧
      b = sample B (fun _ => 1) 0 (fun _ => 1) ∧
      b = sample C (fun _ => -1) 0 (fun _ => 1) ∧
      harmonicProjection B b ≠ harmonicProjection C b := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.GeometryEntry

namespace HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

open scoped BigOperators Matrix

variable {rows cols : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def mask (key message : Bits cols) : Bits cols := fun i => key i == message i

def signedColumns (A : Matrix (Fin rows) (Fin cols) ℤ) (key : Bits cols) :
    Matrix (Fin rows) (Fin cols) ℤ := fun r i => A r i * sign (key i)

def coefficients (d : ℤ) (message : Bits cols) : Fin cols → ℤ :=
  fun i => d * sign (message i)

/-- Natural magnitudes use framed little-endian base-256 digits. -/
def frame : List UInt8 → List UInt8 → List UInt8
  | [], tail => 0 :: tail
  | b :: bs, tail => 1 :: b :: frame bs tail

def wireNat (n : ℕ) (tail : List UInt8) : List UInt8 :=
  frame ((Nat.digits 256 n).map UInt8.ofNat) tail

def wireInt : ℤ → List UInt8 → List UInt8
  | .ofNat n, tail => 0 :: wireNat n tail
  | .negSucc n, tail => 1 :: wireNat (n + 1) tail

def wireEntries : List ℤ → List UInt8 → List UInt8
  | [], tail => tail
  | z :: zs, tail => wireInt z (wireEntries zs tail)

/-- Versioned full-cochain packet in exact, information, parity order. -/
def encodeCoordinates (a : ℤ) (info : Fin cols → ℤ) (parity : Fin rows → ℤ) : List UInt8 :=
  [72, 79, 68, 71, 69, 95, 67, 73, 80, 72, 69, 82, 84, 69, 88, 84, 95, 86, 49] ++
    wireNat rows (wireNat cols (wireNat (1 + cols + rows) (wireNat 1
      (wireEntries (a :: (List.ofFn info ++ List.ofFn parity)) []))))

/-- The emitted ciphertext before using the orthogonal-column assumption. -/
def ciphertext (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (key message : Bits cols) : List UInt8 :=
  let B := signedColumns A key
  let z := coefficients d message
  let u := fun r => ∑ i, B r i * sign (message i)
  encodeCoordinates a (fun i => z i - ∑ r, B r i * u r) (fun r => (∑ i, B r i * z i) + u r)

def fixedCiphertext (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (masked : Bits cols) : List UInt8 :=
  encodeCoordinates a (fun _ : Fin cols => 0) (fun r => (d + 1) * ∑ i, A r i * sign (masked i))

/-- Integer graph vectors inside the common real space of scalar one-cochains. -/
def graphLattice (A : Matrix (Fin rows) (Fin cols) ℤ) (key : Bits cols) :
    Set (EuclideanSpace ℝ (Σ _ : Option (Fin cols ⊕ Fin rows), Fin 1)) :=
  Set.range fun z : Fin cols → ℤ => WithLp.toLp 2 fun p =>
    match p.1 with
    | none => (0 : ℝ)
    | some (.inl i) => (z i : ℝ)
    | some (.inr r) => ∑ i, (signedColumns A key r i : ℝ) * (z i : ℝ)

/-- Exact success fraction among the equally likely keys on this ciphertext fiber. -/
def success {V : Type*} (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (masked : Bits cols) (disclose : Bits cols → V) (decode : List UInt8 × V → (Fin cols → ℤ)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun key : Bits cols =>
    decode (ciphertext A d a key (mask key masked), disclose key) =
      coefficients d (mask key masked)).card : ℝ) / (2 : ℝ)^cols

def viewCount {V : Type*} (disclose : Bits cols → V) : ℕ := by
  classical
  exact (Finset.univ.image disclose).card

/-- Coefficients of the returned graph vector are its information coordinates. -/
abbrev GraphTarget (m n : ℕ) := ℤ × (Fin n → ℤ) × (Fin m → ℤ)

def graphCost (B : Matrix (Fin rows) (Fin cols) ℤ) (b : GraphTarget rows cols)
    (w : Fin cols → ℤ) : ℝ :=
  (b.1 : ℝ)^2 + (∑ i, ((b.2.1 i : ℝ) - (w i : ℝ))^2) +
    ∑ r, ((b.2.2 r : ℝ) - ∑ i, (B r i : ℝ) * (w i : ℝ))^2

def fixedTarget (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ) (masked : Bits cols) :
    GraphTarget rows cols :=
  (a, (fun _ => 0), (fun r => (d + 1) * ∑ i, A r i * sign (masked i)))

variable (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ) (positive : 0 < d)
  (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
  (masked : Bits cols)

include positive orthogonal

/-- Every key selects exactly one original sign message at these bytes. -/
theorem ciphertext_fiber (key message : Bits cols) :
    ciphertext A d a key message = fixedCiphertext A d a masked ↔ message = mask key masked := by
  sorry

/-- Exactly 2^cols distinct embedded lattices occur at these same bytes. -/
theorem compatible_lattices_card :
    {L | ∃ key message : Bits cols, ciphertext A d a key message = fixedCiphertext A d a masked ∧
      graphLattice A key = L}.ncard = 2^cols := by
  sorry

/-- Every decoder is bounded by M/2^cols and some decoder attains it, where M
is the number of realized values of the deterministic extra disclosure. -/
theorem sharp_disclosure_probability {V : Type*} (disclose : Bits cols → V) :
    (∀ decode, success A d a masked disclose decode ≤ (viewCount disclose : ℝ) / (2 : ℝ)^cols) ∧
    (∃ decode, success A d a masked disclose decode = (viewCount disclose : ℝ) / (2 : ℝ)^cols) := by
  sorry

/-- On the common decoded ciphertext, one exact CVP query with the generating
basis returns coefficients whose signs give the compatible message. -/
theorem one_cvp_query_recovers (key : Bits cols)
    (solve : Matrix (Fin rows) (Fin cols) ℤ → GraphTarget rows cols → (Fin cols → ℤ))
    (minimizes : ∀ B b w, graphCost B b (solve B b) ≤ graphCost B b w) :
    (fun i => decide (0 < solve (signedColumns A key) (fixedTarget A d a masked) i)) =
      mask key masked := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

namespace HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

/-- The full fresh-sign experiment partitions its 2^n by 2^n key–message
pairs into 2^n distinct emitted ciphertexts, each with exactly 2^n pairs. -/
theorem key_message_ciphertext_partition {rows cols : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ) (positive : 0 < d)
    (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ)) :
    Fintype.card (Bits cols × Bits cols) = (2^cols) * (2^cols) ∧
    (Set.range (fun p : Bits cols × Bits cols => ciphertext A d a p.1 p.2)).ncard = 2^cols ∧
    ∀ bytes ∈ Set.range (fun p : Bits cols × Bits cols => ciphertext A d a p.1 p.2),
      {p : Bits cols × Bits cols | ciphertext A d a p.1 p.2 = bytes}.ncard = 2^cols := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

namespace HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

open scoped BigOperators Matrix

/-- Give the public decoder the CVP answer for every signed basis at the same
ciphertext, without identifying the generating key. A decoder told which basis
generated it reads the signs from that basis's answer. -/
theorem exact_recovery_comparison {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℤ)
    (d a : ℤ) (positive : 0 < d)
    (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
    (masked : Bits cols)
    (solve : Matrix (Fin rows) (Fin cols) ℤ → GraphTarget rows cols → (Fin cols → ℤ))
    (minimizes : ∀ B b w, graphCost B b (solve B b) ≤ graphCost B b w) :
    let answers := fun k => solve (signedColumns A k) (fixedTarget A d a masked)
    (∀ key, (fun i => decide (0 < answers key i)) = mask key masked) ∧
    (∀ decode, success A d a masked (fun _ => answers) decode ≤ 1 / (2 : ℝ)^cols) ∧
    (∃ decode, success A d a masked (fun _ => answers) decode = 1 / (2 : ℝ)^cols) := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

namespace HomotopicalEncryption.Palomar.PaperOne.Residual

open scoped BigOperators Matrix

variable {rows cols : ℕ}

/-- The Boolean encoding of a sign, positive for true and negative for false. -/
def sign (bit : Bool) : ℤ := if bit then 1 else -1

/-- Integer coefficients of the message compatible with this key and fixed public mask. -/
def center (d : ℤ) (key masked : Fin cols → Bool) (i : Fin cols) : ℤ :=
  d * sign (key i == masked i)

/-- The squared Euclidean distance from the decoded ciphertext
`(a,0,(d+1)Aτ)` to the graph lattice point `(0,w,A diag(key) w)`.
The two sums compare the information and parity coordinates, respectively. -/
def squaredCost (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
    (key masked : Fin cols → Bool) (w : Fin cols → ℤ) : ℝ :=
  (a : ℝ)^2 + (∑ i, (w i : ℝ)^2) +
    ∑ r, ((((d + 1) * ∑ i, A r i * sign (masked i) : ℤ) : ℝ) -
      ∑ i, ((A r i * sign (key i) : ℤ) : ℝ) * (w i : ℝ))^2

variable (A : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ)
  (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
  (key masked : Fin cols → Bool)

include orthogonal

/-- The distance has a constant residual plus the squared coefficient error scaled by `d+1`. -/
theorem squaredCost_eq_residual_add_error (w : Fin cols → ℤ) :
    squaredCost A d a key masked w =
      (a : ℝ)^2 + (d : ℝ) * (d + 1) * cols +
        (1 + (d : ℝ)) * ∑ i, ((center d key masked i : ℝ) - (w i : ℝ))^2 := by
  sorry

/-- For positive scale, every other integer coefficient vector costs at least `d+1` more. -/
theorem cost_gap (positive : 0 < d) {w : Fin cols → ℤ}
    (different : w ≠ center d key masked) :
    squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) ≤
      squaredCost A d a key masked w := by
  sorry

/-- In positive dimension, some different integer vector realizes the gap exactly. -/
theorem cost_gap_attained (i : Fin cols) :
    ∃ w : Fin cols → ℤ, w ≠ center d key masked ∧
      squaredCost A d a key masked w =
        squaredCost A d a key masked (center d key masked) + (1 + (d : ℝ)) := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.Residual

namespace HomotopicalEncryption.Palomar.PaperOne.ParityDecision

open scoped BigOperators

/-- The weight row and identity rows of the integer graph lattice for a subset-sum input. -/
def coupling {n : ℕ} (weight : Fin n → ℕ) : Matrix (Fin (n+1)) (Fin n) ℤ :=
  Fin.cases (fun j => (weight j : ℤ)) (fun i j => if i = j then 1 else 0)

/-- Squared distance from the parity target (0,0,(target,1,…,1)) to the
graph point indexed by the integer coefficients z. -/
def distance {n : ℕ} (weight : Fin n → ℕ) (target : ℕ) (z : Fin n → ℤ) : ℤ :=
  (∑ i : Fin (n+1), (Fin.cases (target : ℤ) (fun _ => 1) i -
      ∑ j, coupling weight i j * z j)^2) + ∑ j, z j ^ 2

/-- The graph lattice has a point within squared distance n exactly when a subset
of the given weights sums to the target. -/
theorem subsetSum_iff_parityTarget {n : ℕ} (weight : Fin n → ℕ) (target : ℕ) :
    (∃ select : Fin n → Bool, (∑ j, if select j then weight j else 0) = target) ↔
      ∃ z : Fin n → ℤ, distance weight target z ≤ (n : ℤ) := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.ParityDecision

namespace HomotopicalEncryption.Palomar.PaperOne.OracleEntry

open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Bytes := List UInt8
abbrev Seed := Fin 32 → Fin 256
abbrev Digest := Fin 32 → Fin 256

/-- A deterministic adaptive byte-query strategy; fixing independent decoder coins
or an independent ideal CVP oracle can choose any such strategy. -/
inductive Strategy (n : ℕ) where
  | guess (message : Bits n)
  | query (input : Bytes) (next : Digest → Strategy n)

def run {n : ℕ} (oracle : Bytes → Digest) : Strategy n → Bits n
  | .guess m => m
  | .query b next => run oracle (next (oracle b))

def within {n : ℕ} : ℕ → Strategy n → Prop
  | _, .guess _ => True
  | 0, .query _ _ => False
  | q + 1, .query _ next => ∀ r, within q (next r)

/-- The public wrapper queries the credential and the complete ciphertext on the
same oracle. Its continuation receives both digests, the operator root and the
raw ciphertext. Any deterministic public instance codec can be included in it. -/
def release {n : ℕ} (decode : Digest → Digest → Digest → Bytes → Strategy n)
    (credential ciphertext : Bytes) (root : Digest) : Strategy n :=
  .query credential fun cr => .query ciphertext fun ct => decode cr root ct ciphertext

/-- Uniform expectation on a nonempty finite space. -/
def mean {α : Type} [Fintype α] (f : α → ℚ) : ℚ := (∑ x, f x) / Fintype.card α

/-- Sample independent uniform digest entries on a finite set containing all
possible openings. All answers outside that set may be fixed arbitrarily. -/
def shared (bank : Finset Bytes) (outside : Bytes → Digest) (table : bank → Digest)
    (b : Bytes) : Digest := if h : b ∈ bank then table ⟨b,h⟩ else outside b

/-- At a fixed ciphertext mask, this is the unique message for the sampled key. -/
def compatible {n : ℕ} (key masked : Bits n) : Bits n := fun i => key i == masked i

/-- Full-message recovery with a uniform sign key, private uniform 32-byte nonce
and a uniformly sampled shared table. The operator root is the table value at the
actual secret opening. The two honest digest queries precede the decoder budget
q; the ciphertext mask, public credential, outside answers and decoder are fixed
independently of all three random choices. -/
theorem shared_table_recovery_le {n q : ℕ} (bank : Finset Bytes)
    (opening : Bits n → Seed → bank) (nonceInjective : ∀ k, Function.Injective (opening k))
    (outside : Bytes → Digest) (masked : Bits n) (credential ciphertext : Bytes)
    (decode : Digest → Digest → Digest → Bytes → Strategy n)
    (bounded : ∀ cr root ct bytes, within q (decode cr root ct bytes)) :
    mean (fun key => mean (fun seed => mean (fun table : bank → Digest =>
      if run (shared bank outside table)
          (release decode credential ciphertext (table (opening key seed))) =
        compatible key masked then 1 else 0))) ≤
      1 / (2 : ℚ)^n + (q + 2 : ℚ) / (256 : ℚ)^32 := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.OracleEntry

namespace HomotopicalEncryption.Palomar.PaperOne.WireEntry

open scoped BigOperators Matrix
open OracleEntry

variable {rows cols : ℕ}

/-- The dimensioned row-major coupled operator packet. -/
def matrixPacket (B : Matrix (Fin rows) (Fin cols) ℤ) : Bytes :=
  [72,79,68,71,69,95,67,79,85,80,76,73,78,71,95,86,49] ++
    FiniteEntry.wireNat rows (FiniteEntry.wireNat cols (FiniteEntry.wireEntries
      (List.ofFn fun k : Fin (rows * cols) => B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) []))

def fixed32 (v : Fin 32 → Fin 256) (tail : Bytes) : Bytes :=
  FiniteEntry.frame (List.ofFn fun i => UInt8.ofNat (v i).val) tail

/-- Canonical V1 operator commitment preimage. -/
def opening (A : Matrix (Fin rows) (Fin cols) ℤ) (key : Bits cols) (nonce : Seed) : Bytes :=
  [72,79,68,71,69,95,79,80,69,82,65,84,79,82,95,67,79,77,77,73,84,77,69,78,84,95,86,49] ++
    FiniteEntry.frame (matrixPacket (FiniteEntry.signedColumns A key)) (fixed32 nonce [])

/-- Canonical V1 credential preimage built from the fixed source operator and salt. -/
def credential (source : Matrix (Fin rows) (Fin cols) ℤ) (salt : Bytes) : Bytes :=
  [72,79,68,71,69,95,78,65,84,73,86,69,95,67,82,69,68,69,78,84,73,65,76,95,86,49] ++
    FiniteEntry.frame salt (matrixPacket source)

/-- V2 public instance containing the credential, operator root and ciphertext digest, respectively. -/
def instanceBytes (cr root ct : Digest) : Bytes :=
  [72,79,68,71,69,95,78,65,84,73,86,69,95,73,78,83,84,65,78,67,69,95,86,50] ++
    fixed32 cr (fixed32 root (fixed32 ct []))

/-- All inputs reachable as the answers of an adaptive strategy vary. -/
def querySites {n : ℕ} : Strategy n → Finset Bytes
  | .guess _ => ∅
  | .query b next => insert b (Finset.univ.biUnion fun answer => querySites (next answer))

def publicRelease (decode : Bytes × Bytes → Strategy cols) (cred cipher : Bytes) (root : Digest) :
    Strategy cols :=
  release (fun cr op ct raw => decode (instanceBytes cr op ct, raw)) cred cipher root

/-- Independent table entries for all private openings and every possible public query.
The latter include the honest credential and ciphertext queries. -/
def bank (A source : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ) (salt : Bytes)
    (decode : Bytes × Bytes → Strategy cols) : Finset Bytes :=
  (Finset.univ.image fun p : Bits cols × Seed => opening A p.1 p.2) ∪
    (Finset.univ.biUnion fun p : Bits cols × Bits cols × Digest =>
      querySites (publicRelease decode (credential source salt) (FiniteEntry.ciphertext A d a p.1 p.2.1) p.2.2))

/-- One fresh key/message/nonce sample. The private opening, honest wrapper
and adaptive decoder all use the same table. -/
def outcome (A source : Matrix (Fin rows) (Fin cols) ℤ) (d a : ℤ) (salt : Bytes)
    (decode : Bytes × Bytes → Strategy cols) (key message : Bits cols) (nonce : Seed)
    (t : bank A source d a salt decode → Digest) : ℚ :=
  let oracle := shared (bank A source d a salt decode) (fun _ _ => 0) t
  let raw := FiniteEntry.ciphertext A d a key message
  if run oracle (publicRelease decode (credential source salt) raw (oracle (opening A key nonce))) = message
    then 1 else 0

/-- Full-message recovery in the one-use canonical V2 experiment, averaging over independent
uniform keys, messages, private 32-byte nonces and shared random-oracle entries. -/
theorem canonical_recovery_le {q : ℕ} (A source : Matrix (Fin rows) (Fin cols) ℤ)
    (d a : ℤ) (positive : 0 < d)
    (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
    (salt : Bytes) (decode : Bytes × Bytes → Strategy cols) (bounded : ∀ v, within q (decode v)) :
    mean (fun key => mean (fun message => mean (fun nonce => mean (fun table =>
      outcome A source d a salt decode key message nonce table)))) ≤
      1 / (2 : ℚ)^cols + (q + 2 : ℚ) / (256 : ℚ)^32 := by
  sorry

end HomotopicalEncryption.Palomar.PaperOne.WireEntry
