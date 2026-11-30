module

public import HCP.CoupledSemantics
public import Hardness
public import Mathlib.Tactic.Ring
public import HCP.FiniteRecovery.Native
public import HCP.CoupledCVPDecision
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Protocol.Transfer.PathSignature.NativeCommittedRandomOracle
public import Palomar.PaperOne.Residual.Solution
public import Palomar.PaperOne.Mechanism.NativeOracle

/-! Proofs for the Paper 1 mechanism selection. The three residual proofs are imported from the focused entry. -/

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
  obtain ⟨h, e, c, split, hh, he, hc, orth⟩ :=
    _root_.Hodge_Decomposition_Theorem d₀ d₁ squareZero b
  refine ⟨⟨h, e, c⟩, ⟨split, hh, he, hc, orth⟩, ?_⟩
  rintro ⟨h', e', c'⟩ ⟨split', hh', he', hc', _⟩
  obtain ⟨rfl, rfl, rfl⟩ :=
    _root_.Hodge_Decomposition_unique d₀ d₁ squareZero split' hh' he' hc' split hh he hc
  rfl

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

private theorem nativeZero (B : Matrix (Fin m) (Fin n) ℤ) :
    coboundaryZero m n = (Sheaf.HCPCoupledFamily.sheaf B).delta0 := by
  apply LinearMap.ext
  intro a
  apply PiLp.ext
  rintro ⟨e, j⟩
  exact (Sheaf.HCPCoupledFamily.delta0_apply B a e j).symm

private theorem nativeOne (B : Matrix (Fin m) (Fin n) ℤ) :
    coboundaryOne B = (Sheaf.HCPCoupledFamily.sheaf B).delta1 := by
  apply LinearMap.ext
  intro b
  apply PiLp.ext
  rintro ⟨r, j⟩
  have zero : j = 0 := Subsingleton.elim _ _
  subst j
  exact (Sheaf.HCPCoupledFamily.delta1_apply B b r).symm

private theorem nativeComplex (B : Matrix (Fin m) (Fin n) ℤ) :
    (coupledData B).complex = (Helfer.CochainModel.ofSheaf
      (Sheaf.HCPCoupledFamily.sheaf B)).complex := by
  let D := Helfer.CochainModel.ofSheaf (Sheaf.HCPCoupledFamily.sheaf B)
  let T : ThreeTerm := ⟨D.C0, D.C1, D.C2, D.d0, D.d1, D.squareZero⟩
  have same : coupledData B = T := by
    unfold coupledData
    dsimp only [T, D, Helfer.CochainModel.ofSheaf]
    congr 2 <;> first | exact nativeZero B | exact nativeOne B
  rw [same]
  rfl

/-- At fixed dimensions the cellular cochain complexes are isomorphic and
give equal answers to every declared public test. -/
theorem samePublicHomotopyClass (B C : Matrix (Fin m) (Fin n) ℤ) :
    Nonempty ((coupledData B).complex ≅ (coupledData C).complex) ∧
      publicClass B = publicClass C := by
  constructor
  · rw [nativeComplex B, nativeComplex C]
    exact ⟨(HCP.CoupledSemantics.strictIso B C).complexIso⟩
  · unfold publicClass
    rw [nativeComplex B, nativeComplex C]
    exact HCP.CoupledSemantics.theory_eq B C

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
  unfold harmonicProjection
  rw [nativeZero B, nativeOne B]
  have observed : sample B z a u =
      WithLp.toLp 2 (fun p => (Sheaf.HCPCoupledEncoding.integerObserved B z a u p : ℝ)) := by
    apply PiLp.ext
    rintro ⟨e, j⟩
    cases e with
    | none => rfl
    | some e => cases e <;> rfl
  rw [observed, Sheaf.HCPCoupledEncoding.integerObserved_cast_eq_observed]
  have projection : projectFrom (Sheaf.HCPCoupledFamily.sheaf B).delta0
      (Sheaf.HCPCoupledFamily.sheaf B).delta1 =
      (Sheaf.HCPCoupledFamily.sheaf B).harmonicOneProjection := rfl
  rw [projection, Sheaf.HCPCoupledEncoding.sample_projection]
  apply PiLp.ext
  rintro ⟨e, j⟩
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

/-- Two operative witnesses agree on the public class and observed cochain
while giving distinct harmonic targets for that very cochain. -/
theorem publicObservationHasDistinctOperativeTargets :
    ∃ (B C : Matrix (Fin 1) (Fin 1) ℤ) (b : OneCochains 1 1),
      publicClass B = publicClass C ∧
      b = sample B (fun _ => 1) 0 (fun _ => 1) ∧
      b = sample C (fun _ => -1) 0 (fun _ => 1) ∧
      harmonicProjection B b ≠ harmonicProjection C b := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1
  let C : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => -1
  let plus : Fin 1 → ℤ := fun _ => 1
  let minus : Fin 1 → ℤ := fun _ => -1
  have same : sample B plus 0 plus = sample C minus 0 plus := by
    apply PiLp.ext
    rintro ⟨e, j⟩
    cases e with
    | none => rfl
    | some e => cases e <;> norm_num [sample, B, C, plus, minus]
  refine ⟨B, C, sample B plus 0 plus, (samePublicHomotopyClass B C).2, rfl, same, ?_⟩
  intro equal
  rw [privateProjectionRecoversMessage, same, privateProjectionRecoversMessage] at equal
  have coordinate := congrArg (fun b : OneCochains 1 1 => b ⟨some (.inl 0), 0⟩) equal
  norm_num [plus, minus] at coordinate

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

open Protocol.Storage
open Protocol.Transfer.PathSignature
open HCP.FiniteRecovery

private theorem frame_eq (digits tail : List UInt8) : frame digits tail = CoupledCodec.frame digits tail := by
  induction digits <;> simp [frame, CoupledCodec.frame, *]

private theorem wireNat_eq (n : ℕ) (tail : List UInt8) : wireNat n tail = CoupledCodec.encodeNat n tail :=
  frame_eq _ _

private theorem wireInt_eq (z : ℤ) (tail : List UInt8) : wireInt z tail = CoupledCodec.encodeInt z tail := by
  cases z <;> simp [wireInt, CoupledCodec.encodeInt, wireNat_eq]

private theorem wireEntries_eq (zs : List ℤ) (tail : List UInt8) :
    wireEntries zs tail = CoupledCodec.encodeEntries zs tail := by
  induction zs <;> simp [wireEntries, CoupledCodec.encodeEntries, wireInt_eq, *]

private theorem ciphertext_eq (key message : Bits cols) :
    ciphertext A d a key message = NativeSignSampler.ciphertextBytes A d a key message := by
  unfold ciphertext encodeCoordinates
  simp only [wireNat_eq, wireEntries_eq]
  rfl

private theorem fixedCiphertext_eq :
    fixedCiphertext A d a masked = NativeSignSampler.normalBytes A d a masked := by
  unfold fixedCiphertext encodeCoordinates
  simp only [wireNat_eq, wireEntries_eq]
  rfl

private theorem graphLattice_eq (key : Bits cols) :
    graphLattice A key = HCP.CoupledRecoverySeparation.embeddedHarmonicLattice
      (NativeSignSampler.presentation A key) := by
  have graphs : graphLattice A key = Set.range (fun z : Fin cols → ℤ =>
      Sheaf.HCPCoupledFamily.graphVector (NativeSignSampler.presentation A key)
        (fun i => (z i : ℝ))) := by
    unfold graphLattice
    congr 1
    funext z
    apply PiLp.ext
    rintro ⟨edge, pos⟩
    cases edge with
    | none => rfl
    | some edge => cases edge <;> rfl
  rw [graphs]
  ext b
  rw [Set.mem_range, HCP.CoupledRecoverySeparation.embeddedHarmonicLattice, Set.mem_ofPred_eq,
    Sheaf.HCPCoupledFamily.mem_harmonicOneLattice_iff]
  exact exists_congr fun _ => eq_comm

private theorem success_eq {V : Type*} (disclose : Bits cols → V)
    (decode : List UInt8 × V → (Fin cols → ℤ)) :
    success A d a masked disclose decode =
      successProbability (Native.viewForMask A d a masked disclose)
        (fun key => NativeSignSampler.coefficients d (NativeSignSampler.mask key masked)) decode := by
  classical
  unfold success successProbability successCount Native.viewForMask
  simp only [ciphertext_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rfl

include positive orthogonal

/-- Every key selects exactly one original sign message at these bytes. -/
theorem ciphertext_fiber (key message : Bits cols) :
    ciphertext A d a key message = fixedCiphertext A d a masked ↔ message = mask key masked := by
  rw [ciphertext_eq, fixedCiphertext_eq]
  exact HCP.CoupledRecoverySeparation.ciphertextBytes_eq_normalBytes_iff A d a positive orthogonal key message masked

/-- Exactly 2^cols distinct embedded lattices occur at these same bytes. -/
theorem compatible_lattices_card :
    {L | ∃ key message : Bits cols, ciphertext A d a key message = fixedCiphertext A d a masked ∧
      graphLattice A key = L}.ncard = 2^cols := by
  have realized : {L | ∃ key message : Bits cols,
        ciphertext A d a key message = fixedCiphertext A d a masked ∧ graphLattice A key = L} =
      Set.range (fun key => HCP.CoupledRecoverySeparation.embeddedHarmonicLattice
        (NativeSignSampler.presentation A key)) := by
    ext L
    constructor
    · rintro ⟨key, _, _, rfl⟩
      exact ⟨key, (graphLattice_eq A key).symm⟩
    · rintro ⟨key, rfl⟩
      exact ⟨key, mask key masked, (ciphertext_fiber A d a positive orthogonal masked _ _).mpr rfl,
        graphLattice_eq A key⟩
  rw [realized]
  exact HCP.CoupledRecoverySeparation.compatible_lattices_card A d a positive orthogonal masked

/-- Every decoder is bounded by M/2^cols and some decoder attains it, where M
is the number of realized values of the deterministic extra disclosure. -/
theorem sharp_disclosure_probability {V : Type*} (disclose : Bits cols → V) :
    (∀ decode, success A d a masked disclose decode ≤ (viewCount disclose : ℝ) / (2 : ℝ)^cols) ∧
    (∃ decode, success A d a masked disclose decode = (viewCount disclose : ℝ) / (2 : ℝ)^cols) := by
  have exactOpt := Native.optimalProbability_eq_view_count A d a positive orthogonal masked disclose
  constructor
  · intro decode
    rw [success_eq]
    exact (successProbability_le_optimalProbability _ _ decode).trans_eq exactOpt
  · obtain ⟨decode, best⟩ := exists_successProbability_eq_optimalProbability
      (Native.viewForMask A d a masked disclose)
      (fun key => NativeSignSampler.coefficients d (NativeSignSampler.mask key masked))
    exact ⟨decode, (success_eq A d a masked disclose decode).trans (best.trans exactOpt)⟩

/-- On the common decoded ciphertext, one exact CVP query with the generating
basis returns coefficients whose signs give the compatible message. -/
theorem one_cvp_query_recovers (key : Bits cols)
    (solve : Matrix (Fin rows) (Fin cols) ℤ → GraphTarget rows cols → (Fin cols → ℤ))
    (minimizes : ∀ B b w, graphCost B b (solve B b) ≤ graphCost B b w) :
    (fun i => decide (0 < solve (signedColumns A key) (fixedTarget A d a masked) i)) =
      mask key masked := by
  let B := signedColumns A key
  let b := fixedTarget A d a masked
  let z := coefficients d (mask key masked)
  have sameCost (w : Fin cols → ℤ) : graphCost B b w =
      HCP.CoupledSignResidual.fixedMaskCost A d a key masked w := by
    unfold HCP.CoupledSignResidual.fixedMaskCost
    rw [HCP.CoupledCVP.squaredDistance_eq_objective]
    rfl
  have least := minimizes B b z
  rw [sameCost, sameCost] at least
  have answer : solve B b = z := by
    by_contra other
    have gap := HCP.CoupledSignResidual.cost_gap A d a orthogonal key masked positive other
    change HCP.CoupledSignResidual.fixedMaskCost A d a key masked z + (1 + (d : ℝ)) ≤ _ at gap
    have pos : (0 : ℝ) < d := by exact_mod_cast positive
    linarith
  change (fun i => decide (0 < solve B b i)) = _
  rw [answer]
  funext i
  change decide (0 < d * sign (mask key masked i)) = mask key masked i
  cases mask key masked i <;> simp [sign, positive, positive.le]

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
  let unitKey : Bits cols := fun _ => true
  have unit_mask (m : Bits cols) : mask unitKey m = m := by
    funext i
    cases h : m i <;> simp [mask, unitKey, h]
  have cancel (k m : Bits cols) : mask k (mask k m) = m := by
    funext i
    cases h : k i <;> cases h' : m i <;> simp [mask, h, h']
  have factor (k m : Bits cols) : ciphertext A d a k m = fixedCiphertext A d a (mask k m) :=
    (ciphertext_fiber A d a positive orthogonal (mask k m) k m).2 (cancel k m).symm
  have sectionBytes (m : Bits cols) : ciphertext A d a unitKey m = fixedCiphertext A d a m :=
    (ciphertext_fiber A d a positive orthogonal m unitKey m).2 (unit_mask m).symm
  have distinct : Function.Injective (fixedCiphertext A d a) := by
    intro m₁ m₂ same
    exact ((ciphertext_fiber A d a positive orthogonal m₂ unitKey m₁).1
      ((sectionBytes m₁).trans same)).trans (unit_mask m₂)
  have rangeEq : Set.range (fun p : Bits cols × Bits cols => ciphertext A d a p.1 p.2) =
      Set.range (fixedCiphertext A d a) := by
    ext bytes
    constructor
    · rintro ⟨⟨k,m⟩,rfl⟩
      exact ⟨mask k m, (factor k m).symm⟩
    · rintro ⟨m,rfl⟩
      exact ⟨(unitKey,m), sectionBytes m⟩
  refine ⟨by simp [Bits], ?_, ?_⟩
  · rw [rangeEq, Set.ncard_range_of_injective distinct, Nat.card_eq_fintype_card]
    simp [Bits]
  · intro bytes inRange
    rw [rangeEq] at inRange
    obtain ⟨m,rfl⟩ := inRange
    let pairAt (k : Bits cols) := (k, mask k m)
    have graph : {p : Bits cols × Bits cols | ciphertext A d a p.1 p.2 = fixedCiphertext A d a m} =
        Set.range pairAt := by
      ext p
      rcases p with ⟨k,msg⟩
      constructor
      · intro compatible
        have hm := (ciphertext_fiber A d a positive orthogonal m k msg).1 compatible
        exact ⟨k, Prod.ext rfl hm.symm⟩
      · rintro ⟨k',h⟩
        rw [← h]
        exact (ciphertext_fiber A d a positive orthogonal m k' _).2 rfl
    have key_recovers : Function.Injective pairAt := fun _ _ h => congrArg Prod.fst h
    rw [graph, Set.ncard_range_of_injective key_recovers, Nat.card_eq_fintype_card]
    simp [Bits]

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
  classical
  let answers := fun k => solve (signedColumns A k) (fixedTarget A d a masked)
  have count : viewCount (fun _ : Bits cols => answers) = 1 := by
    unfold viewCount
    apply Finset.card_eq_one.mpr
    refine ⟨answers, ?_⟩
    ext v
    simp [eq_comm]
  refine ⟨fun key => one_cvp_query_recovers A d a positive orthogonal masked key solve minimizes, ?_⟩
  simpa only [count, Nat.cast_one] using
    sharp_disclosure_probability A d a positive orthogonal masked (fun _ => answers)

end HomotopicalEncryption.Palomar.PaperOne.FiniteEntry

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
  exact HCP.CoupledCVPDecision.subsetSum_iff_parityDecision weight target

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

private def visited {n : ℕ} (oracle : Bytes → Digest) : Strategy n → List Bytes
  | .guess _ => []
  | .query b next => b :: visited oracle (next (oracle b))

private theorem visited_length {n q : ℕ} (p : Strategy n) (h : within q p)
    (oracle : Bytes → Digest) : (visited oracle p).length ≤ q := by
  induction p generalizing q with
  | guess => simp [visited]
  | query b next ih =>
    cases q with
    | zero => contradiction
    | succ q => simpa [visited] using Nat.succ_le_succ (ih _ (h (oracle b)))

private theorem run_congr {n : ℕ} (p : Strategy n) (f g : Bytes → Digest)
    (h : ∀ b ∈ visited f p, g b = f b) : run g p = run f p := by
  induction p with
  | guess => rfl
  | query b next ih =>
    have hb : g b = f b := h b (by simp [visited])
    simp only [run, hb]
    exact ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem mean_const {α : Type} [Fintype α] [Nonempty α] (x : ℚ) :
    mean (fun _ : α => x) = x := by
  have h : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, h]

private theorem mean_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.sum_div, Finset.sum_comm (s := Finset.univ (α := α))
    (t := Finset.univ (α := β))]
  ring

private theorem mean_pair {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    mean (fun p : α × β => f p.1 p.2) = mean (fun x => mean (f x)) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

private theorem mean_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℚ) :
    mean (fun p : α × β => f p.1) = mean f := by
  rw [mean_pair (fun x (_ : β) => f x)]
  simp only [mean_const]

private theorem mean_equiv {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℚ) :
    mean (fun x => f (e x)) = mean f := by
  simp only [mean, Equiv.sum_comp]

private def swapAt {I : Type} [DecidableEq I] (s : I) :
    ((I → Digest) × Digest) ≃ ((I → Digest) × Digest) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 s p.2, p.1 s)) (by
    rintro ⟨t,r⟩
    simp [Function.update_idem, Function.update_eq_self])

private theorem compatible_injective {n : ℕ} (masked : Bits n) :
    Function.Injective (fun k => compatible k masked) := by
  intro k l h
  funext i
  have h' := congrFun h i
  cases hk : k i <;> cases hl : l i <;> cases hm : masked i <;>
    simp_all [compatible]

private theorem hitting_count {ι : Type} [Fintype ι] (opening : ι → Bytes)
    (inj : Function.Injective opening) (inputs : List Bytes) :
    (∑ s : ι, (if opening s ∈ inputs then 1 else 0 : ℚ)) ≤ inputs.length := by
  classical
  let hits := Finset.univ.filter fun s => opening s ∈ inputs
  have subset : hits.image opening ⊆ inputs.toFinset := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    simpa [hits] using (Finset.mem_filter.mp hs).2
  have hc : hits.card ≤ inputs.length := by
    rw [← Finset.card_image_of_injective hits inj]
    exact (Finset.card_le_card subset).trans (List.toFinset_card_le inputs)
  simpa [hits, Finset.sum_boole] using (show (hits.card : ℚ) ≤ inputs.length by exact_mod_cast hc)

private theorem guessing_count {n : ℕ} (masked guess : Bits n) :
    (∑ k : Bits n, (if guess = compatible k masked then 1 else 0 : ℚ)) = 1 := by
  classical
  let k0 := compatible guess masked
  have cancel : compatible k0 masked = guess := by
    funext i
    cases h : guess i <;> cases h' : masked i <;> simp [k0, compatible, h, h']
  have iff_eq (k : Bits n) : guess = compatible k masked ↔ k = k0 := by
    rw [← cancel, (compatible_injective masked).eq_iff, eq_comm]
  simp [iff_eq]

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
  classical
  let F (k : Bits n) (s : Seed) (p : (bank → Digest) × Digest) : ℚ :=
    if run (shared bank outside (Function.update p.1 (opening k s) p.2))
        (release decode credential ciphertext p.2) = compatible k masked then 1 else 0
  have permute (k : Bits n) (s : Seed) :
      mean (fun table : bank → Digest =>
        if run (shared bank outside table)
            (release decode credential ciphertext (table (opening k s))) = compatible k masked
          then 1 else 0) = mean (F k s) := by
    rw [← mean_equiv (swapAt (opening k s)) (F k s)]
    have reduce (p : (bank → Digest) × Digest) :
      F k s (swapAt (opening k s) p) =
          (if run (shared bank outside p.1)
            (release decode credential ciphertext (p.1 (opening k s))) = compatible k masked
            then 1 else 0) := by
      simp [F, swapAt, Function.Involutive.toPerm, Function.update_idem, Function.update_eq_self]
    simp_rw [reduce]
    exact (mean_fst (β := Digest) (fun table : bank → Digest =>
      if run (shared bank outside table)
          (release decode credential ciphertext (table (opening k s))) = compatible k masked
        then 1 else 0)).symm
  simp_rw [permute, mean_swap (F _)]
  rw [mean_swap]
  apply le_trans _ (le_of_eq (mean_const (α := (bank → Digest) × Digest)
    (1 / (2 : ℚ)^n + (q + 2 : ℚ) / (256 : ℚ)^32)))
  unfold mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro p _
  let ref := shared bank outside p.1
  let program := release decode credential ciphertext p.2
  let inputs := visited ref program
  have len : inputs.length ≤ q + 2 :=
    visited_length (q := q + 2) program (fun cr ct => bounded cr p.2 ct ciphertext) ref
  have row (k : Bits n) : (∑ s : Seed, F k s p) ≤
      (Fintype.card Seed : ℚ) * (if run ref program = compatible k masked then 1 else 0) +
        (q + 2 : ℚ) := by
    have hk : Function.Injective (fun s => (opening k s : Bytes)) :=
      Subtype.val_injective.comp (nonceInjective k)
    have point (s : Seed) : F k s p ≤
        (if run ref program = compatible k masked then 1 else 0 : ℚ) +
        (if (opening k s : Bytes) ∈ inputs then 1 else 0 : ℚ) := by
      by_cases hit : (opening k s : Bytes) ∈ inputs
      · simp only [ite_eq_left hit]
        unfold F
        split <;> split <;> norm_num
      · have eq : run (shared bank outside (Function.update p.1 (opening k s) p.2)) program =
            run ref program := by
          apply run_congr
          intro b hb
          have ne : b ≠ (opening k s : Bytes) := fun h => hit (h ▸ hb)
          by_cases member : b ∈ bank
          · simp only [shared, ref, dite_eq_left member]
            exact Function.update_of_ne (fun eq => ne (congrArg Subtype.val eq)) _ _
          · simp [ref, shared, member]
        simp only [ite_eq_right hit, add_zero]
        exact le_of_eq (congrArg (fun m => if m = compatible k masked then 1 else 0) eq)
    have hcount := hitting_count (fun s => (opening k s : Bytes)) hk inputs
    calc
      _ ≤ _ := Finset.sum_le_sum fun s _ => point s
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (le_of_eq (by simp [nsmul_eq_mul]))
        (hcount.trans (by exact_mod_cast len))
  have seedPos : (0 : ℚ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos
  have keyPos : (0 : ℚ) < Fintype.card (Bits n) := by exact_mod_cast Fintype.card_pos
  have summed := Finset.sum_le_sum (s := Finset.univ) fun k _ => row k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, guessing_count, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summed
  simp only [← Finset.sum_div]
  apply (div_le_iff₀ keyPos).mpr
  apply (div_le_iff₀ seedPos).mpr
  calc
    _ ≤ _ := summed
    _ = _ := by
      simp only [Seed, Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp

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

open Protocol.Storage Protocol.Transfer.PathSignature

private theorem matrixPacket_eq (B : Matrix (Fin rows) (Fin cols) ℤ) :
    matrixPacket B = CoupledCodec.encode (CoupledCodec.ofMatrix B) := by
  unfold matrixPacket
  simp only [FiniteEntry.wireNat_eq, FiniteEntry.wireEntries_eq]
  rfl

private theorem fixed32_eq (v : Digest) (tail : Bytes) :
    fixed32 v tail = Protocol.Ephemeral.ScopeCodec.encodeFixed (OperatorCommitment.nonceOfSeed v) tail :=
  FiniteEntry.frame_eq _ _

private theorem opening_eq (A : Matrix (Fin rows) (Fin cols) ℤ) (k : Bits cols) (s : Seed) :
    opening A k s = OperatorCommitment.encode
      (CoupledCodec.ofMatrix (NativeSignSampler.presentation A k), OperatorCommitment.nonceOfSeed s) := by
  unfold opening
  rw [FiniteEntry.frame_eq, matrixPacket_eq, fixed32_eq]
  rfl

private theorem credential_eq (base : NativeRelation.Witness rows cols) :
    credential base.source base.salt = NativeRelation.credentialBytes base := by
  unfold credential
  rw [FiniteEntry.frame_eq, matrixPacket_eq]
  rfl

private theorem view_eq (cr root ct : Digest) (bytes : Bytes) :
    (instanceBytes cr root ct, bytes) = NativeCommittedRandomOracle.namedView
      (OperatorCommitment.nonceOfSeed cr) (OperatorCommitment.nonceOfSeed root)
      (OperatorCommitment.nonceOfSeed ct) bytes := by
  unfold instanceBytes
  rw [fixed32_eq, fixed32_eq, fixed32_eq]
  rfl

private def maskPerm (key : Bits cols) : Bits cols ≃ Bits cols where
  toFun := FiniteEntry.mask key
  invFun := FiniteEntry.mask key
  left_inv x := by funext i; cases h : key i <;> cases g : x i <;> simp [FiniteEntry.mask, h, g]
  right_inv x := by funext i; cases h : key i <;> cases g : x i <;> simp [FiniteEntry.mask, h, g]

/-- Full-message recovery in the one-use canonical V2 experiment, averaging over independent
uniform keys, messages, private 32-byte nonces and shared random-oracle entries. -/
theorem canonical_recovery_le {q : ℕ} (A source : Matrix (Fin rows) (Fin cols) ℤ)
    (d a : ℤ) (positive : 0 < d)
    (orthogonal : A.transpose * A = d • (1 : Matrix (Fin cols) (Fin cols) ℤ))
    (salt : Bytes) (decode : Bytes × Bytes → Strategy cols) (bounded : ∀ v, within q (decode v)) :
    mean (fun key => mean (fun message => mean (fun nonce => mean (fun table =>
      outcome A source d a salt decode key message nonce table)))) ≤
      1 / (2 : ℚ)^cols + (q + 2 : ℚ) / (256 : ℚ)^32 := by
  let S := bank A source d a salt decode
  have contained (k : Bits cols) (s : Seed) : opening A k s ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k,s), Finset.mem_univ _, rfl⟩)
  let atOpening (k : Bits cols) (s : Seed) : S := ⟨opening A k s, contained k s⟩
  have inj (k : Bits cols) : Function.Injective (atOpening k) := by
    intro s t eq
    have bytes := congrArg Subtype.val eq
    change opening A k s = opening A k t at bytes
    rw [opening_eq, opening_eq] at bytes
    exact OperatorCommitment.nonceOfSeed_injective
      (congrArg Prod.snd (OperatorCommitment.encode_injective bytes))
  let score (k m : Bits cols) := mean (fun nonce => mean (fun table =>
    outcome A source d a salt decode k m nonce table))
  let upper := 1 / (2 : ℚ)^cols + (q + 2 : ℚ) / (256 : ℚ)^32
  have fiber (masked : Bits cols) : mean (fun k => score k (FiniteEntry.mask k masked)) ≤ upper := by
    have same (k : Bits cols) : FiniteEntry.ciphertext A d a k (FiniteEntry.mask k masked) =
        FiniteEntry.fixedCiphertext A d a masked :=
      (FiniteEntry.ciphertext_fiber A d a positive orthogonal masked _ _).mpr rfl
    have root (k : Bits cols) (s : Seed) (t : S → Digest) :
        shared S (fun _ _ => 0) t (opening A k s) = t (atOpening k s) := by
      simp [shared, atOpening, contained]
    have bound := shared_table_recovery_le S atOpening inj (fun _ _ => 0) masked
      (credential source salt) (FiniteEntry.fixedCiphertext A d a masked)
      (fun cr op ct raw => decode (instanceBytes cr op ct,raw)) (fun _ _ _ _ => bounded _)
    have targets (k : Bits cols) : FiniteEntry.mask k masked = compatible k masked := by
      funext i
      rfl
    simp only [score, outcome, same, root, publicRelease, upper, S]
    simp_rw [targets]
    exact bound
  have reorder (k : Bits cols) : mean (score k) =
      mean (fun masked => score k (FiniteEntry.mask k masked)) := by
    unfold mean
    rw [← Equiv.sum_comp (maskPerm k) (score k)]
    rfl
  change mean (fun k => mean (score k)) ≤ upper
  simp_rw [reorder]
  rw [OracleEntry.mean_swap]
  calc
    _ ≤ mean (fun _ : Bits cols => upper) := by
      unfold mean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun mask _ => fiber mask) (by positivity)
    _ = upper := OracleEntry.mean_const _

end HomotopicalEncryption.Palomar.PaperOne.WireEntry
