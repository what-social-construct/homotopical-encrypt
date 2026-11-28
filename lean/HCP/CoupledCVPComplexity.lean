module

public import HCP.CoupledCVPSubsetEncoding
public import HCP.CoupledCVPWordVerifier
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

@[expose] public section

/-!
# Complexity of the encoded parity-target decision language

Both decision languages use binary strings, including malformed inputs.
The certificate verifier reads a self-delimiting instance followed by the
certificate bits. The class-level result composes polynomial-time single-tape
machines. It takes the source language's hardness and machines implementing the
concrete reduction and verifier as hypotheses.
-/

namespace HomotopicalEncryption.HCP.CoupledCVPComplexity

open CoupledCVPSubsetEncoding
open Cslib.Turing.SingleTapeTM

/-- One self-delimiting instance field, followed by an unrestricted binary witness. -/
def pair (input certificate : Bits) : Bits := field input ++ certificate

@[simp] theorem pair_length (input certificate : Bits) :
    (pair input certificate).length = 2 * input.length + 1 + certificate.length := by
  simp [pair]

/-- Decode the signed integer fields and run the proved fixed-width program.
The coefficient width and the arithmetic width depend only on the instance. -/
def verifyDense (d : Dense) (certificate : Bits) : Bool :=
  let B := fun i j => signedValue (d.matrix i j)
  let y := fun i => signedValue (d.target i)
  let S := value d.threshold
  let w := CoupledCVPCertificate.wordWidth S
  let L := CoupledCVPSize.denseSize B y S
  certificate.length == d.cols * w &&
    decide ((CoupledCVPWordVerifier.evaluate (10 * (L + 1) + 2) B y
      (CoupledCVPCertificate.coefficients w d.cols certificate)).value.toInt ≤ (S : ℤ))

theorem verifyDense_iff (d : Dense) (certificate : Bits) :
    verifyDense d certificate = true ↔ CoupledCVPCertificate.verify
      (fun i j => signedValue (d.matrix i j)) (fun i => signedValue (d.target i))
      (value d.threshold) certificate = true := by
  have h := CoupledCVPWordVerifier.verify_iff_word (fun i j => signedValue (d.matrix i j))
    (fun i => signedValue (d.target i)) (value d.threshold) certificate
  simpa only [verifyDense, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h.symm

/-- Total single-input, single-output function for the binary verifier machine. -/
def parsedVerifier (word : Bits) : Bits :=
  match readField word with
  | none => [false]
  | some (input, certificate) =>
    match readDense input with
    | none => [false]
    | some d => [verifyDense d certificate]

/-- On every tape input, an accepting output identifies both parsed fields
and an accepted certificate for that exact dense instance. -/
theorem parsedVerifier_accepts_iff (word : Bits) :
    parsedVerifier word = [true] ↔ ∃ input certificate d,
      readField word = some (input, certificate) ∧ readDense input = some d ∧
      verifyDense d certificate = true := by
  cases first : readField word with
  | none => simp [parsedVerifier, first]
  | some p =>
    rcases p with ⟨input, certificate⟩
    cases second : readDense input <;> simp [parsedVerifier, first, second]

/-- Every string accepted on a paired input has quadratic length in the
instance's actual encoded length, including any padding in the signed fields. -/
theorem accepted_certificate_length {input certificate : Bits}
    (accepted : parsedVerifier (pair input certificate) = [true]) :
    certificate.length ≤ input.length * (input.length + 1) := by
  rcases (parsedVerifier_accepts_iff _).mp accepted with ⟨x, c, d, hpair, hd, hc⟩
  simp only [pair, readField_append, Option.some.injEq, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩
  have hlen := dense_data_size_le d
  rw [readDense_sound hd] at hlen
  exact CoupledCVPCertificate.accepted_length_le _ _ _ input.length (by omega) (by omega)
    ((verifyDense_iff d certificate).mp hc)

/-- Membership in the raw language, including malformed input strings, is
equivalent to acceptance of a quadratically bounded binary certificate. -/
theorem targetLanguage_iff_bounded_certificate (input : Bits) :
    targetLanguage input ↔ ∃ certificate : Bits,
      certificate.length ≤ input.length * (input.length + 1) ∧
      parsedVerifier (pair input certificate) = [true] := by
  constructor
  · rintro ⟨d, hd, yes⟩
    obtain ⟨certificate, hc⟩ := (CoupledCVPCertificate.parityDecision_iff_certificate ..).mp yes
    have accepted := (parsedVerifier_accepts_iff _).mpr
      ⟨input, certificate, d, readField_append .., hd, (verifyDense_iff ..).mpr hc⟩
    exact ⟨certificate, accepted_certificate_length accepted, accepted⟩
  · rintro ⟨certificate, _, accepted⟩
    rcases (parsedVerifier_accepts_iff _).mp accepted with ⟨x, c, d, hpair, hd, hc⟩
    simp only [pair, readField_append, Option.some.injEq, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    exact ⟨d, hd, (CoupledCVPCertificate.parityDecision_iff_certificate ..).mpr
      ⟨certificate, (verifyDense_iff ..).mp hc⟩⟩

abbrev BinaryLanguage := Bits → Prop

/-- Karp reducibility of binary languages by a polynomial-time single-tape machine. -/
def KarpReducible (A B : BinaryLanguage) : Prop :=
  ∃ f : Bits → Bits, Nonempty (PolyTimeComputable f) ∧ ∀ x, A x ↔ B (f x)

/-- Polynomial-time verification of polynomially bounded binary certificates. -/
def InNP (A : BinaryLanguage) : Prop :=
  ∃ (verifier : Bits → Bits) (bound : Polynomial ℕ), Nonempty (PolyTimeComputable verifier) ∧
    ∀ x, A x ↔ ∃ certificate : Bits, certificate.length ≤ bound.eval x.length ∧
      verifier (pair x certificate) = [true]

def NPHard (A : BinaryLanguage) : Prop := ∀ B, InNP B → KarpReducible B A

def NPComplete (A : BinaryLanguage) : Prop := InNP A ∧ NPHard A

theorem KarpReducible.trans {A B C : BinaryLanguage}
    (ab : KarpReducible A B) (bc : KarpReducible B C) : KarpReducible A C := by
  rcases ab with ⟨f, ⟨hf⟩, fab⟩
  rcases bc with ⟨g, ⟨hg⟩, gbc⟩
  exact ⟨g ∘ f, ⟨hf.comp hg⟩, fun x => (fab x).trans (gbc (f x))⟩

/-- Membership uses the parsed verifier and the certified input-length bound. -/
theorem target_inNP (verifierTM : PolyTimeComputable parsedVerifier) : InNP targetLanguage := by
  refine ⟨parsedVerifier, Polynomial.X * (Polynomial.X + 1), ⟨verifierTM⟩, fun x => ?_⟩
  simpa using targetLanguage_iff_bounded_certificate x

/-- Source hardness transfers along the implemented binary reduction, including
its behavior on malformed source strings. -/
theorem target_npHard (sourceHard : NPHard sourceLanguage)
    (reductionTM : PolyTimeComputable reduce) : NPHard targetLanguage := by
  intro B hB
  exact (sourceHard B hB).trans ⟨reduce, ⟨reductionTM⟩, sourceLanguage_iff_targetLanguage⟩

/-- The three external premises refer to the actual binary subset-sum language,
the concrete reduction on all strings, and the concrete parsed verifier. -/
theorem target_npComplete (sourceHard : NPHard sourceLanguage)
    (reductionTM : PolyTimeComputable reduce) (verifierTM : PolyTimeComputable parsedVerifier) :
    NPComplete targetLanguage :=
  ⟨target_inNP verifierTM, target_npHard sourceHard reductionTM⟩

end HomotopicalEncryption.HCP.CoupledCVPComplexity
