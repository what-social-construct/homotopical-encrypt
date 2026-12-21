module

public import Axioms.OracleModality

@[expose] public section

/-
  Oracle gate.

  Paper correspondence:
  - Paper 2: oracle/Heyting judgments and their consumption as protocol
    evidence.
  - This gate facade is outside Paper 1's selected semantic fragment.

  This file exposes the Heyting/tri-valued consensus classification layer under
  the `Gates` namespace. The detailed semantics remain in
  `Axioms.OracleModality`.
-/

namespace HomotopicalEncryption
namespace Gates

/-- Oracle spectral classification result. -/
abbrev SpectralJudgment := HomotopicalEncryption.Axioms.SpectralJudgment

/-- Consensus action induced by an oracle judgment. -/
abbrev ConsensusAction := HomotopicalEncryption.Axioms.ConsensusAction

/-- Canonical judgment-to-action map. -/
abbrev judgmentToAction :=
  HomotopicalEncryption.Axioms.judgmentToAction

/-- Oracle answer object used by the modality layer. -/
abbrev OracleAnswer := HomotopicalEncryption.Axioms.OracleAnswer

/-- Oracle eta-2 node gate interface. -/
abbrev OracleEta2 := HomotopicalEncryption.Axioms.OracleEta2

/-- Canonical executable admissibility predicate used for eta-2 wiring. -/
abbrev CanonicalConsensusAdmissible :=
  HomotopicalEncryption.Axioms.CanonicalConsensusAdmissible

/-- Canonical eta-2 gate with stability for checked commitments. -/
abbrev canonicalEta2 :=
  HomotopicalEncryption.Axioms.canonicalEta2

end Gates
end HomotopicalEncryption

/-! Regression cases for checked answers, rotation and the gate projection. -/

namespace HomotopicalEncryption.Axioms.OracleRegression

private noncomputable def query (vertex : ℕ) (key : UInt8) : OracleQuery where
  vertex_id := vertex
  eigenvalues := []
  spectral_gap := SpectralV1.gap 100
  betti := (1, 0, 0)
  id_commit := fun _ => key
  topology_hash := fun _ => 7

/-- An exact endpoint admits the canonical answer only, even though the
    alternative differs in just the judgment. -/
example : OraclePredicate (query 3 1) (canonicalAnswer (query 3 1)) ∧
    ¬ OraclePredicate (query 3 1)
      { canonicalAnswer (query 3 1) with spectral_judgment := .Boundary } := by
  refine ⟨canonicalAnswer_checked _, fun h => ?_⟩
  have impossible := (h.verify_iff (ticks := 100) rfl .Valid).mp (by decide)
  exact (by decide : Heyting3.Valid ≠ .Undetermined) impossible

private def registry : OracleRegistry
  | 7, 3 => some (fun _ => 1)
  | 8, 3 => some (fun _ => 2)
  | _, _ => none

example : registry.Checked 7 (query 3 1) (canonicalAnswer (query 3 1)) ∧
    registry.Checked 8 (query 3 2) (canonicalAnswer (query 3 2)) ∧
    ¬ registry.Checked 8 (query 3 1) (canonicalAnswer (query 3 1)) := by
  refine ⟨⟨rfl, canonicalAnswer_checked _⟩, ⟨rfl, canonicalAnswer_checked _⟩, ?_⟩
  apply OracleRegistry.rotated_rejects_old (newKey := fun _ => 2) rfl
  exact fun h => (by decide : (2 : UInt8) ≠ 1) (congrFun h 0)

/-- Matching vertex, topology and Betti numbers cannot replace a pinned identity. -/
example : ¬ OraclePredicate (query 3 1) (canonicalAnswer (query 3 2)) :=
  fun h => (by decide : (2 : UInt8) ≠ 1) (congrFun h.2.2.1 0)

/-- Matching gate observations cannot authorize substituting another vertex. -/
example : (canonicalAnswer (query 3 1)).gateView = (canonicalAnswer (query 4 1)).gateView ∧
    ¬ ∃ a, OraclePredicate (query 3 1) a ∧ OraclePredicate (query 4 1) a := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, h₃, h₄⟩
  exact (by decide : (3 : ℕ) ≠ 4) (h₃.1.symm.trans h₄.1)

end HomotopicalEncryption.Axioms.OracleRegression
