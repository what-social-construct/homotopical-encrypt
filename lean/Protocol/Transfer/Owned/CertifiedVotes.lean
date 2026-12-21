module

public import Axioms.SpectralV1
public import Protocol.Consensus.ValidatorRegistry
public import Protocol.Ledger.OwnedFiring
public import Protocol.Transfer.Anchored

@[expose] public section

/-!
# Certifying the successor of the checked packet

The quorum authenticates the proposal reconstructed from the decoded packet
and the judgment computed from a supplied observation. Signature verification
and the semantic runtime contract remain explicit premises.
-/

namespace HomotopicalEncryption.Protocol.Transfer.Owned

open Sheaf CellularSheaf
open Evidence.TransferCodec (Bytes encodeVoteTarget)
open Consensus.ValidatorRegistry

variable {Vertex Edge Face Asset Receipt : Type}
  [Fintype Vertex] [Fintype Edge] [Fintype Face] [DecidableEq Asset]
  {X : OrientedTwoComplex Vertex Edge Face} {F : CellularSheaf X}

/-- The candidate, firing and signed successor belong to one check. -/
theorem certified_of_votes (cfg : Config F Bytes Asset Receipt)
    (move : ResourceTransfer Bytes) (bytes : Bytes)
    (packet : Evidence.TransferTranscript.ProofPacket Bytes)
    (parsed : Executable.checkedPacket cfg move bytes = some packet)
    (runtime : TCB.RuntimeBoundary) (wf : runtime.WellFormed)
    (committee : Consensus.Committee ℕ) (votes : List Ballot)
    (verify : ℕ → Bytes → Bytes → Prop) (ticks : ℕ)
    (valid : Axioms.SpectralV1.judgment ticks = .Valid)
    (support : checkSupport committee
      ⟨cfg.hashes.proposal packet, Axioms.SpectralV1.judgment ticks⟩ votes = true)
    (authenticated : ∀ b ∈ votes, verify b.1 (encodeVoteTarget
      ⟨cfg.hashes.proposal packet, Axioms.SpectralV1.judgment ticks⟩) b.2) :
    ∃ checked : CheckedTransfer cfg move bytes,
      Executable.successor cfg move packet = checked.candidate.after ∧
      Ledger.OwnedFiring.Fires cfg.catalog move cfg.before checked.candidate.after ∧
      ∃ cert : Ledger.CertifiedTransition runtime cfg.policy (cfg.bindings checked.proof.packet)
          checked.candidate committee (authentication verify),
        cert.quorum.supporters = (votes.map Prod.fst).toFinset := by
  have ok := (Executable.checkedPacket_isSome_eq_check cfg move bytes).symm.trans
    (congrArg Option.isSome parsed)
  let checked := CheckedTransfer.ofCheck ok
  have same : packet = checked.proof.packet := Option.some.inj
    ((Executable.checkedPacket_decode cfg move bytes packet parsed).symm.trans checked.proof.decoded)
  have after : Executable.successor cfg move packet = checked.candidate.after :=
    Executable.successor_eq cfg move bytes packet parsed
  obtain ⟨quorum, target, signers⟩ :=
    certificate_of_checked committee _ votes verify support authenticated
  refine ⟨checked, after, ?_, checked.certified runtime wf quorum ?_ ?_, signers⟩
  · rw [← after]
    exact Ledger.OwnedFiring.of_checkedPacket parsed
  · rw [target]
    change cfg.hashes.proposal packet = checked.candidate.proposal
    rw [same]
    rfl
  · change quorum.target.judgment = .Valid
    rw [target]
    exact valid

end HomotopicalEncryption.Protocol.Transfer.Owned
