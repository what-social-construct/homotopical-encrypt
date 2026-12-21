module

public import Protocol.Evidence.TransferCodec

@[expose] public section

/-! Round-independent owner authorization for the local Vertra V2 profile.
The parent, state, epoch and committee are explicit anchors. Replacing a proposer
may change round and phase at that parent. Ballots and evidence keep both fields. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Transfer.Signing.StableValue

open Evidence.TransferTranscript
open Evidence.TransferCodec (Bytes encodeIntent encodeMetadata parseIntent parseMetadata)
open Ephemeral.ScopeCodec (encodeFixed parseFixed)

/-- Zero placeholders in the existing canonical intent layout. The other draft
fields, including the before and after state roots, stay in the signing input. -/
def anchoredIntent (intent : Intent Bytes) : Intent Bytes :=
  { intent with draft := { intent.draft with round := 0, phase := 0 } }

/-- Hashes have fixed 32-byte encodings. The remaining fields reuse the
round-trip codecs for metadata and intent, in a separate owner-signing domain. -/
def message (chainId sourceHistory ciphertextDigest : TCB.Hash32) (metadata : ProofMetadata)
    (intent : Intent Bytes) : Bytes :=
  "VERTRA_OWNER_VALUE_V2".toUTF8.data.toList ++
    encodeFixed chainId (encodeFixed sourceHistory (encodeFixed ciphertextDigest
      (encodeMetadata metadata (encodeIntent (anchoredIntent intent) []))))

theorem message_changeRound (chainId sourceHistory ciphertextDigest : TCB.Hash32)
    (metadata : ProofMetadata) (intent : Intent Bytes) (round phase : ℕ) :
    message chainId sourceHistory ciphertextDigest metadata
      { intent with draft := { intent.draft with round, phase } } =
      message chainId sourceHistory ciphertextDigest metadata intent := rfl

/-- Recovery of the exact preimage fields uses canonical encoding alone.
Interpreting a digest as its underlying object additionally uses collision resistance. -/
theorem message_eq_iff (chain otherChain history otherHistory ciphertext otherCiphertext : TCB.Hash32)
    (metadata otherMetadata : ProofMetadata) (intent otherIntent : Intent Bytes) :
    message chain history ciphertext metadata intent =
      message otherChain otherHistory otherCiphertext otherMetadata otherIntent ↔
      chain = otherChain ∧ history = otherHistory ∧ ciphertext = otherCiphertext ∧ metadata = otherMetadata ∧
        anchoredIntent intent = anchoredIntent otherIntent := by
  constructor
  · intro h
    unfold message at h
    have hc := congrArg (parseFixed 32) (List.append_cancel_left h)
    simp only [Ephemeral.ScopeCodec.parseFixed_encodeFixed, Option.some.injEq, Prod.mk.injEq] at hc
    have hh := congrArg (parseFixed 32) hc.2
    simp only [Ephemeral.ScopeCodec.parseFixed_encodeFixed, Option.some.injEq, Prod.mk.injEq] at hh
    have hd := congrArg (parseFixed 32) hh.2
    simp only [Ephemeral.ScopeCodec.parseFixed_encodeFixed, Option.some.injEq, Prod.mk.injEq] at hd
    have hm := congrArg parseMetadata hd.2
    simp only [Evidence.TransferCodec.parseMetadata_encodeMetadata, Option.some.injEq, Prod.mk.injEq] at hm
    have hi := congrArg parseIntent hm.2
    simp only [Evidence.TransferCodec.parseIntent_encodeIntent, Option.some.injEq, Prod.mk.injEq,
      and_true] at hi
    exact ⟨hc.1, hh.1, hd.1, hm.1, hi⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hi⟩
    simp only [message, hi]

/-- A ballot still distinguishes different rounds, even for the same owner value. -/
theorem ballot_ne_of_round_ne (left right : Consensus.VoteTarget)
    (different : left.proposal.round ≠ right.proposal.round) :
    Evidence.TransferCodec.encodeVoteTarget left ≠ Evidence.TransferCodec.encodeVoteTarget right :=
  fun same => different (congrArg (fun t : Consensus.VoteTarget => t.proposal.round)
    (Evidence.TransferCodec.encodeVoteTarget_injective same))

end HomotopicalEncryption.Protocol.Transfer.Signing.StableValue
