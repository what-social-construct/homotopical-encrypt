module

public import Protocol.Transfer.PathSignature.NativeCommitted
public import Protocol.Transfer.Signing

@[expose] public section

/-!
# Intent binding for the committed native relation

The [Gödel Squares descent criterion](https://github.com/what-social-construct/godel-squares/blob/2a55af9d15187c718b8df55dd03e87a820fed749/GodelSquares/Descent/Set.lean#L55-L61)
asks which decisions are constant on the fibers of an observation. Here the
observation forgets the owner signing message. The geometric decision descends
through it. The framed proof input retains the exact transfer subject that a
tagged proof backend needs to authenticate.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Transfer.PathSignature.NativeIntentBinding

open Evidence.TransferTranscript
open Storage.CoupledCodec (Bytes)

/-- For a fixed witness, V2 geometry depends only on the geometric instance. -/
theorem geometry_factorsThrough_instance (program : NativeCommitted.Program)
    (hash : Bytes → TCB.Hash32) (witnessBytes : Bytes) :
    (fun subject : NativeCommitted.Instance × Bytes =>
      NativeCommitted.relation program hash
        (Codec.encode (NativeCommitted.encodeInstance subject.1) subject.2) witnessBytes
    ).FactorsThrough Prod.fst := by
  intro left right same
  simp only [NativeCommitted.relation_canonical]
  rw [same]

/-- The canonical public input to the owner proof for a transfer. -/
def proofInput {Owner : Type} (codec : Evidence.TransferCheck.PacketCodec Owner)
    (publicInput : NativeCommitted.Instance) (metadata : ProofMetadata) (intent : Intent Owner) :
    Bytes :=
  Codec.encode (NativeCommitted.encodeInstance publicInput) (Signing.message codec metadata intent)

/-- Equality of the full proof input recovers the instance, metadata and intent. -/
theorem proofInput_eq_iff {Owner : Type} (codec : Evidence.TransferCheck.PacketCodec Owner)
    (left right : NativeCommitted.Instance) (m n : ProofMetadata) (i j : Intent Owner) :
    proofInput codec left m i = proofInput codec right n j ↔ left = right ∧ m = n ∧ i = j := by
  constructor
  · intro same
    have pair : (NativeCommitted.encodeInstance left, Signing.message codec m i) =
        (NativeCommitted.encodeInstance right, Signing.message codec n j) :=
      Codec.encode_injective same
    exact ⟨NativeCommitted.encodeInstance_injective (congrArg Prod.fst pair),
      (Signing.message_eq_iff codec m n i j).mp (congrArg Prod.snd pair)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A pair of distinct intents in one geometry fiber rules out recovering the
full owner-proof input from the geometric instance alone. -/
theorem proofInput_not_factorsThrough_instance {Owner : Type}
    (codec : Evidence.TransferCheck.PacketCodec Owner) (publicInput : NativeCommitted.Instance)
    (metadata : ProofMetadata) (left right : Intent Owner) (different : left ≠ right) :
    ¬ (fun subject : NativeCommitted.Instance × Intent Owner =>
      proofInput codec subject.1 metadata subject.2).FactorsThrough Prod.fst := by
  intro descends
  have same := @descends (publicInput, left) (publicInput, right) rfl
  exact different ((proofInput_eq_iff codec _ _ _ _ left right).mp same).2.2

/-- Every bounded honest witness passes the geometric check for two distinct
intents, even though the two public proof inputs differ. -/
theorem bounded_witness_distinct_intents {Owner : Type} (codec : Evidence.TransferCheck.PacketCodec Owner)
    (program : NativeCommitted.Program) (hash : Bytes → TCB.Hash32)
    (witness : NativeCommitted.Witness program.rows program.cols)
    (bounded : NativeRelation.Bounded program.profile witness.native)
    (metadata : ProofMetadata) (left right : Intent Owner) (different : left ≠ right) :
    let input := proofInput codec (NativeCommitted.instanceFor hash witness) metadata
    let accepts := fun bytes => NativeCommitted.relation program hash bytes (NativeCommitted.encodeWitness witness)
    accepts (input left) = true ∧ accepts (input right) = true ∧ input left ≠ input right := by
  dsimp only
  exact ⟨NativeCommitted.relation_encode program hash witness bounded _,
    NativeCommitted.relation_encode program hash witness bounded _,
    fun same => different ((proofInput_eq_iff codec _ _ _ _ left right).mp same).2.2⟩

end HomotopicalEncryption.Protocol.Transfer.PathSignature.NativeIntentBinding
