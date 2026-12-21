module

public import Protocol.Transfer.Owned.DemoFixture
public import Protocol.Transfer.PathSignature.NativeIntentBinding
public import Protocol.Transfer.PathSignature.NativeSignSampler
public import Protocol.Storage.Sha256
meta import Protocol.Transfer.Owned.DemoFixture
meta import Protocol.Transfer.PathSignature.NativeIntentBinding
meta import Protocol.Transfer.PathSignature.NativeSignSampler
meta import Protocol.Storage.Sha256

public import Protocol.Transfer.Signing.StableValue
meta import Protocol.Transfer.Signing.StableValue
public import Protocol.Storage.PublicStack.HistoryIndex
meta import Protocol.Storage.PublicStack.HistoryIndex
public import Axioms.SpectralV1
meta import Axioms.SpectralV1

public section

/-! Two development ciphertexts for the 1×1 committed native proof. The verifier
derives its signing input from the genesis registry, selected ciphertext, approved
verification key and ledger state. The fixture witness is only used to export a
prover input. The public payload has a separately checked zero opening. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Transfer.Owned.BoundedProof

open System (FilePath)
open Sheaf CellularSheaf Evidence.TransferTranscript
open Ephemeral.ScopeCodec (encodeFixed)
open Storage.CoupledCodec (encodeNat frame)

abbrev Bytes := List UInt8
abbrev NativeMatrix := Matrix (Fin 1) (Fin 1) ℤ

private def target : NativeMatrix := fun _ _ => 1
private abbrev F := HCPCoupledFamily.sheaf target

/-- A reproducible opening for this public development genesis. -/
private def genesisNonce (i : Fin 32) : UInt8 := UInt8.ofNat (32 + i.val)

inductive Sample where
  | native
  | wallet

private def witness (sample : Sample) : PathSignature.NativeCommitted.Witness 1 1 where
  native := {
    source := fun _ _ => -1
    target := target
    z := fun _ => 1
    a := 0
    u := fun _ => match sample with | .native => -1 | .wallet => 1
    salt := (List.range 32).map UInt8.ofNat }
  operatorNonce := genesisNonce

/-- Independently pinned public entries of the development genesis registry. -/
private def credential : TCB.Hash32 :=
  Storage.Sha256.toHash32 ⟨⟨#[88,123,69,199,236,215,196,254,178,118,41,106,54,46,158,38,
    9,40,78,45,49,149,71,235,191,234,55,233,172,65,182,7]⟩, rfl⟩

private def registeredSnapshot : ByteArray :=
  ⟨#[195,88,53,25,36,40,42,157,24,78,172,184,94,13,20,82,
    125,121,96,158,170,125,143,20,199,148,84,195,188,147,3,235]⟩

/-- The wallet fixture uses Paper 1's sampler with the public teaching bit and key both 1. -/
private def ciphertext : Sample → Bytes
  | .native => Storage.CoupledCiphertext.encode (rows := 1) (cols := 1) fun p =>
      match p.1 with
      | some (.inl _) => 2
      | _ => 0
  | .wallet => PathSignature.NativeSignSampler.ciphertextBytes target 1 0 (fun _ => true) (fun _ => true)

private def namedDigest (domain : String) (bytes : Bytes := []) : Storage.Sha256.DigestBytes :=
  Storage.Sha256.digestBytes (("VERTRA_TRANSFER_V1/" ++ domain).toUTF8.data.toList ++ 0 :: bytes)

/-- Compose through a value whose type is data. Each invocation computes the digest
once before returning a function that indexes the resulting 32 bytes. -/
@[noinline, nospecialize] private def throughValue {A B C : Type}
    (encode : A → B) (view : B → C) (input : A) : C := view (encode input)

private def named : String → TCB.Hash32 :=
  throughValue (fun domain => namedDigest domain) Storage.Sha256.toHash32


private def topologyDigest := namedDigest "topology"
private def topologyTag : Fin 16 → UInt8 :=
  fun i => Storage.Sha256.toHash32 topologyDigest ⟨i.val, by omega⟩

private def zeroPayload : Axioms.CochainCommitmentData where
  modulus := Axioms.canonicalCochainModulus
  n_edge_values := 3
  edge_values := [0, 0, 0]
  topology_hash := topologyTag

private def leafDigest (c : Axioms.CochainCommitmentData) : Storage.Sha256.DigestBytes :=
  namedDigest "payload" (Evidence.TransferCodec.encodePayload c [])

private def leaf : Axioms.CochainCommitmentData → TCB.Hash32 :=
  throughValue leafDigest Storage.Sha256.toHash32

private def snapshotDigest : Storage.Sha256.DigestBytes :=
  Storage.Sha256.digestBytes (Storage.OperatorCommitment.encode (Storage.CoupledCodec.ofMatrix target, genesisNonce))
private def snapshotRoot : TCB.Hash32 := Storage.Sha256.toHash32 snapshotDigest

private def checkGenesis : IO Unit := do
  unless snapshotDigest.val == registeredSnapshot do
    throw (IO.userError "The canonical development genesis differs from the registered snapshot.")

private def interpretation : CochainPayloadInterpretation F where
  snapshot := {
    schemaVersion := 2
    root := snapshotRoot
    topologyHash := topologyTag
    CanonicallyEncoded :=
      Storage.CoupledCodec.decode (Storage.CoupledCodec.encode (Storage.CoupledCodec.ofMatrix target)) =
        some (Storage.CoupledCodec.ofMatrix target)
    RootBindsCellularSheaf := ∃ nonce, Storage.OperatorCommitment.commit Storage.Sha256.digest
      (Storage.CoupledCodec.ofMatrix target) nonce = snapshotRoot }
  decode c := WithLp.toLp 2 fun p => (c.edge_values.getD (Storage.CoupledCiphertext.position p) 0 : ℝ)
  PayloadBindsSnapshot c := c = zeroPayload

private theorem zeroWellFormed : zeroPayload.WellFormed := by
  simp [Axioms.CochainCommitmentData.WellFormed, Axioms.CochainCommitmentData.SupportedModulus,
    Axioms.CochainCommitmentData.EdgeCountMatches, Axioms.CochainCommitmentData.NonemptyEdges,
    zeroPayload]

private theorem zeroBound : interpretation.BoundToSnapshot zeroPayload := by
  refine ⟨⟨Storage.CoupledCodec.decode_encode _, ⟨genesisNonce, rfl⟩⟩, ?_, rfl, rfl⟩
  change 3 = Fintype.card (Σ _ : Option (Fin 1 ⊕ Fin 1), Fin 1)
  simp [Fintype.card_sigma]

private def context : Storage.Context F where
  interpretation := interpretation
  artifact := ⟨zeroPayload, leaf zeroPayload, leaf zeroPayload = leaf zeroPayload⟩
  artifactWellFormed := ⟨zeroWellFormed, rfl⟩
  boundToSnapshot := zeroBound
  runId := named "genesis-run"
  parameterSet := named "1x1-bound1-salt32"

private theorem zeroAccepted : context.Accepted := by
  refine ⟨zeroWellFormed, zeroBound, 0, ?_⟩
  rw [map_zero]
  apply PiLp.ext
  intro p
  change (([0, 0, 0] : List ℤ).getD (Storage.CoupledCiphertext.position p) 0 : ℝ) = 0
  rcases p with ⟨_ | (c | r), i⟩
  · change ((0 : ℤ) : ℝ) = 0; norm_num
  · fin_cases c; change ((0 : ℤ) : ℝ) = 0; norm_num
  · fin_cases r; change ((0 : ℤ) : ℝ) = 0; norm_num

private def hashes : HashSuite Bytes where
  state := throughValue (fun s => Id.run do
    let live := s.marking.support.sort
    let marking := live.flatMap fun id => encodeNat id (encodeNat (s.marking id) [])
    let spent := s.spent.sort
    return namedDigest "state" (encodeNat live.length marking ++ encodeNat spent.length
      (spent.flatMap fun id => encodeNat id []) ++ encodeNat s.height (encodeNat s.epoch
      (encodeFixed s.snapshotRoot (encodeFixed s.topologyRoot (encodeFixed s.cochainRoot [])))))) Storage.Sha256.toHash32
  cochain := throughValue leafDigest Storage.Sha256.toHash32
  ciphertext := throughValue Storage.Sha256.digestBytes Storage.Sha256.toHash32
  cochainRoot := throughValue (fun leaves => namedDigest "cochain-root"
    (leaves.flatMap fun d => encodeFixed d [])) Storage.Sha256.toHash32
  manifest := throughValue (fun data => namedDigest "manifest" (Evidence.TransferCodec.encodeBase data.1
    (data.2.flatMap Demo.directoryBytes))) Storage.Sha256.toHash32
  intent := throughValue (fun i => namedDigest "intent" (Evidence.TransferCodec.encodeIntent i [])) Storage.Sha256.toHash32
  evidence := throughValue (fun p => namedDigest "evidence" (Evidence.TransferCodec.encode p)) Storage.Sha256.toHash32
  block := throughValue (fun b => namedDigest "block" (Evidence.TransferCodec.encodeDraft b.draft
    (encodeFixed b.evidenceRoot (encodeFixed b.intentDigest (encodeFixed b.manifestRoot []))))) Storage.Sha256.toHash32

private def profileMetadata (sample : Sample) (vk : Bytes) : ProofMetadata where
  schemaVersion := 2
  statementId := named "native-v2-owner-and-exact-zero-payload"
  policyId := named (match sample with
    | .native => "genesis-seven-unit-spend"
    | .wallet => "genesis-seven-unit-spend-unit-sign-width-one")
  proofSystemId := named "bounded-native-proof"
  verifierId := Storage.Sha256.toHash32 (Storage.Sha256.digestBytes vk)

private def genesis : Ledger.State ℕ ℕ :=
  { Demo.before with
    snapshotRoot := snapshotRoot
    tipHash := named "genesis"
    topologyRoot := named "topology"
    cochainRoot := named "genesis-cochain"
    evidenceRoot := named "genesis-evidence" }

/-- Output 1 pays Bob, output 2 pays Carol. Both independently pass the spend policy. -/
private def catalog : Ledger.OwnedResource.Catalog Bytes Unit :=
  { Demo.catalog with owner := fun id => if id = 0 then [1] else if id = 1 then [2] else [3] }

private def publicInstance (sample : Sample) : PathSignature.NativeCommitted.Instance :=
  ⟨credential, context.key.snapshotRoot, Storage.Sha256.toHash32 (Storage.Sha256.digestBytes (ciphertext sample))⟩

/-- Asset is Unit. Commit each eligible resource's ID, owner and amount in order. -/
private def fundingCatalog (ids : List ℕ) : Bytes :=
  ids.flatMap fun id =>
    encodeNat id (frame (catalog.owner id) (encodeNat (catalog.amount id) []))

/-- Both profiles bind the same funded genesis, policy, wallet instance and
verification key. The committee digest in the V2 owner intent binds the profile. -/
private def fundingProfile (domain : String) (policy : Bytes) (metadata : ProofMetadata) :
    Storage.Sha256.DigestBytes :=
  namedDigest domain
    (frame policy (encodeFixed genesis.tipHash (encodeFixed genesis.evidenceRoot
      (encodeFixed (hashes.state (StateContent.ofState genesis))
        (Evidence.TransferCodec.encodeMetadata metadata
          (PathSignature.NativeCommitted.encodeInstance (publicInstance .wallet) ++
            Axioms.SpectralV1.profile.toUTF8.data.toList))))))

def validatorProfile (vk : Bytes) : Storage.Sha256.DigestBytes :=
  fundingProfile "certified-wallet-0-to-1-seven-v1" (fundingCatalog [0, 1]) (profileMetadata .wallet vk)

/-- One unit-weight committee sees both competing spends of the same input. -/
def roundProfile (vk : Bytes) : Storage.Sha256.DigestBytes :=
  fundingProfile "two-phase-unit-wallet-0-to-1-or-2-seven-v1"
    (fundingCatalog [0, 1, 2]) (profileMetadata .wallet vk)

def fundingEpoch := genesis.epoch
def fundingView := context.publicView

private def emptyHistory : TCB.Hash32 :=
  Storage.Sha256.toHash32 (Storage.Sha256.digestBytes (Storage.PublicStack.HistoryIndex.encode []))

/-- The series shares the funded state, but has its own chain, policy and registry pin. -/
def seriesGenesis : Ledger.State ℕ ℕ := genesis

private def seriesChain := named "series-wallet-chain-v1"

/-- The three labels stand for Alice, Bob and Carol. Every positive odd ID
belongs to Bob, every positive even ID to Carol. All amounts are seven. -/
private def seriesOwner (id : ℕ) : UInt8 :=
  if id == 0 then 1 else if id % 2 == 1 then 2 else 3

private def seriesCatalog : Ledger.OwnedResource.Catalog Bytes Unit :=
  { Demo.catalog with owner := fun id => [seriesOwner id] }

/-- Public registrations, independent of the witness exporter. Each opens
the same teaching source with a different salt. None of the salts is secret. -/
private def seriesCredential (id : ℕ) : TCB.Hash32 :=
  match seriesOwner id with
  | 1 => credential
  | 2 => Storage.Sha256.toHash32 ⟨⟨#[52,118,32,76,120,242,61,36,132,18,138,103,133,58,244,202,
      126,185,234,91,28,37,167,22,103,201,125,127,121,117,249,164]⟩, rfl⟩
  | _ => Storage.Sha256.toHash32 ⟨⟨#[151,139,81,32,35,121,77,96,28,170,14,250,176,159,133,246,
      16,122,21,26,131,206,108,54,162,227,142,205,18,10,95,146]⟩, rfl⟩

private def seriesInstance (id : ℕ) : PathSignature.NativeCommitted.Instance :=
  { publicInstance .wallet with credential := seriesCredential id }

private def seriesWitness (id : ℕ) : PathSignature.NativeCommitted.Witness 1 1 :=
  let w := witness .wallet
  let start := match seriesOwner id with | 1 => 0 | 2 => 64 | _ => 96
  { w with native := { w.native with salt := (List.range 32).map fun n => UInt8.ofNat (start + n) } }

private def seriesMetadata (vk : Bytes) : ProofMetadata :=
  { profileMetadata .wallet vk with
    policyId := named "series-v1/one-live/seven/unit-sign-width-one/inner-0-0/h>=1:2h-1-or-2h/zero-odd-even" }

/-- The roster snapshot adds the four public keys, unit weights and epoch.
Representatives 0, 1 and 2 commit the three owner classes and their credentials. -/
def seriesProfile (vk : Bytes) : Storage.Sha256.DigestBytes :=
  let registry := [0, 1, 2].flatMap fun id =>
    encodeNat id (frame (seriesCatalog.owner id) (encodeNat (seriesCatalog.amount id)
      (encodeFixed (seriesCredential id) [])))
  fundingProfile "two-phase-four-unit-series-wallet-v1"
    (encodeFixed seriesChain (encodeFixed emptyHistory registry)) (seriesMetadata vk)

structure Round where
  committee : TCB.Hash32
  number : ℕ
  ticks : ℕ
  /-- A pinned observation profile carries the exact authenticated record
  inside the signed evidence and archive. Legacy ballots keep their codec. -/
  observation : Option Bytes

private def signingInput (sample : Sample) (metadata : ProofMetadata) (intent : Intent Bytes)
    (ballot : Option Round := none) : Bytes :=
  match ballot with
  | none => PathSignature.NativeIntentBinding.proofInput Demo.codec.operational (publicInstance sample) metadata intent
  | some _ =>
    let digest := Storage.Sha256.toHash32 (Storage.Sha256.digestBytes (ciphertext sample))
    PathSignature.Codec.encode (PathSignature.NativeCommitted.encodeInstance (publicInstance sample))
      (Signing.StableValue.message (named "certified-wallet-chain-v1") emptyHistory digest metadata intent)

private def opening : Bytes := Storage.CoupledCodec.encodeInt 0 []

/-- The legacy interface carries a proof-system descriptor, but this public exact-opening
check establishes its own soundness below without a ZK or simulation assumption. -/
private def payloadChecker (metaData : ProofMetadata) (expected : Bytes) :
    Evidence.TransferVerifier.PayloadVerifier interpretation Bytes metaData where
  proofSystem := Demo.payload.proofSystem
  proofSystem_wellFormed := Demo.payload.proofSystem_wellFormed
  verify intent bytes := decide (bytes = expected) &&
    decide (Evidence.TransferCodec.encodePayload intent.base.cochain [] =
      Evidence.TransferCodec.encodePayload zeroPayload [])
  sound ctx intent _ sameInterpretation baseEq ok := by
    have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    have h := congrArg Evidence.TransferCodec.parsePayload eq
    have payloadEq : intent.base.cochain = zeroPayload := by
      simpa only [Evidence.TransferCodec.parsePayload_encodePayload, Option.some.injEq,
        Prod.mk.injEq, and_true] using h
    have sameCochain : ctx.cochain = zeroPayload := (congrArg Storage.PublicPayloadView.cochain baseEq).symm.trans payloadEq
    unfold Storage.Context.Accepted
    rw [sameInterpretation, sameCochain]
    exact zeroAccepted

/-- The calibrated reading belongs to the validators' public evidence. Changing
it leaves the owner value stable and changes the packet, evidence and block. -/
private def calibratedOpening (ticks : ℕ) : Bytes :=
  opening ++ Axioms.SpectralV1.profile.toUTF8.data.toList ++ encodeNat ticks []

private def payloadBytes : Option Round → Bytes
  | none => opening
  | some b => match b.observation with
    | none => calibratedOpening b.ticks
    | some packet => opening ++ packet

/-- Extract the original record for the registered source verifier.
Parsing the opening alone gives no authority to use the reading. -/
def observation? (bytes : Bytes) : Option Bytes := do
  guard (bytes.take opening.length == opening)
  return bytes.drop opening.length

def reading? (bytes : Bytes) : Option ℕ := do
  let (ticks, []) ← Storage.CoupledCodec.parseNat
    (bytes.drop (opening.length + Axioms.SpectralV1.profile.utf8ByteSize)) | none
  guard (bytes == calibratedOpening ticks)
  return ticks

/-- Evidence is installed only after the external verifier succeeds on these exact bytes. -/
private def configFor (sample : Sample) (metadata : ProofMetadata) (state : Ledger.State ℕ ℕ)
    (resources : Ledger.OwnedResource.Catalog Bytes Unit) (sender : Bytes)
    (signing : Intent Bytes → Bytes) (verified : Option (Bytes × Bytes))
    (ballot : Option Round) : Config F Bytes Unit Unit where
  catalog := resources
  context := context
  ciphertext := ciphertext sample
  before := state
  hashes := hashes
  metadata := metadata
  authorization := {
    Authorized owner _ := owner = sender
    verify owner intent signature := decide (owner = sender) &&
      decide (verified = some (signing intent, signature))
    sound _ _ _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 }
  payload := payloadChecker metadata (payloadBytes ballot)
  codec := Demo.codec
  topologyBinds _ _ := True
  topologyBound := trivial
  persisted _ _ _ _ := True
  committeeDigest := (ballot.map Round.committee).getD (named "development-committee")
  round := (ballot.map Round.number).getD 0
  phase := 0

private def config (sample : Sample) (vk : Bytes) (state : Ledger.State ℕ ℕ) (verified : Option (Bytes × Bytes))
    (ballot : Option Round := none) : Config F Bytes Unit Unit :=
  let metadata := profileMetadata sample vk
  configFor sample metadata state catalog (catalog.owner 0)
    (fun intent => signingInput sample metadata intent ballot) verified ballot

private def payment (output : ℕ) : ResourceTransfer Bytes := ⟨0, output, catalog.owner 0⟩

private def inputs (sample : Sample) (vk : Bytes) (output : ℕ) (ballot : Option Round := none) : Intent Bytes × Bytes := Id.run do
  let base := config sample vk genesis none ballot
  let intent := Executable.intentFor base (payment output)
  return (intent, signingInput sample base.metadata intent ballot)

private def write (file : FilePath) (bytes : Bytes) := IO.FS.writeBinFile file ⟨bytes.toArray⟩

private def writeProverInput (dir : FilePath) (sample : Sample)
    (w : PathSignature.NativeCommitted.Witness 1 1) (registered : PathSignature.NativeCommitted.Instance)
    (signing : Bytes) : IO Unit := do
  let hash := throughValue Storage.Sha256.digestBytes Storage.Sha256.toHash32
  let expected := PathSignature.NativeCommitted.instanceFor hash w
  unless PathSignature.NativeCommitted.encodeInstance expected ==
      PathSignature.NativeCommitted.encodeInstance registered &&
      PathSignature.NativeCommitted.check 1 1 ⟨1, 32⟩ hash expected (PathSignature.NativeCommitted.encodeWitness w) do
    throw (IO.userError "Native V2 witness disagrees with the registered credential, snapshot or ciphertext.")
  IO.FS.createDir dir
  write (dir / "witness.bin") (PathSignature.NativeCommitted.encodeWitness w)
  write (dir / "instance.bin") (PathSignature.NativeCommitted.encodeInstance registered)
  write (dir / "public.bin") signing
  write (dir / "ciphertext.bin") (ciphertext sample)

private def exportInput (vk : Bytes) (dir : FilePath) (output : ℕ) (sample : Sample)
    (ballot : Option Round) : IO Unit := do
  checkGenesis
  unless Executable.precheck (config sample vk genesis none ballot) (payment output) do
    throw (IO.userError "Transfer fails the genesis ownership, freshness or value checks.")
  writeProverInput dir sample (witness sample) (publicInstance sample) (inputs sample vk output ballot).2

def prepare (vk : Bytes) (dir : FilePath) (output : ℕ) (sample : Sample := .native) : IO Unit :=
  exportInput vk dir output sample none

def prepareCertified (vk : Bytes) (dir : FilePath) (committee : TCB.Hash32) : IO Unit :=
  exportInput vk dir 1 .wallet (some ⟨committee, 0, 0, none⟩)

private def requireRoundOutput (output : ℕ) : IO Unit := do
  unless output == 1 || output == 2 do
    throw (IO.userError "Expected a funded round recipient, output 1 or 2.")

def prepareRound (vk : Bytes) (dir : FilePath) (committee : TCB.Hash32) (output : ℕ) : IO Unit := do
  requireRoundOutput output
  exportInput vk dir output .wallet (some ⟨committee, 0, 0, none⟩)

/-- At height zero only 0 is eligible. At positive h the eligible IDs are
2h-1 and 2h. The unused ID of an earlier pair cannot be selected later. -/
private def seriesAtHeight (id h : ℕ) : Bool := id == 2 * h || id + 1 == 2 * h

private structure SeriesRequest where
  transfer : ResourceTransfer Bytes
  intent : Intent Bytes
  signing : Bytes
  build : Option (Bytes × Bytes) → Config F Bytes Unit Unit

/-- Storage must authenticate the prior index and replay its state. These
checks enforce the local shape of the frontier and bind both anchors to the
proof, but cannot reconstruct a nonempty history from its digest alone. -/
private def seriesRequest (vk : Bytes) (prior : TCB.Hash32) (state : Ledger.State ℕ ℕ)
    (input output : ℕ) (round : Round) : IO SeriesRequest := do
  checkGenesis
  let spent := state.spent.sort
  unless round.number == 0 && state.epoch == genesis.epoch &&
      List.ofFn state.topologyRoot == List.ofFn genesis.topologyRoot &&
      state.marking.support.sort == [input] && seriesAtHeight input state.height &&
      spent.length == state.height && spent.zipIdx.all (fun p => seriesAtHeight p.1 p.2) &&
      seriesAtHeight output (state.height + 1) do
    throw (IO.userError "Invalid series height, live input, spent prefix or fresh output.")
  let sender := seriesCatalog.owner input
  let transfer : ResourceTransfer Bytes := ⟨input, output, sender⟩
  let metadata := seriesMetadata vk
  let publicInput := seriesInstance input
  let signing := fun intent => PathSignature.Codec.encode
    (PathSignature.NativeCommitted.encodeInstance publicInput)
    (Signing.StableValue.message seriesChain prior publicInput.ciphertextDigest metadata intent)
  let build := fun verified => configFor .wallet metadata state seriesCatalog sender signing verified (some round)
  let cfg := build none
  if state.height == 0 then
    unless List.ofFn prior == List.ofFn emptyHistory &&
        List.ofFn state.tipHash == List.ofFn genesis.tipHash &&
        List.ofFn state.evidenceRoot == List.ofFn genesis.evidenceRoot &&
        List.ofFn state.cochainRoot == List.ofFn genesis.cochainRoot do
      throw (IO.userError "Expected the funded genesis and the empty series history.")
  else
    unless List.ofFn prior != List.ofFn emptyHistory &&
        List.ofFn state.cochainRoot == List.ofFn cfg.cochainRoot do
      throw (IO.userError "Expected a nonempty series history and the checked cochain root.")
  unless Executable.precheck cfg transfer do
    throw (IO.userError "Series transfer fails ownership, freshness, value or snapshot checks.")
  let intent := Executable.intentFor cfg transfer
  return ⟨transfer, intent, signing intent, build⟩

def prepareSeries (vk : Bytes) (dir : FilePath) (committee prior : TCB.Hash32)
    (state : Ledger.State ℕ ℕ) (input output : ℕ) : IO Unit := do
  let req ← seriesRequest vk prior state input output ⟨committee, 0, 0, none⟩
  writeProverInput dir .wallet (seriesWitness input) (seriesInstance input) req.signing

private def verifyOwner (backend : String) (vk input proof : Bytes) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    write (dir / "vk") vk
    write (dir / "input") input
    write (dir / "proof") proof
    discard <| IO.Process.run { cmd := backend, args := #["verify", (dir / "vk").toString,
      (dir / "input").toString, (dir / "proof").toString] }

/-- A tentative successor is computed for all three judgments. The voting
layer must check the quorum and Valid before publishing any successor. -/
structure Evaluation where
  target : Consensus.VoteTarget
  packet : Bytes
  afterState : Ledger.State ℕ ℕ

private def checkedEvaluation (cfg : Config F Bytes Unit Unit) (transfer : ResourceTransfer Bytes)
    (intent : Intent Bytes) (proof : Bytes) (round : Round) : IO Evaluation := do
  let packet : ProofPacket Bytes := ⟨cfg.metadata, intent, proof, payloadBytes (some round)⟩
  let bytes := cfg.codec.encode packet
  let some checked := Executable.checkedPacket cfg transfer bytes
    | throw (IO.userError "Certified transfer failed the owned-resource checks.")
  let after := Executable.successor cfg transfer checked
  let proposal := cfg.hashes.proposal checked
  unless after.marking transfer.input == 0 && after.marking transfer.output == 1 &&
      decide (transfer.input ∈ after.spent) &&
      List.ofFn (hashes.state (StateContent.ofState after)) == List.ofFn proposal.afterStateRoot do
    throw (IO.userError "Unexpected successor for the funded transfer.")
  return ⟨⟨proposal, Axioms.SpectralV1.judgment round.ticks⟩, bytes, after⟩

private def evaluateOutput (backend : String) (vk proof cell : Bytes) (output : ℕ)
    (round : Round) : IO Evaluation := do
  checkGenesis
  unless cell == ciphertext .wallet do throw (IO.userError "Unexpected wallet ciphertext.")
  let (intent, input) := inputs .wallet vk output (some round)
  verifyOwner backend vk input proof
  let cfg := config .wallet vk genesis (some (input, proof)) (some round)
  checkedEvaluation cfg (payment output) intent proof round

def evaluateSeries (backend : String) (vk proof cell : Bytes) (prior : TCB.Hash32)
    (state : Ledger.State ℕ ℕ) (input output : ℕ) (round : Round) : IO Evaluation := do
  unless cell == ciphertext .wallet do throw (IO.userError "Unexpected wallet ciphertext.")
  let req ← seriesRequest vk prior state input output round
  verifyOwner backend vk req.signing proof
  checkedEvaluation (req.build (some (req.signing, proof))) req.transfer req.intent proof round

def evaluate (backend : String) (vk proof cell : Bytes) (round : Round) : IO Evaluation :=
  evaluateOutput backend vk proof cell 1 round

/-- The inner proposal number belongs to the immutable candidate target. -/
def evaluateRound (backend : String) (vk proof cell : Bytes) (output : ℕ)
    (round : Round) : IO Evaluation := do
  requireRoundOutput output
  evaluateOutput backend vk proof cell output round

def verify (backend : String) (vk proof : Bytes) (output : ℕ) (sample : Sample := .native) : IO Unit := do
  checkGenesis
  let (intent, input) := inputs sample vk output
  verifyOwner backend vk input proof
  let checked := some (input, proof)
  let cfg := config sample vk genesis checked
  let transfer := payment output
  let packet : ProofPacket Bytes := ⟨cfg.metadata, intent, proof, opening⟩
  let bytes := cfg.codec.encode packet
  let some after := Executable.run cfg transfer bytes
    | throw (IO.userError "The owned-resource verifier rejected the transfer.")
  unless after.marking 0 == 0 && after.marking output == 1 && decide (0 ∈ after.spent) do
    throw (IO.userError "Unexpected successor resource state.")
  unless (Executable.run (config sample vk after checked) transfer bytes).isNone do
    throw (IO.userError "The successor accepted an already consumed input.")
  unless (Executable.run cfg transfer (cfg.codec.encode { packet with proofBytes := [] })).isNone do
    throw (IO.userError "The checker accepted an invalid exact-payload opening.")
  IO.println s!"accepted 0 -> {output} (7 units), replay and invalid payload rejected"

def readBounded (file : FilePath) (limit : Nat) : IO Bytes :=
  IO.FS.withFile file .read fun h => do
    let mut data := ByteArray.empty
    repeat
      let chunk ← h.read (limit + 1 - data.size).toUSize
      if chunk.isEmpty then break
      data := data ++ chunk
      if data.size > limit then throw (IO.userError "Input exceeds bounded proof profile.")
    return data.data.toList

def run (args : List String) : IO Unit := do
  let output (s : String) := do
    match s.toNat? with
    | some 1 => pure 1
    | some 2 => pure 2
    | _ => throw (IO.userError "Expected development recipient output 1 or 2.")
  match args with
  | [cmd, vk, dir, recipient] =>
    let sample ← match cmd with
      | "prepare" => pure Sample.native
      | "prepare-wallet" => pure Sample.wallet
      | _ => throw (IO.userError "Expected prepare or prepare-wallet.")
    prepare (← readBounded vk 8192) dir (← output recipient) sample
  | [cmd, backend, vk, proof, recipient] =>
    let sample ← match cmd with
      | "verify" => pure Sample.native
      | "verify-wallet" => pure Sample.wallet
      | _ => throw (IO.userError "Expected verify or verify-wallet.")
    verify backend (← readBounded vk 8192) (← readBounded proof 264) (← output recipient) sample
  | _ => throw (IO.userError "Expected prepare[-wallet] VK NEW_DIRECTORY OUTPUT or verify[-wallet] BACKEND VK PROOF OUTPUT.")

end HomotopicalEncryption.Protocol.Transfer.Owned.BoundedProof
