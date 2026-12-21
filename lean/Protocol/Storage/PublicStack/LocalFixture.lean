module

public import Protocol.Storage.PublicStack.HistorySync
meta import Protocol.Storage.PublicStack.HistorySync
public import Protocol.Transfer.Owned.DemoFixture
meta import Protocol.Transfer.Owned.DemoFixture
public import Protocol.Transfer.Signing.StableValue
meta import Protocol.Transfer.Signing.StableValue

@[expose] public section

/-! Deterministic owner, proof and packet fixtures shared by the local ledger runners.
Stack objects and their ordered history indices use the protocol SHA-256 codecs. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.LocalFixture

open TCB.PrimitiveChecks (Bytes)
open Protocol.Transfer.Owned (Config ResourceTransfer)
open Protocol.Evidence.TransferTranscript (Intent ProofMetadata ProofPacket)

def fixtureAuthorization (signature : Intent Bytes → Bytes) :
    Evidence.TransferVerifier.Authorization Bytes where
  Authorized owner intent := owner = Transfer.Owned.Demo.catalog.owner intent.transfer.input
  verify owner intent bytes :=
    decide (owner = Transfer.Owned.Demo.catalog.owner intent.transfer.input) &&
    decide (bytes = signature intent)
  sound _ _ _ accepted := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1

/-- Authorize each catalog owner under the original deterministic test verifier. -/
def authorization := fixtureAuthorization Transfer.Owned.Demo.signature

def configFor (state : Ledger.State ℕ ℕ)
    (topology : state.topologyRoot = Transfer.Owned.Demo.fixtureHash 41) (ciphertext : Bytes) :
    Config Examples.sheaf Bytes Unit Unit :=
  { Transfer.Owned.Demo.config state topology with
    authorization := authorization
    ciphertext := ciphertext }

def initial : Config Examples.sheaf Bytes Unit Unit :=
  configFor Transfer.Owned.Demo.before rfl [3, 8, 13]

/-- The local unit-sign profile uses identity coupling at positive unit scale
and a zero exact coordinate. Its signed policy binds the wallet width. -/
def walletMetadata (width : ℕ) : ProofMetadata :=
  let policy := Sha256.digestBytes ("VERTRA_LOCAL_UNIT_SIGN_V1".toUTF8.data.toList ++
    CoupledCodec.encodeNat width [])
  { Transfer.Owned.Demo.metadata with
    schemaVersion := 2
    policyId := Sha256.toHash32 policy }

def localChainId : Sha256.DigestBytes := Sha256.digestBytes "VERTRA_LOCAL_CHAIN_V1".toUTF8.data.toList

/-- A linear-time commitment to the entire ordered prefix, recomputed from the
authenticated history index. The seed is the empty history's index pin. -/
def emptyOwnerHistory : Sha256.DigestBytes := Sha256.digestBytes (HistoryIndex.encode [])

def extendOwnerHistory (prior : Sha256.DigestBytes) (stack : TCB.Hash32) : Sha256.DigestBytes :=
  Sha256.digestBytes ("VERTRA_LOCAL_OWNER_HISTORY_V1".toUTF8.data.toList ++
    Ephemeral.ScopeCodec.encodeFixed (Sha256.toHash32 prior) (Ephemeral.ScopeCodec.encodeFixed stack []))

/-- The local test verifier accepts a copy of the exact owner message as its
signature fixture. The stable value includes the full ciphertext's SHA-256. -/
def walletSignature (sourceHistory ciphertextDigest : Sha256.DigestBytes) (metadata : ProofMetadata)
    (intent : Intent Bytes) : Bytes :=
  Transfer.Signing.StableValue.message (Sha256.toHash32 localChainId) (Sha256.toHash32 sourceHistory)
    (Sha256.toHash32 ciphertextDigest) metadata intent

def manifestBytes (preimage : CiphertextManifest.PublicPreimage) : Bytes :=
  "VERTRA_LOCAL_MANIFEST_V2".toUTF8.data.toList ++
    Evidence.TransferCodec.encodeBase preimage.1 (preimage.2.flatMap Transfer.Owned.Demo.directoryBytes)

/-- Hash the bytes actually supplied. Cache the one input pinned by this local
verifier so that looking up the 32 components does not run SHA-256 32 times. -/
def cachedDigest (expected : Bytes) (digest : Sha256.DigestBytes) (bytes : Bytes) : TCB.Hash32 :=
  letI := withPtrEqDecEq bytes expected fun _ => inferInstance
  if bytes = expected then Sha256.toHash32 digest else Sha256.digest bytes

theorem cachedDigest_digestBytes (expected bytes : Bytes) :
    cachedDigest expected (Sha256.digestBytes expected) bytes = Sha256.digest bytes := by
  by_cases h : bytes = expected <;> simp [cachedDigest, h, Sha256.digest]

def walletConfig (current : Config Examples.sheaf Bytes Unit Unit) (ciphertext : Bytes)
    (width : ℕ) (sourceHistory : Sha256.DigestBytes) (round phase : ℕ) :
    Config Examples.sheaf Bytes Unit Unit :=
  let metadata := walletMetadata width
  let ciphertextDigest := Sha256.digestBytes ciphertext
  let ciphertextHash := cachedDigest ciphertext ciphertextDigest
  let manifest := manifestBytes (CiphertextManifest.preimage current.context ciphertextHash ciphertext)
  let manifestDigest := Sha256.digestBytes manifest
  { current with
    ciphertext, metadata, round, phase
    hashes := { Transfer.Owned.Demo.hashes with
      ciphertext := ciphertextHash
      manifest := fun preimage => cachedDigest manifest manifestDigest (manifestBytes preimage) }
    authorization := fixtureAuthorization (walletSignature sourceHistory ciphertextDigest metadata)
    payload := {
      proofSystem := current.payload.proofSystem
      proofSystem_wellFormed := current.payload.proofSystem_wellFormed
      verify := current.payload.verify
      sound := current.payload.sound } }

def packetFor (config : Config Examples.sheaf Bytes Unit Unit)
    (transfer : ResourceTransfer Bytes) : ProofPacket Bytes :=
  let intent := Transfer.Owned.Executable.intentFor config transfer
  ⟨config.metadata, intent, Transfer.Owned.Demo.signature intent, Transfer.Owned.Demo.proofBytes⟩

structure Archive where
  root : TCB.Hash32
  evidenceAddress : TCB.Hash32
  objects : List (TCB.Hash32 × Bytes)

/-- A public stack stores the selected ciphertext, packet and complete vote target.
Caller checks authorization and the judgment before publication. -/
def archiveRecord (view : PublicPayloadView) (ciphertext : Bytes) (record : PacketRecord) : Archive :=
  let ciphertextDigest := Sha256.digestBytes ciphertext
  let ciphertextAddress := Sha256.toHash32 ciphertextDigest
  let directory := CellDirectory.Codec.encode view.key [(record.cellId, ciphertextAddress)]
  let directoryDigest := Sha256.digestBytes directory
  let directoryRoot := Sha256.toHash32 directoryDigest
  let release : ProofRelease := ⟨⟨view.key, directoryRoot⟩, view.cochain, record⟩
  let manifest := release.manifest
  let manifestBytes := manifest.encode
  let digest := Sha256.digestBytes manifestBytes
  let root := Sha256.toHash32 digest
  ⟨root, manifest.evidenceAddress, [(root, manifestBytes), (directoryRoot, directory),
    (manifest.snapshotAddress, release.snapshot), (manifest.cochainAddress, release.cochain),
    (manifest.evidenceAddress, release.evidence), (ciphertextAddress, ciphertext)]⟩

def archive (config : Config Examples.sheaf Bytes Unit Unit)
    (packet : ProofPacket Bytes) (packetBytes : Bytes) : Archive :=
  archiveRecord config.context.publicView config.ciphertext
    ⟨1, ⟨config.hashes.proposal packet, .Valid⟩, packetBytes⟩

def fetch (source : Archive) (address : TCB.Hash32) : IO (Option Bytes) :=
  let key := List.ofFn address
  pure ((source.objects.find? fun item => List.ofFn item.1 == key).map Prod.snd)

end HomotopicalEncryption.Protocol.Storage.PublicStack.LocalFixture
