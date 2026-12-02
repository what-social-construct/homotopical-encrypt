module

public import Protocol.Storage.PublicStack.HistorySync
meta import Protocol.Storage.PublicStack.HistorySync
public import Protocol.Transfer.Owned.DemoFixture
meta import Protocol.Transfer.Owned.DemoFixture

@[expose] public section

/-! Deterministic owner, proof and packet fixtures shared by the local ledger runners.
Stack objects and their ordered history indices use the protocol SHA-256 codecs. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.LocalFixture

open TCB.PrimitiveChecks (Bytes)
open Protocol.Transfer.Owned (Config ResourceTransfer)
open Protocol.Evidence.TransferTranscript (ProofPacket)

/-- Authorize each catalog owner under the same deterministic test verifier. -/
def authorization : Evidence.TransferVerifier.Authorization Bytes where
  Authorized owner intent := owner = Transfer.Owned.Demo.catalog.owner intent.transfer.input
  verify owner intent bytes :=
    decide (owner = Transfer.Owned.Demo.catalog.owner intent.transfer.input) &&
    decide (bytes = Transfer.Owned.Demo.signature intent)
  sound _ _ _ accepted := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1

def configFor (state : Ledger.State ℕ ℕ)
    (topology : state.topologyRoot = Transfer.Owned.Demo.fixtureHash 41) (ciphertext : Bytes) :
    Config Examples.sheaf Bytes Unit Unit :=
  { Transfer.Owned.Demo.config state topology with
    authorization := authorization
    ciphertext := ciphertext }

def initial : Config Examples.sheaf Bytes Unit Unit :=
  configFor Transfer.Owned.Demo.before rfl [3, 8, 13]

def packetFor (config : Config Examples.sheaf Bytes Unit Unit)
    (transfer : ResourceTransfer Bytes) : ProofPacket Bytes :=
  let intent := Transfer.Owned.Executable.intentFor config transfer
  ⟨config.metadata, intent, Transfer.Owned.Demo.signature intent, Transfer.Owned.Demo.proofBytes⟩

structure Archive where
  root : TCB.Hash32
  evidenceAddress : TCB.Hash32
  objects : List (TCB.Hash32 × Bytes)

def archive (config : Config Examples.sheaf Bytes Unit Unit)
    (packet : ProofPacket Bytes) (packetBytes : Bytes) : Archive :=
  let ciphertextDigest := Sha256.digestBytes config.ciphertext
  let ciphertextAddress := Sha256.toHash32 ciphertextDigest
  let directory := CellDirectory.Codec.encode config.context.key [(1, ciphertextAddress)]
  let directoryDigest := Sha256.digestBytes directory
  let directoryRoot := Sha256.toHash32 directoryDigest
  let release : ProofRelease := ⟨⟨config.context.key, directoryRoot⟩, config.context.cochain,
    ⟨1, ⟨config.hashes.proposal packet, .Valid⟩, packetBytes⟩⟩
  let manifest := release.manifest
  let manifestBytes := manifest.encode
  let digest := Sha256.digestBytes manifestBytes
  let root := Sha256.toHash32 digest
  ⟨root, manifest.evidenceAddress, [(root, manifestBytes), (directoryRoot, directory),
    (manifest.snapshotAddress, release.snapshot), (manifest.cochainAddress, release.cochain),
    (manifest.evidenceAddress, release.evidence), (ciphertextAddress, config.ciphertext)]⟩

def fetch (source : Archive) (address : TCB.Hash32) : IO (Option Bytes) :=
  let key := List.ofFn address
  pure ((source.objects.find? fun item => List.ofFn item.1 == key).map Prod.snd)

end HomotopicalEncryption.Protocol.Storage.PublicStack.LocalFixture
