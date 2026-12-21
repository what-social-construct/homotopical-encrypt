import Protocol.Storage.PublicStack.LocalChain
import Protocol.Ledger.StateCodec

/-! Exercise cold replay using canonically encoded, content-addressed archives.
Each candidate first passes the generic owned-transfer checker under the
development fixture that created it. The local ledger then enforces its profile. -/

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.ArchivedProfileTest

open System (FilePath)
open TCB.PrimitiveChecks (Bytes)
open Transfer.Owned (Config ResourceTransfer)
open Evidence.TransferTranscript (ProofPacket)
open LocalFixture (initial archive emptyOwnerHistory walletConfig walletSignature)

private abbrev LocalConfig := Config Examples.sheaf Bytes Unit Unit

private def packet (config : LocalConfig) (history : Sha256.DigestBytes) (transfer : ResourceTransfer Bytes) :
    ProofPacket Bytes :=
  let intent := Transfer.Owned.Executable.intentFor config transfer
  ⟨config.metadata, intent, walletSignature history (Sha256.digestBytes config.ciphertext) config.metadata intent,
    Transfer.Owned.Demo.proofBytes⟩

private def checkedArchive (config : LocalConfig) (p : ProofPacket Bytes) : IO LocalFixture.Archive := do
  let bytes := config.codec.encode p
  let some checked := Transfer.Owned.Executable.checkedPacket config p.intent.transfer bytes
    | throw (IO.userError "Malformed test fixture: its own verifier rejected the packet.")
  return archive config checked bytes

private def bundleFor (store : FilePath) (blocks : List LocalFixture.Archive) : IO (FilePath × String) := do
  for block in blocks do
    unless (← stageStack store block.root (LocalFixture.fetch block) (RestoreProgress.empty store)).isSome do
      throw (IO.userError "Could not stage a test archive.")
  let index := HistoryIndex.encode (blocks.map (·.root))
  let root := Sha256.digest index
  unless ← LocalObjects.putImmutable (LocalObjects.objectPath store root) index do
    throw (IO.userError "Could not stage test index.")
  let bundle := store / "candidate.bucket"
  IO.FS.writeBinFile bundle (← HistoryBucket.collect store root)
  return (bundle, LocalObjects.digestHex root)

private def reject (store : FilePath) (genesis : TCB.Hash32) (blocks : List LocalFixture.Archive) :
    IO Unit := do
  let (bundle, pin) ← bundleFor store blocks
  let result ← (LocalChain.syncBucket store (LocalObjects.digestHex genesis) bundle pin).toBaseIO
  match result with
  | .ok _ => throw (IO.userError "Activated a history that violates the wallet profile.")
  | .error e =>
    unless e.toString.contains "Archived transfer failed ciphertext profile or ordered replay checks" do
      throw e
  unless (← LocalObjects.readFile (historyCheckpointPath store)) = some (List.ofFn genesis) do
    throw (IO.userError "Rejected history changed the active pin.")

private def run : IO Unit := IO.FS.withTempDir fun store => do
  let genesis ← LocalChain.initStore store
  let oneBit := fun (parity : Int) =>
    (⟨1, 1, [0, 0, parity], rfl⟩ : CoupledCiphertext.Profile.Coordinates).bytes
  let first := Transfer.Owned.Demo.transfer
  -- A well-formed, signed V2 transfer with either inadmissible parity or a
  -- false width declaration. All stored SHA-256 addresses match their bytes.
  for (ciphertext, width) in [(oneBit 0, 1), (oneBit 2, 2)] do
    let cfg := walletConfig initial ciphertext width emptyOwnerHistory 0 0
    reject store genesis [← checkedArchive cfg (packet cfg emptyOwnerHistory first)]

  let cfg := walletConfig initial (oneBit 2) 1 emptyOwnerHistory 0 0
  let p := packet cfg emptyOwnerHistory first
  let block ← checkedArchive cfg p
  let nextState := materializeStateRoots (Transfer.Owned.Executable.successor cfg first p)
  let legacy := LocalFixture.configFor nextState rfl (oneBit 0)
  let second : ResourceTransfer Bytes := ⟨1, 2, Transfer.Owned.Demo.catalog.owner 1⟩
  reject store genesis [block, ← checkedArchive legacy (LocalFixture.packetFor legacy second)]

  -- The original V1 test hashes sum bytes. Swapping two opposite signs gives
  -- different stack roots for branches with the very same fixture state.
  let twoBits := fun (a b : Int) =>
    (⟨2, 2, [0, 0, 0, a, b], rfl⟩ : CoupledCiphertext.Profile.Coordinates).bytes
  let branch := fun a b => { initial with ciphertext := twoBits a b }
  let left := branch 2 (-2)
  let right := branch (-2) 2
  let lp := LocalFixture.packetFor left first
  let rp := LocalFixture.packetFor right first
  let l ← checkedArchive left lp
  let r ← checkedArchive right rp
  let ls := materializeStateRoots (Transfer.Owned.Executable.successor left first lp)
  let rs := materializeStateRoots (Transfer.Owned.Executable.successor right first rp)
  unless Ledger.StateCodec.encode ls == Ledger.StateCodec.encode rs &&
      LocalObjects.digestHex l.root != LocalObjects.digestHex r.root do
    throw (IO.userError "The two fork fixtures must have equal states and distinct archive roots.")
  let history := LocalFixture.extendOwnerHistory emptyOwnerHistory l.root
  let current := LocalFixture.configFor ls rfl (oneBit 2)
  let retry := walletConfig current (oneBit 2) 1 history 9 2
  let child ← checkedArchive retry (packet retry history second)
  reject store genesis [r, child]
  let (bundle, pin) ← bundleFor store [l, child]
  discard <| LocalChain.syncBucket store (LocalObjects.digestHex genesis) bundle pin
  IO.println "Cold replay rejected invalid parity, wrong signed width, a legacy downgrade and a cross-fork owner file."

#eval run

end HomotopicalEncryption.Protocol.Storage.PublicStack.ArchivedProfileTest
