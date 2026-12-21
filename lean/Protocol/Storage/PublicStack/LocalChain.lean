module

public import Protocol.Storage.PublicStack.LocalFixture
meta import Protocol.Storage.PublicStack.LocalFixture
public import Protocol.Storage.PublicStack.HistoryBucket
meta import Protocol.Storage.PublicStack.HistoryBucket
public import Protocol.Storage.CoupledCiphertext.Profile
meta import Protocol.Storage.CoupledCiphertext.Profile

public import Protocol.Storage.PublicStack.LocalStore
meta import Protocol.Storage.PublicStack.LocalStore

public section

/-! A local, single-writer ledger with the Paper 2 deterministic test verifier.
Each command reopens the SHA-256 store. Appending requires the caller's prior
history pin and rechecks the archived packet against the complete prior state.
See LocalChain.md for the trust assumptions and commands. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain

open System (FilePath)
open TCB.PrimitiveChecks (Bytes)
open LocalFixture (initial archive)
open Transfer.Owned (Config ResourceTransfer)
open Evidence.TransferTranscript (ProofPacket)

open LocalStore (activeRoot historyRoots publish activate)

/-- Preserve the original local-ledger API while sharing the empty store format. -/
def initStore (store : FilePath) : IO TCB.Hash32 := LocalStore.initStore store

private structure History where
  roots : HistoryIndex.Roots
  sourceHistory : Sha256.DigestBytes
  current : Config Examples.sheaf Bytes Unit Unit
  ciphertext : Option Bytes

/-- Compute the configuration identified by the archived version. Rebuilding
the V2 policy from the checked width lets the existing packet checker compare
the complete metadata and round-specific intent against the expected values. -/
private def advanceArchived (block : ArchivedPacket) (current : Config Examples.sheaf Bytes Unit Unit)
    (sourceHistory : Sha256.DigestBytes) : Option (Config Examples.sheaf Bytes Unit Unit) := do
  let packet ← current.codec.decode block.record.packetBytes
  let config ← match packet.metadata.schemaVersion with
    | 1 => do
      guard (current.metadata.schemaVersion == 1 && CoupledCiphertext.Profile.canonical block.ciphertext)
      pure current
    | 2 => do
      let width ← CoupledCiphertext.Profile.unitSignWidth? block.ciphertext
      pure (LocalFixture.walletConfig current block.ciphertext width sourceHistory
        packet.intent.draft.round packet.intent.draft.phase)
    | _ => none
  block.advance config

/-- Cold replay also enforces the local chain's ciphertext profile. If requested,
retain the ciphertext from the step that created a resource, even after a later spend. -/
private def replayPinned (store : FilePath) (root : TCB.Hash32) (resource : Option ℕ := none) :
    IO History := do
  let roots ← historyRoots store root
  let mut current := initial
  let mut sourceHistory := LocalFixture.emptyOwnerHistory
  let mut found := none
  for stack in roots do
    let some block ← openNamedPacket store stack current.context.publicView
      | throw (IO.userError "Missing or damaged transfer archive.")
    let some next := advanceArchived block current sourceHistory
      | throw (IO.userError "Archived transfer failed ciphertext profile or ordered replay checks.")
    if let some id := resource then
      if current.before.marking id == 0 && next.before.marking id == 1 then
        found := some block.ciphertext
    current := next
    sourceHistory := LocalFixture.extendOwnerHistory sourceHistory stack
  return ⟨roots, sourceHistory, current, found⟩

private def prepareTransfer (store : FilePath) (pin : String) (input output : ℕ)
    (ciphertext : Bytes) (round phase : ℕ) :
    IO (History × Config Examples.sheaf Bytes Unit Unit × ResourceTransfer Bytes) := do
  let some width := CoupledCiphertext.Profile.unitSignWidth? ciphertext
    | throw (IO.userError "Expected canonical unit-sign wallet ciphertext at a positive width.")
  let history ← replayPinned store (← activeRoot store pin)
  let config := LocalFixture.walletConfig history.current ciphertext width history.sourceHistory round phase
  let transfer : ResourceTransfer Bytes := ⟨input, output, Transfer.Owned.Demo.catalog.owner input⟩
  unless Transfer.Owned.Executable.precheck config transfer do
    throw (IO.userError "The owned transfer was rejected; check the input and output IDs.")
  return (history, config, transfer)

private def appendWithOwner (store : FilePath) (pin : String) (input output : ℕ)
    (ciphertext : Bytes) (owner : Option Bytes) (round phase : ℕ) : IO TCB.Hash32 :=
  LocalObjects.withWriter store do
    let (history, config, transfer) ← prepareTransfer store pin input output ciphertext round phase
    let intent := Transfer.Owned.Executable.intentFor config transfer
    let signature := match owner with
      | some bytes => bytes
      | none => LocalFixture.walletSignature history.sourceHistory (Sha256.digestBytes ciphertext) config.metadata intent
    let packet : ProofPacket Bytes := ⟨config.metadata, intent, signature, Transfer.Owned.Demo.proofBytes⟩
    let bytes := config.codec.encode packet
    let some checked := Transfer.Owned.Executable.checkedPacket config transfer bytes
      | throw (IO.userError "The owner authorization or transfer packet was rejected.")
    let block := archive config checked bytes
    unless (← stageStack store block.root (LocalFixture.fetch block)
        (RestoreProgress.empty store)).isSome do
      throw (IO.userError "Could not stage all verified block objects.")
    let some archived ← openNamedPacket store block.root config.context.publicView
      | throw (IO.userError "Could not reopen the stored transfer.")
    unless (advanceArchived archived history.current history.sourceHistory).isSome do
      throw (IO.userError "The stored transfer failed replay from the current state.")
    publish store (history.roots ++ [block.root])

def append (store : FilePath) (pin : String) (input output : ℕ) (ciphertext : Bytes) :
    IO TCB.Hash32 := appendWithOwner store pin input output ciphertext none 0 0

def appendAuthorized (store : FilePath) (pin : String) (input output : ℕ) (ciphertext owner : Bytes)
    (round phase : ℕ) : IO TCB.Hash32 := appendWithOwner store pin input output ciphertext (some owner) round phase

def status (store : FilePath) (pin : String) : IO Unit := do
  let root ← activeRoot store pin
  let state := (← replayPinned store root).current.before
  IO.println s!"history {pin}"
  IO.println s!"height {state.height}"
  IO.println s!"live resource IDs {state.marking.support.sort}"
  IO.println s!"spent resource IDs {state.spent.sort}"

private def writeNew (output : FilePath) (bytes : ByteArray) : IO Unit := do
  let handle ← IO.FS.Handle.mk output .writeNew
  try
    handle.write bytes
    handle.flush
  catch error =>
    IO.FS.removeFile output
    throw error

/-- Fetch ciphertext from the object store by its independently supplied SHA-256
address. Ledger membership is checked separately by the history-based reader. -/
def getCiphertext (store : FilePath) (digest : String) (output : FilePath) : IO Unit := do
  let some address := LocalObjects.parseDigestHex? digest
    | throw (IO.userError "Expected a 64-character lowercase SHA-256 address.")
  let some bytes ← LocalObjects.readObject store address
    | throw (IO.userError "Missing ciphertext or SHA-256 digest mismatch.")
  unless CoupledCiphertext.Profile.canonical bytes do
    throw (IO.userError "The addressed object is not a canonical ciphertext.")
  writeNew output ⟨bytes.toArray⟩

private def selectedCiphertext (store : FilePath) (root : TCB.Hash32) (resource : ℕ) : IO Bytes := do
  let history ← replayPinned store root (some resource)
  let some bytes := history.ciphertext
    | throw (IO.userError "No transfer in this history created that resource.")
  return bytes

/-- Resolve an output to its ciphertext address by replaying the pinned local history. -/
def resolveCiphertext (store : FilePath) (pin : String) (resource : ℕ) : IO TCB.Hash32 := do
  let bytes ← selectedCiphertext store (← activeRoot store pin) resource
  return Sha256.toHash32 (Sha256.digestBytes bytes)

private def writeSelected (store : FilePath) (root : TCB.Hash32) (resource : ℕ)
    (output : FilePath) : IO Unit := do
  let bytes ← selectedCiphertext store root resource
  writeNew output ⟨bytes.toArray⟩
  IO.println (LocalObjects.digestHex (Sha256.toHash32 (Sha256.digestBytes bytes)))

/-- Verify the complete active history before creating any output file. -/
def get (store : FilePath) (pin : String) (resource : ℕ) (output : FilePath) : IO Unit := do
  writeSelected store (← activeRoot store pin) resource output

/-- The storage-side command receives only the public history choice. -/
def readBucket (store : FilePath) (pin : String) (output : FilePath) : IO Unit := do
  writeNew output (← HistoryBucket.collect store (← activeRoot store pin))

/-- Selection and any failure are local to the reader. -/
def selectBucket (file : FilePath) (pin : String) (resource : ℕ) (output : FilePath) : IO Unit :=
  IO.FS.withTempDir fun scratch => do
    let root ← HistoryBucket.unpack (← IO.FS.readBinFile file) pin scratch
    writeSelected scratch root resource output

/-- Activate a delivered history only after checking the expected local tip,
its exact prefix in the bundle, and every transfer from genesis. -/
def syncBucket (store : FilePath) (currentPin : String) (file : FilePath) (targetPin : String) :
    IO TCB.Hash32 :=
  LocalObjects.withWriter store do
    let current ← activeRoot store currentPin
    let prior ← historyRoots store current
    let target ← HistoryBucket.unpack (← IO.FS.readBinFile file) targetPin store prior
    discard <| replayPinned store target
    if currentPin != targetPin then activate store target
    return target

def prepareOwner (store : FilePath) (pin : String) (input output : ℕ) (ciphertext : Bytes)
    (ownerFile : FilePath) : IO Unit := do
  let (history, config, transfer) ← prepareTransfer store pin input output ciphertext 0 0
  let intent := Transfer.Owned.Executable.intentFor config transfer
  let signature := LocalFixture.walletSignature history.sourceHistory (Sha256.digestBytes ciphertext) config.metadata intent
  writeNew ownerFile ⟨signature.toArray⟩

private def naturalArg (name arg : String) : IO ℕ := do
  let some value := arg.toNat? | throw (IO.userError s!"{name} must be a natural number.")
  return value

def run (args : List String) : IO Unit := do
  match args with
  | ["init", store] => IO.println (LocalObjects.digestHex (← initStore store))
  | ["status", store, pin] => status store pin
  | ["append", store, pin, input, output, file] =>
    let bytes ← IO.FS.readBinFile file
    let root ← append store pin (← naturalArg "Input ID" input) (← naturalArg "Output ID" output) bytes.data.toList
    IO.eprintln s!"ciphertext {LocalObjects.digestHex (Sha256.toHash32 (Sha256.digestBytes bytes.data.toList))}"
    IO.println (LocalObjects.digestHex root)
  | ["prepare-owner", store, pin, input, output, file, ownerFile] =>
    let ciphertext ← IO.FS.readBinFile file
    prepareOwner store pin (← naturalArg "Input ID" input) (← naturalArg "Output ID" output)
      ciphertext.data.toList ownerFile
  | ["append-authorized", store, pin, input, output, file, ownerFile, round, phase] =>
    let ciphertext ← IO.FS.readBinFile file
    let owner ← IO.FS.readBinFile ownerFile
    let root ← appendAuthorized store pin (← naturalArg "Input ID" input) (← naturalArg "Output ID" output)
      ciphertext.data.toList owner.data.toList (← naturalArg "Round" round) (← naturalArg "Phase" phase)
    IO.eprintln s!"ciphertext {LocalObjects.digestHex (Sha256.toHash32 (Sha256.digestBytes ciphertext.data.toList))}"
    IO.println (LocalObjects.digestHex root)
  | ["get", store, pin, id, file] =>
    let some id := id.toNat? | throw (IO.userError "Resource ID must be a natural number.")
    get store pin id file
  | ["resolve-ciphertext", store, pin, id] =>
    IO.println (LocalObjects.digestHex (← resolveCiphertext store pin (← naturalArg "Resource ID" id)))
  | ["get-ciphertext", store, digest, file] => getCiphertext store digest file
  | ["read-bucket", store, pin, file] => readBucket store pin file
  | ["select-bucket", response, pin, id, file] =>
    let some id := id.toNat? | throw (IO.userError "Resource ID must be a natural number.")
    selectBucket response pin id file
  | ["sync-bucket", store, currentPin, file, targetPin] =>
    IO.println (LocalObjects.digestHex (← syncBucket store currentPin file targetPin))
  | _ => throw (IO.userError
      "Use init STORE, status STORE PIN, append STORE PIN INPUT OUTPUT CIPHERTEXT_FILE, prepare-owner STORE PIN INPUT OUTPUT CIPHERTEXT_FILE NEW_OWNER_FILE, append-authorized STORE PIN INPUT OUTPUT CIPHERTEXT_FILE OWNER_FILE ROUND PHASE, get STORE PIN OUTPUT_ID NEW_FILE, resolve-ciphertext STORE PIN OUTPUT_ID, get-ciphertext STORE SHA256 NEW_FILE, read-bucket STORE PIN NEW_BUNDLE, select-bucket BUNDLE PIN OUTPUT_ID NEW_FILE, or sync-bucket STORE CURRENT_PIN BUNDLE TARGET_PIN.")

end HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain

def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain.run args
