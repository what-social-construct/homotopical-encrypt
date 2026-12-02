module

public import Protocol.Storage.PublicStack.LocalFixture
meta import Protocol.Storage.PublicStack.LocalFixture
public import Protocol.Storage.CoupledCiphertext
meta import Protocol.Storage.CoupledCiphertext

public section

/-! A local, single-writer ledger with the Paper 2 deterministic test verifier.
Each command reopens the SHA-256 store. Appending requires the caller's prior
history pin and rechecks the archived packet against the complete prior state.
See LocalChain.md for the trust assumptions and commands. -/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain

open System (FilePath)
open TCB.PrimitiveChecks (Bytes)
open LocalFixture (initial archive packetFor)

private def activeRoot (store : FilePath) (expected : String) : IO TCB.Hash32 := do
  let some bytes ← LocalObjects.readFile (historyCheckpointPath store)
    | throw (IO.userError "No active history. Initialize the store first.")
  let raw : ByteArray := ⟨bytes.toArray⟩
  if size : raw.size = 32 then
    let root := Sha256.toHash32 ⟨raw, size⟩
    unless LocalObjects.digestHex root == expected do
      throw (IO.userError "The supplied history pin does not match the active history.")
    return root
  else
    throw (IO.userError "Malformed active history pointer.")

/-- Call under the store's writer lock, after checking the archived transition. -/
private def publish (store : FilePath) (roots : HistoryIndex.Roots) : IO TCB.Hash32 := do
  let bytes := HistoryIndex.encode roots
  let root := Sha256.toHash32 (Sha256.digestBytes bytes)
  unless ← LocalObjects.putImmutable (LocalObjects.objectPath store root) bytes do
    throw (IO.userError "History index conflicts with existing object.")
  LocalObjects.writeAtomically (historyCheckpointPath store) (List.ofFn root)
  return root

def initStore (store : FilePath) : IO TCB.Hash32 :=
  LocalObjects.withWriter store do
    if (← LocalObjects.readFile (historyCheckpointPath store)).isSome then
      throw (IO.userError "The store already has an active history.")
    publish store []

/-- Read the dimensions, then apply Paper 1's canonical full-ciphertext decoder.
Each coordinate occupies at least one byte in its integer encoding. -/
private def canonicalCiphertext (bytes : Bytes) : Bool := Id.run do
  let some (rows, rest) := CoupledCodec.parseNat (bytes.drop CoupledCiphertext.domain.length)
    | return false
  let some (cols, _) := CoupledCodec.parseNat rest | return false
  return 1 + rows + cols ≤ bytes.length && (CoupledCiphertext.decode rows cols bytes).isSome

private structure History where
  roots : HistoryIndex.Roots
  current : Transfer.Owned.Config Examples.sheaf Bytes Unit Unit
  ciphertext : Option Bytes

/-- Cold replay also enforces the local chain's ciphertext profile. If requested,
retain the ciphertext from the step that created a resource, even after a later spend. -/
private def replayPinned (store : FilePath) (root : TCB.Hash32) (resource : Option ℕ := none) :
    IO History := do
  let some bytes ← LocalObjects.readObject store root | throw (IO.userError "Missing history index.")
  let some index := HistoryIndex.verify root bytes | throw (IO.userError "Invalid history index.")
  let mut current := initial
  let mut found := none
  for stack in index.roots do
    let some block ← openNamedPacket store stack current.context.publicView
      | throw (IO.userError "Missing or damaged transfer archive.")
    unless canonicalCiphertext block.ciphertext do
      throw (IO.userError "Archived ciphertext failed canonical decoding.")
    let some next := block.advance current | throw (IO.userError "Ordered transfer replay failed.")
    if let some id := resource then
      if current.before.marking id == 0 && next.before.marking id == 1 then
        found := some block.ciphertext
    current := next
  return ⟨index.roots, current, found⟩

def append (store : FilePath) (pin : String) (input output : ℕ) (ciphertext : Bytes) :
    IO TCB.Hash32 := do
  unless canonicalCiphertext ciphertext do
    throw (IO.userError "Expected canonical Paper 1 ciphertext bytes.")
  LocalObjects.withWriter store do
    let root ← activeRoot store pin
    let history ← replayPinned store root
    let config := { history.current with ciphertext }
    let transfer : Transfer.Owned.ResourceTransfer Bytes :=
      ⟨input, output, Transfer.Owned.Demo.catalog.owner input⟩
    let packet := packetFor config transfer
    let bytes := config.codec.encode packet
    unless (Transfer.Owned.Executable.checkedPacket config transfer bytes).isSome do
      throw (IO.userError "The owned transfer was rejected; check the input and output IDs.")
    let block := archive config packet bytes
    unless (← stageStack store block.root (LocalFixture.fetch block)
        (RestoreProgress.empty store)).isSome do
      throw (IO.userError "Could not stage all verified block objects.")
    unless (← advanceNamedStack store block.root config).isSome do
      throw (IO.userError "The stored transfer failed replay from the current state.")
    publish store (history.roots ++ [block.root])

def status (store : FilePath) (pin : String) : IO Unit := do
  let root ← activeRoot store pin
  let state := (← replayPinned store root).current.before
  IO.println s!"history {pin}"
  IO.println s!"height {state.height}"
  IO.println s!"live resource IDs {state.marking.support.sort}"
  IO.println s!"spent resource IDs {state.spent.sort}"

/-- Verify the complete active history before creating any output file. -/
def get (store : FilePath) (pin : String) (resource : ℕ) (output : FilePath) : IO Unit := do
  let root ← activeRoot store pin
  let history ← replayPinned store root (some resource)
  let some bytes := history.ciphertext
    | throw (IO.userError "No transfer in this history created that resource.")
  let handle ← IO.FS.Handle.mk output .writeNew
  handle.write ⟨bytes.toArray⟩
  handle.flush
  IO.println (LocalObjects.digestHex (Sha256.digest bytes))

def run (args : List String) : IO Unit := do
  match args with
  | ["init", store] => IO.println (LocalObjects.digestHex (← initStore store))
  | ["status", store, pin] => status store pin
  | ["append", store, pin, input, output, file] =>
    let some input := input.toNat? | throw (IO.userError "Input ID must be a natural number.")
    let some output := output.toNat? | throw (IO.userError "Output ID must be a natural number.")
    let bytes ← IO.FS.readBinFile file
    let root ← append store pin input output bytes.data.toList
    IO.eprintln s!"ciphertext {LocalObjects.digestHex (Sha256.digest bytes.data.toList)}"
    IO.println (LocalObjects.digestHex root)
  | ["get", store, pin, id, file] =>
    let some id := id.toNat? | throw (IO.userError "Resource ID must be a natural number.")
    get store pin id file
  | _ => throw (IO.userError
      "Use init STORE, status STORE PIN, append STORE PIN INPUT OUTPUT CIPHERTEXT_FILE, or get STORE PIN OUTPUT_ID NEW_FILE.")

end HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain

def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Storage.PublicStack.LocalChain.run args
