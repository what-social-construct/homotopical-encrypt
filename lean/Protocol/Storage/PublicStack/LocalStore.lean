module

public import Protocol.Storage.PublicStack.HistorySync
meta import Protocol.Storage.PublicStack.HistorySync

public section

/-! Shared single-writer history operations. Each profile checks its own
admission and replay rules before publishing a new history index. -/

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.LocalStore

open System (FilePath)

def activeRoot (store : FilePath) (expected : String) : IO TCB.Hash32 := do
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

def activate (store : FilePath) (root : TCB.Hash32) : IO Unit :=
  LocalObjects.writeAtomically (historyCheckpointPath store) (List.ofFn root)

/-- Call under the store's writer lock, after checking the archived transition. -/
def publish (store : FilePath) (roots : HistoryIndex.Roots) : IO TCB.Hash32 := do
  let bytes := HistoryIndex.encode roots
  let root := Sha256.toHash32 (Sha256.digestBytes bytes)
  unless ← LocalObjects.putImmutable (LocalObjects.objectPath store root) bytes do
    throw (IO.userError "History index conflicts with existing object.")
  activate store root
  return root

def initStore (store : FilePath) : IO TCB.Hash32 :=
  LocalObjects.withWriter store do
    if (← LocalObjects.readFile (historyCheckpointPath store)).isSome then
      throw (IO.userError "The store already has an active history.")
    publish store []

def historyRoots (store : FilePath) (root : TCB.Hash32) : IO HistoryIndex.Roots := do
  let some bytes ← LocalObjects.readObject store root | throw (IO.userError "Missing history index.")
  let some index := HistoryIndex.verify root bytes | throw (IO.userError "Invalid history index.")
  return index.roots

end HomotopicalEncryption.Protocol.Storage.PublicStack.LocalStore
