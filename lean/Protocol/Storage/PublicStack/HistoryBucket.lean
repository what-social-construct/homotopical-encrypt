module

public import Protocol.Storage.PublicStack.History

public section

/-! A complete public-history response for local, offline cell selection.
Version 1 carries the history index, then each stack in index order. Every
object has an eight-byte little-endian length followed by its original bytes.
The reader obtains all expected addresses from independently pinned data.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.HistoryBucket

open System (FilePath)
open TCB.PrimitiveChecks (Bytes)

private def domain := "HODGE_HISTORY_BUCKET_V1".toUTF8

private def appendObject (bundle : ByteArray) (bytes : Bytes) : ByteArray := Id.run do
  let data : ByteArray := ⟨bytes.toArray⟩
  let mut result := bundle
  for i in [:8] do
    result := result.push ((data.size >>> (8 * i)).toUInt8)
  return result ++ data

private def takeObject (bundle : ByteArray) (cursor : IO.Ref Nat) : IO Bytes := do
  let pos ← cursor.get
  let start := pos + 8
  if start > bundle.size then throw (IO.userError "Truncated bucket object length.")
  let count := (bundle.extract pos start).toUInt64LE!.toNat
  let stop := start + count
  if stop > bundle.size then throw (IO.userError "Truncated bucket object.")
  cursor.set stop
  return (bundle.extract start stop).data.toList

/-- Wire order within each stack is manifest, directory, three public artifacts,
then all directory cells. Repeated references carry their bytes each time. -/
private def visitStacks (roots : HistoryIndex.Roots) (obtain : TCB.Hash32 → IO Bytes) : IO Unit := do
  for root in roots do
    let some stack := verify root (← obtain root) | throw (IO.userError "Invalid bucket manifest.")
    let manifest := stack.manifest
    let some directory := CellDirectory.verify manifest.context manifest.directoryRoot
        (← obtain manifest.directoryRoot) | throw (IO.userError "Invalid bucket directory.")
    for address in manifest.artifactAddresses ++ directory.entries.map Prod.snd do
      discard <| obtain address

/-- The history pin is the only request parameter. Even an empty history has a
complete response. The caller can retry from the same pinned source. -/
def collect (store : FilePath) (root : TCB.Hash32) : IO ByteArray := do
  let bundle ← IO.mkRef domain
  let obtain := fun address => do
    let some bytes ← LocalObjects.readObject store address
      | throw (IO.userError "Missing or damaged bucket object.")
    bundle.modify (appendObject · bytes)
    return bytes
  let some history := HistoryIndex.verify root (← obtain root)
    | throw (IO.userError "Invalid bucket history index.")
  visitStacks history.roots obtain
  bundle.get

/-- Stage a full response in private scratch space or under the replica's writer lock.
Require the supplied prefix before staging any objects. Every occurrence in the
bundle must match its expected address, including objects already in the store. -/
def unpack (bundle : ByteArray) (pin : String) (store : FilePath)
    (prior : HistoryIndex.Roots := []) : IO TCB.Hash32 := do
  unless bundle.extract 0 domain.size == domain do throw (IO.userError "Unknown bucket format.")
  let cursor ← IO.mkRef domain.size
  let bytes ← takeObject bundle cursor
  let root := Sha256.toHash32 (Sha256.digestBytes bytes)
  unless LocalObjects.digestHex root == pin do throw (IO.userError "Bucket history pin mismatch.")
  let some history := HistoryIndex.verify root bytes | throw (IO.userError "Invalid bucket history index.")
  unless (HistoryIndex.continuation prior history.roots).isSome do
    throw (IO.userError "The bucket history does not extend the replica's active history.")
  IO.FS.createDirAll (store / "objects")
  let save := fun address object => do
    unless ← LocalObjects.putImmutable (LocalObjects.objectPath store address) object do
      throw (IO.userError "Conflicting bytes at a bucket address.")
  save root bytes
  visitStacks history.roots fun address => do
    let object ← takeObject bundle cursor
    unless LocalObjects.checkAddress address object do throw (IO.userError "Bucket object digest mismatch.")
    save address object
    return object
  unless (← cursor.get) == bundle.size do throw (IO.userError "Trailing bucket data.")
  return root

end HomotopicalEncryption.Protocol.Storage.PublicStack.HistoryBucket
