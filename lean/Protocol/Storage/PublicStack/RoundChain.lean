module

public import Protocol.Consensus.RoundCertificate
meta import Protocol.Consensus.RoundCertificate
public import Protocol.Storage.PublicStack.CheckpointIO
meta import Protocol.Storage.PublicStack.CheckpointIO
public import Protocol.Storage.PublicStack.LocalFixture
meta import Protocol.Storage.PublicStack.LocalFixture
public import Protocol.Storage.PublicStack.LocalStore
meta import Protocol.Storage.PublicStack.LocalStore
public import Protocol.Storage.PublicStack.HistoryBucket
meta import Protocol.Storage.PublicStack.HistoryBucket

public section

/-!
# A committed block and an independently recoverable checkpoint

Only the two unit-weight development spends are eligible. The public history
is the ordinary one-cell archive for the chosen output. The checkpoint binds
the full ledger state, context and that history. Both certificates are detached
so a different signing subset cannot change the identity of the block.
Recovery reconstructs the entire block from the archived owner proof and
cell before accepting either the votes or the supplied checkpoint.
-/

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.RoundChain

open System (FilePath)
open LocalObjects (digestHex)
open Consensus.LocalValidator (Authority loadRound)
open Consensus.RoundNode (Candidate natural)
open Consensus.RoundCertificate (Pair)
open Transfer.Owned.BoundedProof (fundingView readBounded reading?)
open Evidence.TransferCodec (Bytes)

def record (c : Candidate) : PacketRecord :=
  ⟨c.output, c.result.target, c.result.packet⟩

def checkpoint (history : TCB.Hash32) (c : Candidate) : LedgerCheckpoint.Record :=
  ⟨history, fundingView.key, c.result.afterState⟩

def evidence (store : FilePath) (history : TCB.Hash32) : FilePath :=
  store / s!"{digestHex history}.rounds"

/-- The local reader and all writers use the same canonical checkpoint bound. -/
def checkpointLimit : ℕ := 8192

def checkCheckpointSize (saved : LedgerCheckpoint.Record) : IO Unit := do
  unless (LedgerCheckpoint.encode saved).length ≤ checkpointLimit do
    throw (IO.userError "Checkpoint exceeds the local reader limit.")

/-- The mirror reserves one byte of its 1 MiB response for status. Local
restore retains its existing allowance for an inclusive 1 MiB bucket. -/
def checkExportSize (size : ℕ) : IO Unit := do
  unless size < 1024 * 1024 do
    throw (IO.userError "Export exceeds the mirror object limit.")

/-- A sender cannot supply a different state with the correct history digest. -/
def readCheckpoint (file : FilePath) (pin : String) : IO LedgerCheckpoint.Record := do
  let some root := LocalObjects.parseDigestHex? pin | throw (IO.userError "Invalid checkpoint pin.")
  let some checked := LedgerCheckpoint.verify root (← readBounded file checkpointLimit)
    | throw (IO.userError "Checkpoint encoding or pin mismatch.")
  unless checked.record.matchesContext fundingView.key do
    throw (IO.userError "Wrong checkpoint context.")
  return checked.record

private def reconstruct (a : Authority) (store : FilePath) (saved : LedgerCheckpoint.Record) :
    IO Candidate := do
  let [stack] ← LocalStore.historyRoots store saved.historyRoot
    | throw (IO.userError "Expected one block from the pinned genesis.")
  let some block ← openNamedPacket store stack fundingView
    | throw (IO.userError "Missing or corrupt committed archive.")
  let some packet := Evidence.TransferCodec.decode block.record.packetBytes
    | throw (IO.userError "Invalid owner packet.")
  let some ticks := reading? packet.proofBytes | throw (IO.userError "Invalid spectral reading.")
  let c ← Consensus.RoundNode.check a block.record.cellId packet.ownerSignature block.ciphertext ticks
  let archive := LocalFixture.archiveRecord fundingView c.cell (record c)
  unless (record c).encode == block.record.encode && List.ofFn archive.root == List.ofFn stack do
    throw (IO.userError "Inconsistent committed target or archive.")
  unless LedgerCheckpoint.encode saved == LedgerCheckpoint.encode (checkpoint saved.historyRoot c) do
    throw (IO.userError "Checkpoint differs from the computed successor.")
  return c

private def report (c : Candidate) (round : ℕ) (history : TCB.Hash32) (pin : String) : IO Unit := do
  IO.println s!"history {digestHex history}"
  IO.println s!"checkpoint {pin}"
  IO.println s!"round {round}"
  IO.println s!"state {digestHex c.result.target.proposal.afterStateRoot}"
  IO.println s!"height {c.result.afterState.height}"
  IO.println s!"live resource IDs {c.result.afterState.marking.support.sort}"
  IO.println s!"spent resource IDs {c.result.afterState.spent.sort}"

/-- The caller holds the writer lock. All state and evidence are stored
before changing the active history. An exact retry leaves its pointer alone. -/
private def publish (store : FilePath) (saved : LedgerCheckpoint.Record) (c : Candidate)
    (pair : Pair) (round : ℕ) (retry : Bool) : IO Unit := do
  checkCheckpointSize saved
  let some digest ← storeLedgerCheckpoint store saved
    | throw (IO.userError "Could not store the checked checkpoint.")
  LocalObjects.writeAtomically (evidence store saved.historyRoot) pair.encode
  unless retry do LocalStore.activate store saved.historyRoot
  report c round saved.historyRoot (digestHex (Sha256.toHash32 digest))

def commit (a : Authority) (store : FilePath) (parent : String) (proposals : FilePath)
    (output ticks : ℕ) (certs : FilePath) : IO Unit :=
  LocalObjects.withWriter store do
    let prior ← LocalStore.historyRoots store (← LocalStore.activeRoot store parent)
    unless prior.isEmpty do throw (IO.userError "Input 0 has already been spent.")
    let c ← Consensus.RoundNode.proposed a proposals output ticks
    let pair ← Consensus.RoundCertificate.readPair certs
    let round ← Consensus.RoundCertificate.verify a c.result.target pair
    let archive := LocalFixture.archiveRecord fundingView c.cell (record c)
    unless (← stageStack store archive.root (LocalFixture.fetch archive)
        (RestoreProgress.empty store)).isSome do
      throw (IO.userError "Could not stage the committed archive.")
    let index := HistoryIndex.encode [archive.root]
    let history := Sha256.toHash32 (Sha256.digestBytes index)
    unless ← LocalObjects.putImmutable (LocalObjects.objectPath store history) index do
      throw (IO.userError "Conflicting history index.")
    publish store (checkpoint history c) c pair round false

/-- Recover a new replica or verify a retry. A package provides data only.
The expected checkpoint and committee pins are provisioned independently. -/
def restore (a : Authority) (store : FilePath) (current : String) (bundle : FilePath)
    (pin : String) : IO Unit :=
  LocalObjects.withWriter store do
    let prior ← LocalStore.historyRoots store (← LocalStore.activeRoot store current)
    let saved ← readCheckpoint (bundle / "checkpoint.bin") pin
    let target := digestHex saved.historyRoot
    let bytes ← readBounded (bundle / "history.bucket") (1024 * 1024)
    discard <| HistoryBucket.unpack ⟨bytes.toArray⟩ target store prior
    let c ← reconstruct a store saved
    let pair ← Consensus.RoundCertificate.readPair bundle
    let round ← Consensus.RoundCertificate.verify a c.result.target pair
    publish store saved c pair round (target == current)

/-- Reopen the named checkpoint from local storage. A fresh reader rechecks
both quorums, the approved verifier and the exact state before any export. -/
def reopen (a : Authority) (store : FilePath) (pin : String) (dest : FilePath)
    (exportAll : Bool) : IO Unit := do
  let some root := LocalObjects.parseDigestHex? pin | throw (IO.userError "Invalid checkpoint pin.")
  let saved ← readCheckpoint (LocalObjects.objectPath store root) pin
  let history ← LocalStore.activeRoot store (digestHex saved.historyRoot)
  let c ← reconstruct a store saved
  let pair ← Consensus.RoundCertificate.fromFile (evidence store history)
  let round ← Consensus.RoundCertificate.verify a c.result.target pair
  if exportAll then
    let bucket ← HistoryBucket.collect store history
    checkExportSize bucket.size
    IO.FS.createDir dest
    IO.FS.writeBinFile (dest / "history.bucket") bucket
    IO.FS.writeBinFile (dest / "checkpoint.bin") ⟨(LedgerCheckpoint.encode saved).toArray⟩
    IO.FS.writeBinFile (dest / "prevote.qc") ⟨pair.prevote.toArray⟩
    IO.FS.writeBinFile (dest / "precommit.qc") ⟨pair.precommit.toArray⟩
  else
    let handle ← IO.FS.Handle.mk dest .writeNew
    handle.write ⟨c.cell.toArray⟩
    handle.flush
  report c round history pin

def run (args : List String) : IO Unit := do
  match args with
  | ["init", store] => IO.println (digestHex (← LocalStore.initStore store))
  | cmd :: dir :: pin :: rest =>
    let a ← loadRound dir (some pin)
    match cmd, rest with
    | "commit", [store, parent, proposals, output, ticks, certs] =>
      commit a store parent proposals (← natural output) (← natural ticks) certs
    | "restore", [store, current, bundle, expected] => restore a store current bundle expected
    | "export", [store, expected, dest] => reopen a store expected dest true
    | "read", [store, expected, dest] => reopen a store expected dest false
    | _, _ => throw (IO.userError "Unknown round chain command or wrong arguments.")
  | _ => throw (IO.userError "Expected init, commit, restore, export or read.")

end HomotopicalEncryption.Protocol.Storage.PublicStack.RoundChain
