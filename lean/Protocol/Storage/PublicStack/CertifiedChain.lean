module

public import Protocol.Consensus.LocalValidator
meta import Protocol.Consensus.LocalValidator
public import Protocol.Storage.PublicStack.LocalFixture
meta import Protocol.Storage.PublicStack.LocalFixture
public import Protocol.Storage.PublicStack.LocalStore
meta import Protocol.Storage.PublicStack.LocalStore
public import Protocol.Storage.PublicStack.HistoryBucket
meta import Protocol.Storage.PublicStack.HistoryBucket

public section

/-!
# One certified development transfer

The certified reader has no fallback to fixture authorization. It rebuilds
the complete proposal from the fixed funded genesis, checks the owner proof
and the stored ciphertext, and verifies a strict quorum on the result. An
independent history pin names the archive. Several valid sets of signatures
may support one target, so the certificate travels separately.
-/

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.CertifiedChain

open System (FilePath)
open LocalObjects (digestHex)
open LocalStore (activeRoot historyRoots)
open Consensus.LocalValidator (Authority evaluate checkCertificate)
open Transfer.Owned.BoundedProof (readBounded Evaluation fundingView reading?)
open Evidence.TransferCodec (Bytes)

private def certificatePath (store : FilePath) (root : TCB.Hash32) : FilePath :=
  store / s!"{digestHex root}.cert"

private def readCertificate (file : FilePath) := readBounded file (4 * 65)

private def record (e : Evaluation) : PacketRecord := ⟨1, e.target, e.packet⟩

/-- Recompute, rather than trusting a stored proposal, judgment or checkpoint.
The untrusted packet supplies the submitted proof, round and calibrated reading.
All other fields are derived from the pinned development profile. -/
private def replayStack (a : Authority) (store : FilePath) (stack : TCB.Hash32)
    (certificate : Bytes) : IO (Evaluation × Bytes) := do
  let some block ← openNamedPacket store stack fundingView
    | throw (IO.userError "Missing or corrupt certified stack.")
  let some packet := Evidence.TransferCodec.decode block.record.packetBytes
    | throw (IO.userError "Invalid canonical packet.")
  let some ticks := reading? packet.proofBytes
    | throw (IO.userError "Invalid public opening or spectral record.")
  let e ← evaluate a packet.ownerSignature block.ciphertext packet.intent.draft.round ticks
  unless e.target.judgment = .Valid ∧ (record e).encode = block.record.encode do
    throw (IO.userError "Replayed packet, proposal or judgment differs from the accepted record.")
  let canonical := LocalFixture.archiveRecord fundingView block.ciphertext (record e)
  unless List.ofFn canonical.root == List.ofFn stack do
    throw (IO.userError "The signed transfer requires its canonical single-cell archive.")
  checkCertificate a e certificate
  return (e, block.ciphertext)

private def singleStack (store : FilePath) (root : TCB.Hash32) : IO TCB.Hash32 := do
  let [stack] ← historyRoots store root
    | throw (IO.userError "Expected one transition from the funded genesis.")
  return stack

private def activateChecked (a : Authority) (store : FilePath) (root stack : TCB.Hash32)
    (certificate : Bytes) : IO Unit := do
  discard <| replayStack a store stack certificate
  -- A failed attempt leaves at most inactive objects. Publish the pointer last.
  LocalObjects.writeAtomically (certificatePath store root) certificate
  LocalStore.activate store root

def submit (a : Authority) (store : FilePath) (parent : String) (e : Evaluation)
    (cell certificate : Bytes) : IO Unit :=
  LocalObjects.withWriter store do
    let prior ← historyRoots store (← activeRoot store parent)
    unless prior.isEmpty do throw (IO.userError "Input 0 has already been spent.")
    checkCertificate a e certificate
    match e.target.judgment with
    | .Invalid => throw (IO.userError "Invalid calibration. Transfer rejected.")
    | .Undetermined => IO.println s!"hold {parent}"
    | .Valid =>
      let archive := LocalFixture.archiveRecord fundingView cell (record e)
      unless (← stageStack store archive.root (LocalFixture.fetch archive)
          (RestoreProgress.empty store)).isSome do
        throw (IO.userError "Could not stage the transfer archive.")
      let index := HistoryIndex.encode [archive.root]
      let root := Sha256.toHash32 (Sha256.digestBytes index)
      unless ← LocalObjects.putImmutable (LocalObjects.objectPath store root) index do
        throw (IO.userError "Conflicting history index.")
      activateChecked a store root archive.root certificate
      IO.println (digestHex root)

/-- A replica accepts only an independently pinned one-step extension or an
exact retry. It must obtain the quorum certificate as well as the bucket. -/
def sync (a : Authority) (store : FilePath) (current : String) (file : FilePath)
    (expected : String) (certificate : Bytes) : IO Unit :=
  LocalObjects.withWriter store do
    let prior ← historyRoots store (← activeRoot store current)
    let bundle ← readBounded file (1024 * 1024)
    let root ← HistoryBucket.unpack ⟨bundle.toArray⟩ expected store prior
    let stack ← singleStack store root
    if current == expected then
      discard <| replayStack a store stack certificate
      -- Do not replace the active pointer on a delivery retry.
      LocalObjects.writeAtomically (certificatePath store root) certificate
    else
      activateChecked a store root stack certificate
    IO.println (digestHex root)

def replay (a : Authority) (store : FilePath) (pin : String) (output : FilePath) : IO Unit := do
  let root ← activeRoot store pin
  let cert ← readCertificate (certificatePath store root)
  let (e, cell) ← replayStack a store (← singleStack store root) cert
  let out ← IO.FS.Handle.mk output .writeNew
  out.write ⟨cell.toArray⟩
  out.flush
  IO.println s!"state {digestHex e.target.proposal.afterStateRoot}"
  IO.println s!"height {e.afterState.height}"
  IO.println s!"live resource IDs {e.afterState.marking.support.sort}"
  IO.println s!"spent resource IDs {e.afterState.spent.sort}"

private def natural (s : String) : IO ℕ := do
  let some n := s.toNat? | throw (IO.userError "Expected a natural number.")
  return n

private def proposed (a : Authority) (proof file : FilePath) (round ticks : String)
    (next : Evaluation → Bytes → IO Unit) : IO Unit := do
  unless ← file.pathExists do
    IO.println "hold missing ciphertext"
    return
  let cell ← readBounded file 128
  let e ← evaluate a (← readBounded proof 264) cell (← natural round) (← natural ticks)
  next e cell

def run (args : List String) : IO Unit := do
  match args with
  | ["init", store] => IO.println (digestHex (← LocalStore.initStore store))
  | ["enroll", dir, id, secret] => Consensus.LocalValidator.enroll dir (← natural id) secret
  | ["pin", dir] => IO.println (digestHex (← Consensus.LocalValidator.load dir none).committee.digest)
  | cmd :: dir :: pin :: rest =>
    let a ← Consensus.LocalValidator.load dir (some pin)
    match cmd, rest with
    | "prepare", [dest] => Transfer.Owned.BoundedProof.prepareCertified a.vk dest a.committee.digest
    | "vote", [node, id, proof, cell, round, ticks, output] =>
      proposed a proof cell round ticks fun e _ => do
        Consensus.LocalValidator.vote a node (← natural id) e output
    | "submit", [store, parent, proof, cell, round, ticks, cert] =>
      proposed a proof cell round ticks fun e bytes => do
        submit a store parent e bytes (← readCertificate cert)
    | "replay", [store, history, output] => replay a store history output
    | "sync", [store, current, file, expected, cert] =>
      sync a store current file expected (← readCertificate cert)
    | _, _ => throw (IO.userError "Unknown certified-chain command or incorrect arguments.")
  | _ => throw (IO.userError "Expected init, enroll, pin, prepare, vote, submit, replay or sync.")

end HomotopicalEncryption.Protocol.Storage.PublicStack.CertifiedChain
