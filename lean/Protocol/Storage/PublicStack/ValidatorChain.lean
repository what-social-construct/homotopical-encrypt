module

import Std.Time.DateTime.Timestamp
import Protocol.Storage.PublicStack.Recovery
meta import Protocol.Storage.PublicStack.Recovery
public import Protocol.Storage.PublicStack.RoundChain
meta import Protocol.Storage.PublicStack.RoundChain

public section

/-!
# Vertra validator histories

The same ordered history identifies the owner signing context, the object
store and the trusted prefix of a restoring replica. Each packet advances the
previous checked state by one firing. Its detached pair of certificates is
checked at the expected height under the same committee. Ordinary replay
starts at the funded genesis. The opt-in suffix reader additionally requires
a separately retained token from a full check of the exact local prefix.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.ValidatorChain

open System (FilePath)
open LocalObjects (digestHex)
open Consensus.LocalValidator (Authority loadSeries evaluateSeries)
open Consensus.RoundNode (Candidate natural backend roster)
open Consensus.RoundCertificate (Pair verifyAt)
open Transfer.Owned.BoundedProof (seriesGenesis fundingView readBounded reading? observation? prepareSeries)
open Evidence.TransferCodec (Bytes encodeVoteTarget)
open RoundChain (record checkpoint evidence readCheckpoint checkCheckpointSize checkExportSize)

private def indexDigest (roots : HistoryIndex.Roots) : Sha256.DigestBytes :=
  Sha256.digestBytes (HistoryIndex.encode roots)

private def pinOf (saved : LedgerCheckpoint.Record) : String :=
  digestHex (Sha256.toHash32 (Sha256.digestBytes (LedgerCheckpoint.encode saved)))

private structure Step where
  history : TCB.Hash32
  block : Candidate
  pair : Pair
  round : ℕ

private structure Chain where
  roots : HistoryIndex.Roots := []
  steps : Array Step := #[]
  -- Only restore-suffix supplies a base. In that case roots contains the
  -- complete history and steps contains only the checked new transitions.
  base : Option (LedgerCheckpoint.Record × ℕ) := none

private def Chain.state (chain : Chain) : Ledger.State ℕ ℕ :=
  match chain.steps.back? with
  | none => (chain.base.map (·.1.state)).getD seriesGenesis
  | some step => materializeStateRoots step.block.result.afterState

private def Chain.input (chain : Chain) : ℕ :=
  (chain.steps.back?.map (·.block.output)).getD ((chain.base.map Prod.snd).getD 0)

private def Chain.output (chain : Chain) (slot : ℕ) : IO ℕ := do
  unless slot == 1 || slot == 2 do throw (IO.userError "Expected slot 1 or 2.")
  return 2 * chain.roots.length + slot

private def Chain.summary (chain : Chain) : String := Id.run do
  let history := digestHex (Sha256.toHash32 (indexDigest chain.roots))
  let some last := chain.steps.back? | return s!"history={history} checkpoint=genesis height=0 live=0"
  let state := last.block.result.afterState
  let pin := pinOf (checkpoint last.history last.block)
  let spent := String.intercalate "," (state.spent.sort.map toString)
  let digest := digestHex last.block.result.target.proposal.afterStateRoot
  return s!"history={history} checkpoint={pin} height={state.height} live={chain.input} spent={spent} state={digest} round={last.round}"

private def evaluate (a : Authority) (chain : Chain) (output : ℕ) (proof cell : Bytes)
    (reading : Bytes) : IO Candidate := do
  -- The observation names the prior checkpoint. The owner names the ordered
  -- history root. Both are computed from the same verified prefix.
  let previous := match chain.steps.back? with
    | none => chain.base.map Prod.fst
    | some step => some (checkpoint step.history step.block)
  let parent := match previous with
    | none => fun _ : Fin 32 => (0 : UInt8)
    | some saved => Sha256.digest (LedgerCheckpoint.encode saved)
  let result ← evaluateSeries a proof cell (Sha256.toHash32 (indexDigest chain.roots)) parent
    chain.state chain.input output reading
  return ⟨output, cell, result⟩

private def observation (a : Authority) (dir : FilePath) : IO (Bytes × Bytes) := do
  let cell ← readBounded (dir / "cell") 128
  let limit := if a.observationKey.isSome then Consensus.Observation.size else 8
  return (cell, ← readBounded (dir / "ticks") limit)

private def proposed (a : Authority) (chain : Chain) (dir : FilePath) (cell reading : Bytes)
    (slot : ℕ) : IO Candidate := do
  let output ← chain.output slot
  let proof ← readBounded (dir / s!"{slot}.proof") 264
  evaluate a chain output proof cell reading

private def archive (c : Candidate) : LocalFixture.Archive :=
  LocalFixture.archiveRecord fundingView c.cell (record c)

/-- Both replay and publication use the same extension rule. -/
private def extend (a : Authority) (chain : Chain) (stack : TCB.Hash32)
    (c : Candidate) (pair : Pair) : IO Chain := do
  unless c.result.target.judgment == .Valid do
    throw (IO.userError "Only a Valid observation can be committed.")
  let height := chain.roots.length + 1
  let round ← verifyAt a height c.result.target pair
  unless c.result.afterState.height == height &&
      List.ofFn c.result.target.proposal.parentDigest == List.ofFn chain.state.tipHash do
    throw (IO.userError "Proposed block does not extend the verified parent.")
  let roots := chain.roots ++ [stack]
  return { chain with roots, steps := chain.steps.push ⟨Sha256.toHash32 (indexDigest roots), c, pair, round⟩ }

private def replayRoots (a : Authority) (store : FilePath) (roots : HistoryIndex.Roots)
    (bundle : Option FilePath) (start : Chain := {}) : IO Chain := do
  let mut chain := start
  for stack in roots do
    let some block ← openNamedPacket store stack fundingView
      | throw (IO.userError "Missing or corrupt committed archive.")
    let some packet := Evidence.TransferCodec.decode block.record.packetBytes
      | throw (IO.userError "Invalid owner packet.")
    let raw := if a.observationKey.isSome then observation? packet.proofBytes
      else (reading? packet.proofBytes).map fun n => (toString n).toUTF8.data.toList
    let some reading := raw | throw (IO.userError "Malformed observation.")
    let c ← evaluate a chain block.record.cellId packet.ownerSignature block.ciphertext reading
    unless (record c).encode == block.record.encode &&
        List.ofFn (archive c).root == List.ofFn stack do
      throw (IO.userError "Reconstructed archive or packet differs from the supplied block.")
    let path := match bundle with
      | some dir => dir / s!"{chain.roots.length + 1}.rounds"
      | none => evidence store (Sha256.toHash32 (indexDigest (chain.roots ++ [stack])))
    chain ← extend a chain stack c (← Consensus.RoundCertificate.fromFile path)
  return chain

private def checkTip (chain : Chain) (saved : LedgerCheckpoint.Record) : IO Chain := do
  let some last := chain.steps.back? | throw (IO.userError "Expected a nonempty checkpoint.")
  unless LedgerCheckpoint.encode (checkpoint last.history last.block) == LedgerCheckpoint.encode saved do
    throw (IO.userError "Checkpoint differs from the computed successor.")
  return chain

private def replay (a : Authority) (store : FilePath) (saved : LedgerCheckpoint.Record)
    (bundle : Option FilePath := none) : IO Chain := do
  let roots ← LocalStore.historyRoots store saved.historyRoot
  unless !roots.isEmpty && roots.length == saved.state.height do
    throw (IO.userError "History length differs from checkpoint height.")
  checkTip (← replayRoots a store roots bundle) saved

private def checkParent (chain : Chain) (height : ℕ) (parent : String) : IO Unit := do
  unless height > 0 && chain.steps.size == height do
    throw (IO.userError "Active history does not match the requested height.")
  let prior ← if height == 1 then pure "genesis" else do
    let some step := chain.steps[height - 2]? | throw (IO.userError "Missing parent.")
    pure (pinOf (checkpoint step.history step.block))
  unless prior == parent do throw (IO.userError "Committed parent differs from the supplied pin.")

/-- A crash can leave the new history active before its local receipt was
written. Reconstruct that one successor from the independent parent pin,
the funded genesis, every archived packet, and the local signed decision.
This path never changes the active pointer or authorizes a new vote. -/
private def resume (a : Authority) (store : FilePath) (parent : String) (height : ℕ)
    (decision : FilePath) : IO String := do
  let raw : ByteArray := ⟨(← readBounded (historyCheckpointPath store) 32).toArray⟩
  if size : raw.size = 32 then
    let root := Sha256.toHash32 ⟨raw, size⟩
    let roots ← LocalStore.historyRoots store root
    if roots.length + 1 == height then
      -- No successor was published. The normal admission path must still
      -- verify the independent pin and signed references before continuing.
      return "pending"
    unless !roots.isEmpty && roots.length == height do
      throw (IO.userError "Active history does not match the requested height.")
    let chain ← replayRoots a store roots none
    let some last := chain.steps.back? | throw (IO.userError "Missing committed successor.")
    checkParent chain height parent
    let [slot] ← readBounded (decision / "slot") 1 | throw (IO.userError "Invalid local slot.")
    let pair ← Consensus.RoundCertificate.readPair decision
    unless (slot == 49 || slot == 50) && last.block.output == 2 * (height - 1) + (slot.toNat - 48) &&
        pair.encode == last.pair.encode do
      throw (IO.userError "Local decision differs from the committed evidence.")
    let expected := checkpoint last.history last.block
    let pin := pinOf expected
    let some address := LocalObjects.parseDigestHex? pin | throw (IO.userError "Invalid local checkpoint.")
    let actual ← readCheckpoint (LocalObjects.objectPath store address) pin
    unless LedgerCheckpoint.encode actual == LedgerCheckpoint.encode expected do
      throw (IO.userError "Published checkpoint differs from the computed successor.")
    return chain.summary
  else throw (IO.userError "Malformed active history pointer.")

private def current (a : Authority) (store : FilePath) (pin : String) : IO Chain := do
  if pin == "genesis" then
    let root ← LocalStore.activeRoot store (digestHex (Sha256.toHash32 (indexDigest [])))
    unless (← LocalStore.historyRoots store root).isEmpty do throw (IO.userError "Expected genesis.")
    return {}
  let some root := LocalObjects.parseDigestHex? pin | throw (IO.userError "Invalid checkpoint pin.")
  let saved ← readCheckpoint (LocalObjects.objectPath store root) pin
  discard <| LocalStore.activeRoot store (digestHex saved.historyRoot)
  replay a store saved

/-- Write each suffix index and its detached evidence before the single
publication. An exact retry revalidates all bytes without changing the tip. -/
private def publish (store : FilePath) (chain : Chain) (prior : ℕ)
    (commit : IO Unit → IO Unit := id) : IO Unit := do
  -- A multi-step restore must not publish any intermediate checkpoint or
  -- detached evidence before all new checkpoints fit the same reader.
  for step in chain.steps.extract prior chain.steps.size do
    checkCheckpointSize (checkpoint step.history step.block)
  let offset := chain.roots.length - chain.steps.size
  for i in [prior:chain.steps.size] do
    let some step := chain.steps[i]? | throw (IO.userError "Missing checked block.")
    let index := HistoryIndex.encode (chain.roots.take (offset + i + 1))
    unless ← LocalObjects.putImmutable (LocalObjects.objectPath store step.history) index do
      throw (IO.userError "Conflicting history index.")
    unless (← storeLedgerCheckpoint store (checkpoint step.history step.block)).isSome do
      throw (IO.userError "Conflicting checkpoint object.")
    LocalObjects.writeAtomically (evidence store step.history) step.pair.encode
  if prior < chain.steps.size then
    commit (LocalStore.activate store (Sha256.toHash32 (indexDigest chain.roots)))

private def prepare (a : Authority) (chain : Chain) (dest : FilePath) : IO Unit := do
  IO.FS.createDir dest
  for slot in [1, 2] do
    prepareSeries a.vk (dest / toString slot) a.committee.digest (Sha256.toHash32 (indexDigest chain.roots))
      chain.state chain.input (← chain.output slot)

/-- The signer receives the exact bytes already checked by the local validator.
    Advancing requires the previous decision as well as two fresh candidates. -/
private def admit (a : Authority) (chain : Chain) (dir node guard : FilePath) (id : ℕ)
    (window : Option (ℕ × ℕ) := none) :
    IO String := do
  for file in ["cell", "ticks", "1.proof", "2.proof"] do
    unless ← (dir / file).pathExists do return s!"hold missing={file} {chain.summary}"
  let (cell, reading) ← observation a dir
  let first ← proposed a chain dir cell reading 1
  let second ← proposed a chain dir cell reading 2
  unless first.result.target.judgment == second.result.target.judgment do
    throw (IO.userError "Candidates disagree on the observation.")
  match first.result.target.judgment with
  | .Undetermined => return s!"hold observation=Undetermined {chain.summary}"
  | .Invalid => return s!"reject observation=Invalid {chain.summary}"
  | .Valid => pure ()
  -- Either choice may win. Check both canonical successor encodings before
  -- creating or advancing the durable signer, including its rollback guard.
  for candidate in [first, second] do
    let next := Sha256.toHash32 (indexDigest (chain.roots ++ [(archive candidate).root]))
    checkCheckpointSize (checkpoint next candidate)
  LocalObjects.withWriter node do
    unless id < a.snapshot.entries.length do throw (IO.userError "Unknown signer.")
    let keys := roster a
    -- Publish the local peer inputs only after the durable signer accepts
    -- the transition. An identical retry repairs interrupted publication.
    let bytes := [("candidate-1.target", encodeVoteTarget first.result.target),
      ("candidate-2.target", encodeVoteTarget second.result.target), ("roster", keys)]
    IO.FS.withTempDir fun tmp => do
      for (name, value) in bytes do IO.FS.writeBinFile (tmp / name) ⟨value.toArray⟩
      -- Network ingress checks the signed references. Recheck the admission
      -- window here, after expensive proof verification and waiting for the
      -- writer lock, before handing any new targets to the durable signer.
      if let some (issued, expires) := window then
        let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
        unless (issued : Int) ≤ now && now < (expires : Int) do
          throw (IO.userError "Outside the submission admission window.")
      match chain.steps.back? with
      | none =>
        backend #["series-init", node.toString, toString id, digestHex a.committee.digest,
          (tmp / "roster").toString, guard.toString, tmp.toString]
      | some step =>
        for (name, value) in [("prevote", step.pair.prevote), ("precommit", step.pair.precommit),
            ("target", encodeVoteTarget step.block.result.target)] do
          IO.FS.writeBinFile (tmp / name) ⟨value.toArray⟩
        backend #["series-advance", node.toString, guard.toString, (tmp / "prevote").toString,
          (tmp / "precommit").toString, (tmp / "target").toString, tmp.toString, toString id]
    for (name, value) in bytes do LocalObjects.writeAtomically (node / name) value
    return s!"ready height={chain.steps.size+1} first={digestHex first.result.target.proposal.afterStateRoot} second={digestHex second.result.target.proposal.afterStateRoot}"

private def commit (a : Authority) (chain : Chain) (store dir certs : FilePath) : IO Chain := do
  let [slot] ← readBounded (certs / "slot") 1 | throw (IO.userError "Expected one ASCII slot.")
  let (cell, reading) ← observation a dir
  let c ← proposed a chain dir cell reading (slot.toNat - 48)
  let data := archive c
  let next ← extend a chain data.root c (← Consensus.RoundCertificate.readPair certs)
  unless (← stageStack store data.root (LocalFixture.fetch data) (RestoreProgress.empty store)).isSome do
    throw (IO.userError "Could not stage the committed archive.")
  publish store next chain.steps.size
  return next

private def restore (a : Authority) (chain : Chain) (store dir : FilePath) (pin : String) :
    IO Chain := do
  let saved ← readCheckpoint (dir / "checkpoint.bin") pin
  let bytes ← readBounded (dir / "history.bucket") (1024 * 1024)
  discard <| HistoryBucket.unpack ⟨bytes.toArray⟩ (digestHex saved.historyRoot) store chain.roots
  let next ← replay a store saved (some dir)
  -- The same targets may carry different valid round certificates. An
  -- equal-length retry keeps the local evidence, so report its round too.
  if next.steps.size == chain.steps.size then return chain
  publish store next chain.steps.size
  return next

/-- The independently retained token covers the verifier profile (through
the committee), the full pinned checkpoint and every detached certificate
pair in order. The checkpoint alone does not authenticate those pairs.
All fields following the domain are fixed-width digests. -/
private def prefixToken (a : Authority) (saved : LedgerCheckpoint.Record) (pairs : Array Pair) :
    String :=
  digestHex <| Sha256.digest <| "VERTRA_CHECKED_PREFIX_V1".toUTF8.data.toList ++
    List.ofFn a.committee.digest ++ List.ofFn (Sha256.digest (LedgerCheckpoint.encode saved)) ++
    pairs.toList.flatMap fun pair => List.ofFn (Sha256.digest pair.encode)

private def anchor (a : Authority) (chain : Chain) : IO String := do
  let some last := chain.steps.back? | throw (IO.userError "Expected a nonempty checked prefix.")
  return prefixToken a (checkpoint last.history last.block) (chain.steps.map (·.pair))

/-- Check the exact local prefix against a token issued after full replay.
Revisit all addressed objects and detached evidence before staging any
new bytes. No proof, pin or token supplied by the peer can replace this
independent prior check. -/
private def openPrefix (a : Authority) (store : FilePath) (saved : LedgerCheckpoint.Record)
    (token : String) : IO Chain := do
  let root := saved.historyRoot
  let prior ← LocalStore.historyRoots store root
  unless !prior.isEmpty && prior.length == saved.state.height do
    throw (IO.userError "Wrong prefix length.")
  let [input] := saved.state.marking.support.sort
    | throw (IO.userError "Expected one live prefix resource.")
  let mut pairs := #[]
  for i in [:prior.length] do
    let history := Sha256.toHash32 (indexDigest (prior.take (i + 1)))
    pairs := pairs.push (← Consensus.RoundCertificate.fromFile (evidence store history))
  unless prefixToken a saved pairs == token do
    throw (IO.userError "Checked prefix token or retained evidence differs.")
  discard <| HistoryBucket.collect store root
  return { roots := prior, base := some (saved, input) }

/-- An ordinary V1 bucket over just the new stacks, plus the target's
complete ordered index, checkpoint and new detached certificates. Creating
the named suffix index only caches an immutable object at the sender. -/
private def exportSuffix (chain : Chain) (store dest : FilePath) (pin : String) : IO Unit := do
  let some last := chain.steps.back? | throw (IO.userError "No committed block.")
  let mut cut := 0
  for step in chain.steps do
    if pinOf (checkpoint step.history step.block) == pin then
      cut := step.block.result.afterState.height
  unless 0 < cut && cut < chain.steps.size do
    throw (IO.userError "Expected a strict checked prefix of the exported history.")
  let fullIndex := HistoryIndex.encode chain.roots
  checkExportSize fullIndex.length
  let index := HistoryIndex.encode (chain.roots.drop cut)
  let root := Sha256.digest index
  unless ← LocalObjects.putImmutable (LocalObjects.objectPath store root) index do
    throw (IO.userError "Conflicting suffix index.")
  let bucket ← HistoryBucket.collect store root
  checkExportSize bucket.size
  IO.FS.createDir dest
  IO.FS.writeBinFile (dest / "suffix.bucket") bucket
  IO.FS.writeBinFile (dest / "history.index") ⟨fullIndex.toArray⟩
  IO.FS.writeBinFile (dest / "checkpoint.bin") ⟨(LedgerCheckpoint.encode (checkpoint last.history last.block)).toArray⟩
  for step in chain.steps.extract cut chain.steps.size do
    IO.FS.writeBinFile (dest / s!"{step.block.result.afterState.height}.rounds") ⟨step.pair.encode.toArray⟩

private def restoreSuffix (a : Authority) (store : FilePath) (start : Chain)
    (dir : FilePath) (expected : String) : IO Chain := do
  let saved ← readCheckpoint (dir / "checkpoint.bin") expected
  let some index := HistoryIndex.verify saved.historyRoot (← readBounded (dir / "history.index") (1024 * 1024))
    | throw (IO.userError "Invalid target history index.")
  let some suffix := HistoryIndex.continuation start.roots index.roots
    | throw (IO.userError "Target history does not extend the checked prefix.")
  unless !suffix.isEmpty && index.roots.length == saved.state.height do
    throw (IO.userError "Expected a strict extension at the target height.")
  let bytes ← readBounded (dir / "suffix.bucket") (1024 * 1024)
  let pin := digestHex (Sha256.toHash32 (indexDigest suffix))
  discard <| HistoryBucket.unpack ⟨bytes.toArray⟩ pin store
  checkTip (← replayRoots a store suffix (some dir) start) saved

private def localPrefix (store : FilePath) (pin : String) : IO LedgerCheckpoint.Record := do
  let some address := LocalObjects.parseDigestHex? pin
    | throw (IO.userError "Invalid prefix checkpoint pin.")
  readCheckpoint (LocalObjects.objectPath store address) pin

/-- Under the same writer lock, stage a checked strict suffix and pass the
single tip replacement to the caller. The ordinary command performs that
action directly. No transport input controls the publication boundary. -/
def withCheckedSuffix (registry : FilePath) (committee : String) (store : FilePath)
    (prior token : String) (bundle : FilePath) (expected : String)
    (commit : IO Unit → IO Unit) : IO String := do
  let a ← loadSeries registry (some committee)
  LocalObjects.withWriter store do
    let base ← localPrefix store prior
    discard <| LocalStore.activeRoot store (digestHex base.historyRoot)
    let start ← openPrefix a store base token
    let next ← restoreSuffix a store start bundle expected
    publish store next 0 commit
    return next.summary

/-- Resolve an unknown acknowledgement while holding the writer lock.
Only an active, authenticated predecessor permits a (re)publication.
A completed operation is authenticated entirely from local storage. No
verification failure is interpreted as a reason to attempt another branch. -/
private def recoverSuffix (a : Authority) (store : FilePath) (prior token : String)
    (bundle : FilePath) (expected : String) : IO String := do
  let base ← localPrefix store prior
  let some address := LocalObjects.parseDigestHex? expected
    | throw (IO.userError "Invalid target checkpoint pin.")
  let file := LocalObjects.objectPath store address
  let target ← if ← file.pathExists then readCheckpoint file expected else do
    -- The target may not have been staged yet. In that case only the
    -- checked predecessor allows opening the download at all.
    discard <| LocalStore.activeRoot store (digestHex base.historyRoot)
    readCheckpoint (bundle / "checkpoint.bin") expected
  let raw : ByteArray := ⟨(← readBounded (historyCheckpointPath store) 32).toArray⟩
  let active ← if size : raw.size = 32 then
      pure (digestHex (Sha256.toHash32 ⟨raw, size⟩))
    else throw (IO.userError "Malformed active history pointer.")
  match Recovery.choose active (digestHex base.historyRoot) (digestHex target.historyRoot) with
  | .refuse => throw (IO.userError "Active history is neither a distinct predecessor nor its target.")
  | .checkExtension =>
    let start ← openPrefix a store base token
    let next ← restoreSuffix a store start bundle expected
    publish store next 0
    return s!"recovery=published {next.summary}"
  | .checkTarget =>
    let start ← openPrefix a store base token
    let chain ← replay a store target
    let some (_ :: _) := HistoryIndex.continuation start.roots chain.roots
      | throw (IO.userError "Active target is not a strict extension of the checked prefix.")
    let some step := chain.steps[start.roots.length - 1]?
      | throw (IO.userError "Missing prior checkpoint in the active target.")
    unless pinOf (checkpoint step.history step.block) == prior do
      throw (IO.userError "Active target differs at the pinned predecessor.")
    return s!"recovery=already-active {chain.summary}"

private def deliver (chain : Chain) (store dest : FilePath) (bundle : Bool) : IO Unit := do
  let some last := chain.steps.back? | throw (IO.userError "No committed block.")
  if bundle then
    let bucket ← HistoryBucket.collect store last.history
    checkExportSize bucket.size
    IO.FS.createDir dest
    IO.FS.writeBinFile (dest / "history.bucket") bucket
    IO.FS.writeBinFile (dest / "checkpoint.bin") ⟨(LedgerCheckpoint.encode (checkpoint last.history last.block)).toArray⟩
    for step in chain.steps do
      IO.FS.writeBinFile (dest / s!"{step.block.result.afterState.height}.rounds") ⟨step.pair.encode.toArray⟩
  else
    let out ← IO.FS.Handle.mk dest .writeNew
    out.write ⟨last.block.cell.toArray⟩
    out.flush

def run (args : List String) : IO String := do
  match args with
  | ["init", store] => return digestHex (← LocalStore.initStore store)
  | ["enroll", dir, id, seed] =>
    Consensus.LocalValidator.enrollSeries dir (← natural id) seed
    return "enrolled"
  | ["pin", dir] => return digestHex (← loadSeries dir none).committee.digest
  | ["resume", dir, committee, store, parent, height, decision] =>
    let a ← loadSeries dir (some committee)
    LocalObjects.withWriter store do
      resume a store parent (← natural height) decision
  | ["restore-suffix", dir, committee, store, prior, token, bundle, expected] =>
    withCheckedSuffix dir committee store prior token bundle expected id
  | ["recover-suffix", dir, committee, store, prior, token, bundle, expected] =>
    let a ← loadSeries dir (some committee)
    LocalObjects.withWriter store do
      recoverSuffix a store prior token bundle expected
  | cmd :: dir :: committee :: path :: pin :: rest =>
    let a ← loadSeries dir (some committee)
    let store : FilePath := path
    LocalObjects.withWriter store do
      let chain ← current a store pin
      match cmd, rest with
      | "anchor", [] => return ← anchor a chain
      | "export-suffix", [prior, dest] => exportSuffix chain store dest prior
      | "prepare", [dest] => prepare a chain dest
      | "admit", [proposals, node, guard, id] =>
        return ← admit a chain proposals node guard (← natural id)
      | "admit-at", [proposals, node, guard, id, height, issued, expires] =>
        unless (← natural height) == chain.steps.size + 1 do
          throw (IO.userError "Submission does not follow the pinned checkpoint height.")
        return ← admit a chain proposals node guard (← natural id)
          (some (← natural issued, ← natural expires))
      | "commit-at", [height, proposals, certs] =>
        unless (← natural height) == chain.steps.size + 1 do
          throw (IO.userError "Decision does not follow the pinned checkpoint height.")
        return (← commit a chain store proposals certs).summary
      | "commit", [proposals, certs] => return (← commit a chain store proposals certs).summary
      | "restore", [bundle, expected] => return (← restore a chain store bundle expected).summary
      | "export-at", [height, parent, dest] =>
        checkParent chain (← natural height) parent
        deliver chain store dest true
      | "export", [dest] => deliver chain store dest true
      | "read", [dest] => deliver chain store dest false
      | "status", [] => pure ()
      | _, _ => throw (IO.userError "Unknown validator command or wrong arguments.")
      return chain.summary
  | _ => throw (IO.userError "Expected init, enroll, pin or a validator store command.")

end HomotopicalEncryption.Protocol.Storage.PublicStack.ValidatorChain
