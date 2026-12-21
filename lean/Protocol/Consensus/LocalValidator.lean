module

public import Protocol.Consensus.ValidatorRegistry
meta import Protocol.Consensus.ValidatorRegistry
public import Protocol.Transfer.Owned.BoundedProof
meta import Protocol.Transfer.Owned.BoundedProof
public import Protocol.Storage.LocalObjects
meta import Protocol.Storage.LocalObjects
public import Protocol.Consensus.Observation
meta import Protocol.Consensus.Observation

public section

/-! Independently evaluate a funded development spend. Weighted certificates,
the one-height fault test and the continuing chain have distinct profiles and pins.
Validator secrets and the stable vote journal are local to each signer.
A caller provisions the expected roster pin out of band. -/

namespace HomotopicalEncryption.Protocol.Consensus.LocalValidator

open System (FilePath)
open ValidatorRegistry
open Evidence.TransferCodec (Bytes encodeVoteTarget)
open Transfer.Owned.BoundedProof (readBounded Evaluation)
open Storage.LocalObjects (digestHex)

structure Authority where
  snapshot : Snapshot
  committee : Committee ℕ
  vk : Bytes
  observationKey : Option Bytes

private def keyTool (args : Array String) : IO Unit := do
  let cmd := (← IO.getEnv "VERTRA_KEYS").getD "hcp-relay-keys"
  discard <| IO.Process.run {cmd, args}

private def write (file : FilePath) (bytes : Bytes) : IO Unit :=
  IO.FS.writeBinFile file ⟨bytes.toArray⟩

private def writeNew (file : FilePath) (bytes : Bytes) : IO Unit := do
  let out ← IO.FS.Handle.mk file .writeNew
  out.write ⟨bytes.toArray⟩
  out.flush

private def verify (key message signature : Bytes) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    write (dir / "key") key
    write (dir / "msg") message
    write (dir / "sig") signature
    keyTool #["verify", (dir / "key").toString, (dir / "msg").toString, (dir / "sig").toString]

private def member (s : Snapshot) (id : ℕ) : IO Entry := do
  let some entry := s.entries[id]? | throw (IO.userError "Unknown validator ID.")
  return entry

private inductive Funding where
  | single
  | competing
  | series

private def Funding.weights : Funding → List ℕ
  | .single => [2, 2, 1, 1]
  | .competing | .series => [1, 1, 1, 1]

/-- Materialize the digest once. Returning a function-valued hash here
    would re-evaluate the entire funding profile for each requested byte. -/
private def Funding.profile (funding : Funding) (vk : Bytes) (source : Option Bytes := none) :
    Storage.Sha256.DigestBytes :=
  match funding with
  | .single => Transfer.Owned.BoundedProof.validatorProfile vk
  | .competing => Transfer.Owned.BoundedProof.roundProfile vk
  | .series =>
    let base := Transfer.Owned.BoundedProof.seriesProfile vk
    match source with
    | none => base
    | some key => Storage.Sha256.digestBytes ("VERTRA_OBSERVED_SERIES_V1".toUTF8.data.toList ++
        Storage.Sha256.key base ++ key)

private def loadRoster (funding : Funding) (dir : FilePath) : IO Authority := do
  let vk ← readBounded (dir / "vk.bin") 8192
  let mut entries : Array Entry := #[]
  for weight in funding.weights do
    let key ← readBounded (dir / s!"{entries.size}.pub") 32
    entries := entries.push ⟨key, weight⟩
  let mut source := none
  if let .series := funding then
    let path := dir / "observation.pub"
    if ← path.pathExists then
      let key ← readBounded path 32
      unless key.length == 32 && !(entries.any fun e => e.key == key) do
        throw (IO.userError "Expected a separate observation key.")
      source := some key
  let snapshot : Snapshot := ⟨Transfer.Owned.BoundedProof.fundingEpoch,
    Storage.Sha256.toHash32 (funding.profile vk source), entries.toList⟩
  let some committee := snapshot.committee? | throw (IO.userError "Invalid validator roster.")
  return ⟨snapshot, committee, vk, source⟩

/-- A possession statement never doubles as a vote. It covers the other
registrations too, so changing the verification key requires re-enrollment. -/
private def enrollFor (funding : Funding) (dir : FilePath) (id : ℕ) (secret : String) : IO Unit := do
  let a ← loadRoster funding dir
  let entry ← member a.snapshot id
  let message := a.snapshot.possession id
  IO.FS.withTempDir fun tmp => do
    write (tmp / "msg") message
    keyTool #["sign", secret, (tmp / "msg").toString, (tmp / "sig").toString]
    let signature ← readBounded (tmp / "sig") 64
    verify entry.key message signature
    writeNew (dir / s!"{id}.pop") signature

def enroll (dir : FilePath) (id : ℕ) (secret : String) : IO Unit :=
  enrollFor .single dir id secret

def enrollRound (dir : FilePath) (id : ℕ) (secret : String) : IO Unit :=
  enrollFor .competing dir id secret

def enrollSeries (dir : FilePath) (id : ℕ) (seed : String) : IO Unit :=
  enrollFor .series dir id seed

private def loadFor (funding : Funding) (dir : FilePath) (expected : Option String) : IO Authority := do
  let a ← loadRoster funding dir
  if let some pin := expected then
    unless digestHex a.committee.digest == pin do
      throw (IO.userError "Roster or owner verification key differs from the independent pin.")
  for id in [:a.snapshot.entries.length] do
    verify (← member a.snapshot id).key (a.snapshot.possession id)
      (← readBounded (dir / s!"{id}.pop") 64)
  return a

def load (dir : FilePath) (expected : Option String) : IO Authority :=
  loadFor .single dir expected

def loadRound (dir : FilePath) (expected : Option String) : IO Authority :=
  loadFor .competing dir expected

def loadSeries (dir : FilePath) (expected : Option String) : IO Authority :=
  loadFor .series dir expected

def evaluate (a : Authority) (proof cell : Bytes) (round ticks : ℕ) : IO Evaluation := do
  let backend := (← IO.getEnv "VERTRA_ZK").getD "vertra-zk"
  Transfer.Owned.BoundedProof.evaluate backend a.vk proof cell ⟨a.committee.digest, round, ticks, none⟩

/-- Reconstruct either candidate from the same independently pinned genesis.
The proposal round here is inside the block, independent of later consensus votes. -/
def evaluateRound (a : Authority) (proof cell : Bytes) (output round ticks : ℕ) : IO Evaluation := do
  unless a.snapshot.entries.map Entry.weight == Funding.competing.weights &&
      List.ofFn a.snapshot.profile == Storage.Sha256.key (Funding.competing.profile a.vk) do
    throw (IO.userError "Expected the four-key unit-weight funding profile.")
  let backend := (← IO.getEnv "VERTRA_ZK").getD "vertra-zk"
  Transfer.Owned.BoundedProof.evaluateRound backend a.vk proof cell output ⟨a.committee.digest, round, ticks, none⟩

/-- The caller has checked the prior history and its exact successor state.
Only the outer ballot can change rounds for a given series candidate. -/
def evaluateSeries (a : Authority) (proof cell : Bytes) (prior parent : TCB.Hash32)
    (state : Ledger.State ℕ ℕ) (input output : ℕ) (reading : Bytes) : IO Evaluation := do
  unless a.snapshot.entries.map Entry.weight == Funding.series.weights &&
      List.ofFn a.snapshot.profile == Storage.Sha256.key (Funding.series.profile a.vk a.observationKey) do
    throw (IO.userError "Expected the four-key unit-weight series profile.")
  let ticks ← match a.observationKey with
    | some key =>
      Observation.verify key a.committee.digest a.committee.epoch (state.height + 1)
        parent (output - 2 * state.height) cell proof reading
    | none => do
      let some text := String.fromUTF8? ⟨reading.toArray⟩ | throw (IO.userError "Invalid observation bytes.")
      let some ticks := text.toNat? | throw (IO.userError "Invalid observation ticks.")
      unless reading.length ≤ 8 && toString ticks == text do
        throw (IO.userError "Expected canonical decimal ticks.")
      pure ticks
  let backend := (← IO.getEnv "VERTRA_ZK").getD "vertra-zk"
  Transfer.Owned.BoundedProof.evaluateSeries backend a.vk proof cell prior state input output
    ⟨a.committee.digest, 0, ticks, a.observationKey.map (fun _ => reading)⟩

/-- The node directory holds one seed and all its slot reservations. The key
tool atomically reserves the slot and syncs it before emitting the signature. -/
def vote (a : Authority) (node : FilePath) (id : ℕ) (evaluation : Evaluation)
    (output : FilePath) : IO Unit := do
  let entry ← member a.snapshot id
  let p := evaluation.target.proposal
  let slot := node / s!"{digestHex p.committeeDigest}-{p.epoch}-{p.height}-{p.round}-{p.phase}.vote"
  let message := encodeVoteTarget evaluation.target
  IO.FS.withTempDir fun tmp => do
    write (tmp / "msg") message
    write (tmp / "pub") entry.key
    keyTool #["vote", (node / "seed").toString, (tmp / "pub").toString, (tmp / "msg").toString,
      slot.toString, (tmp / "sig").toString]
    let signature ← readBounded (tmp / "sig") 64
    verify entry.key message signature
    writeNew output (UInt8.ofNat id :: signature)
  IO.println (digestHex p.afterStateRoot)

/-- In this four-key profile a certificate consists of ordered 65-byte shares.
There is no proposer-supplied target, judgment, weight or committee size. -/
def checkCertificate (a : Authority) (evaluation : Evaluation) (certificate : Bytes) : IO Unit := do
  let mut votes : Array Ballot := #[]
  for share in certificate.toChunks 65 do
    let id :: sig := share | throw (IO.userError "Empty ballot.")
    unless sig.length == 64 do throw (IO.userError "Truncated ballot.")
    if let some last := votes.back? then
      unless last.1 < id.toNat do throw (IO.userError "Duplicate or unordered validator ID.")
    votes := votes.push (id.toNat, sig)
  unless checkSupport a.committee evaluation.target votes.toList do
    throw (IO.userError "Expected registered support strictly above two thirds for the pinned epoch.")
  let message := encodeVoteTarget evaluation.target
  for (id, signature) in votes do
    verify (← member a.snapshot id).key message signature

end HomotopicalEncryption.Protocol.Consensus.LocalValidator
