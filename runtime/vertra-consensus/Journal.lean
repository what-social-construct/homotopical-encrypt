module

import Protocol.Consensus.RoundCertificate
meta import Protocol.Consensus.RoundCertificate
import Protocol.Consensus.RoundOpportunity
meta import Protocol.Consensus.RoundOpportunity

/-!
Replay a captured signer schedule. Funded runs use independently pinned
series registration and keys. The standalone fixture and unpinned shared
runs use synthetic targets with real signatures. The checks cover reservations,
observed ballots and lock status, not completeness of physical logs.
-/

set_option autoImplicit false

open System (FilePath)
open HomotopicalEncryption.Protocol
open Consensus
open Evidence.TransferCodec (Bytes decodeVoteTarget encodeVoteTarget)
open Transfer.Owned.BoundedProof (readBounded)
open RoundBallot (Phase)
open ValidatorRegistry (Ballot)

namespace JournalTest

inductive Mode where
  | original
  | entry (pin : String)
  | catchup (pin : String)
  | stair (pin : String)
  | shared (expected : Option String)
  | expired (expected : Option String)

def Mode.pin : Mode → Option String
  | .entry p | .catchup p | .stair p => some p
  | .shared p | .expired p => p
  | .original => none

def Mode.last : Mode → ℕ
  | .entry _ => 4
  | .expired _ => 6
  | _ => 5

def Mode.required : Mode → List Bytes
  | .original => [[0, 1, 1, 1], [0, 5, 1, 1], [0, 6, 6, 2]]
  | .entry _ => [[0, 3, 1, 1], [0, 4, 1, 1], [0, 5, 5, 2], [1, 4, 3, 2]]
  | .catchup _ | .stair _ =>
    [[0, 3, 1, 1], [0, 5, 1, 1], [0, 6, 6, 2],
     [1, 3, 3, 2], [1, 4, 3, 2], [1, 5, 3, 2],
     [2, 3, 0, 0], [2, 4, 0, 0], [2, 5, 0, 0]]
  | .shared _ =>
    [[0, 3, 1, 1], [0, 4, 1, 1], [0, 5, 1, 1], [0, 6, 6, 2],
     [1, 4, 3, 2], [1, 5, 3, 2], [2, 5, 0, 0]]
  | .expired _ =>
    [[0, 3, 1, 1], [0, 4, 1, 1], [0, 5, 1, 1], [0, 6, 1, 1], [0, 7, 7, 2],
     [1, 4, 3, 2], [1, 5, 3, 2], [1, 6, 3, 2], [1, 7, 7, 2],
     [2, 5, 0, 0], [2, 6, 0, 0], [2, 7, 7, 2]]

/-- In the two shared-timer runs, the same setup quorums reach only
signers 0 and 1 respectively. In the expired case, signer 1 also prevotes
slot 2 in round five. There is no round-five precommit in that run. -/
def sharedRows (last : ℕ) : Bytes :=
  (List.range 4).flatMap fun i =>
    (List.range (last + 1)).flatMap fun r =>
      if r = 0 then [if i < 3 then 1 else 0, if i = 0 then 1 else 0]
      else if r = 2 then [if i > 0 then 2 else 0, if i = 1 then 2 else 0]
      else if r = last ∧ i < 3 then [2, 2]
      else if r = 5 ∧ i = 1 then [2, 0]
      else [0, 0]

-- In the seven-turn layout signer 1's round-five row is at bytes 24–25.
example : (sharedRows 5).length = 48 ∧ (sharedRows 6).length = 56 := by decide
example : (sharedRows 6).set 24 0 ≠ sharedRows 6 := by decide
example : (sharedRows 6).set 25 2 ≠ sharedRows 6 := by decide

def synthetic : Committee ℕ where
  digest := fun _ => 0x11
  epoch := 1
  members := Finset.range 4
  votingWeight := fun _ => 1
  members_nonempty := ⟨0, by simp⟩
  member_weight_pos := by intros; decide

abbrev Block (C : Committee ℕ) := RoundLock.AcceptedBlock C 1
abbrev History (C : Committee ℕ) := RoundReplay.Journal C 1

def loadTarget (C : Committee ℕ) (dir : FilePath) (slot : ℕ) : IO (Block C) := do
  let raw ← readBounded (dir / s!"candidate-{slot}.target") 4096
  let some t := decodeVoteTarget raw | throw (IO.userError "Malformed journal target")
  if h : t.proposal.committeeDigest = C.digest ∧ t.proposal.epoch = C.epoch ∧
      t.proposal.height = 1 ∧ t.judgment = .Valid then
    return ⟨t, ⟨h.1, h.2.1⟩, h.2.2⟩
  else throw (IO.userError "Unexpected journal target")

variable {C : Committee ℕ}

def candidate (a b : Block C) (slot : UInt8) : IO (Block C) :=
  match slot with
  | 1 => pure a
  | 2 => pure b
  | _ => throw (IO.userError "Unknown slot")

structure Observation where
  id : ℕ
  round : ℕ
  phase : Phase
  message : Bytes
  signature : Bytes

/-- Each independent observation is a round/phase/slot triple and the original
    65-byte signer output. Reconstruct the exact outer message in Lean. -/
def observe (root : FilePath) (keys : List Bytes) (last count : ℕ) (a b : Block C) :
    IO (Array Observation) := do
  let raw ← readBounded (root / "observed.bin") (count * 68)
  unless raw.length == count * 68 do throw (IO.userError "Incomplete observation table")
  IO.FS.withTempDir fun tmp => do
    let mut table : Array Observation := #[]
    for record in raw.toChunks 68 do
      let r :: p :: slot :: id :: sig := record | throw (IO.userError "Malformed observation")
      unless r.toNat ≤ last && p < 2 && id < 4 && sig.length == 64 do
        throw (IO.userError "Invalid observed ballot")
      let phase := if p == 0 then Phase.prevote else Phase.precommit
      if table.any (fun v => v.id == id.toNat && v.round == r.toNat && decide (v.phase = phase)) then
        throw (IO.userError "Duplicate observed step")
      let x ← candidate a b slot
      let some msg := RoundBallot.message? r.toNat phase x.val
        | throw (IO.userError "Unencodable observed ballot")
      let some key := keys[id.toNat]? | throw (IO.userError "Unregistered voter")
      IO.FS.writeBinFile (tmp / "key") ⟨key.toArray⟩
      IO.FS.writeBinFile (tmp / "msg") ⟨msg.toArray⟩
      IO.FS.writeBinFile (tmp / "sig") ⟨sig.toArray⟩
      RoundNode.backend #["verify", (tmp / "key").toString,
        (tmp / "msg").toString, (tmp / "sig").toString]
      table := table.push ⟨id.toNat, r.toNat, phase, msg, sig⟩
    return table

/-- Only the peer's canonical three-share layout occurs in this run. -/
def certificate (path : FilePath) (phase : Phase) (turns : ℕ) : IO (ℕ × List Ballot) := do
  let domain := RoundCertificate.domain
  let data ← readBounded path (domain.length + 9 + 195)
  let r := ((data.drop domain.length).take 8).foldl (fun n b => 256 * n + b.toNat) 0
  let header := domain ++ (RoundBallot.digits 8 r).reverse ++ [phase.byte]
  unless r < turns && data.take header.length == header && data.length == header.length + 195 do
    throw (IO.userError "Invalid journal certificate header or size")
  let votes ← ((data.drop header.length).toChunks 65).mapM fun share => do
    let id :: sig := share | throw (IO.userError "Missing signer")
    pure (id.toNat, sig)
  return (r, votes)

/-- Rows are indexed by validator then round. Two bytes select the reserved
    prevote and precommit, where zero means silence. Evidence comes from disk
    even for a reservation that has since been superseded. -/
def history (node : FilePath) (a b : Block C) (slots : Bytes) : IO (History C) := do
  let mut rows : Array (RoundReplay.Row C 1) := #[]
  let turns := slots.length / 2
  for pair in slots.toChunks 2 do
    let [pv, pc] := pair | throw (IO.userError "Malformed reservation row")
    let r := rows.size
    let mut row : RoundReplay.Row C 1 := {}
    if pv != 0 then
      let file := node / s!"switch-1-{r}-{pv.toNat}.qc"
      let proof ← if ← file.pathExists then some <$> certificate file .prevote turns else pure none
      row := { row with prevote := some (← candidate a b pv), justification := proof }
    if pc != 0 then
      let (k, votes) ← certificate (node / s!"lock-1-{r}-{pc.toNat}.qc") .prevote turns
      unless k == r do throw (IO.userError "Wrong backing round")
      row := { row with precommit := some (← candidate a b pc, votes) }
    rows := rows.push row
  return rows.toList

/-- The checkpoint names a prefix of completed rounds. A prevote alone
    leaves the prior lock in effect. A zero round tag represents no lock. -/
def compareLock (j : History C) (a b : Block C) (cutoff tag slot : UInt8) : IO Unit := do
  let r := cutoff.toNat
  let (offer, proof) := RoundOpportunity.offer j r a
  match RoundReplay.saved j r with
  | none =>
    unless tag == 0 && slot == 0 && proof.isNone do throw (IO.userError "Unexpected lock")
  | some (k, x) =>
    let expected := encodeVoteTarget (← candidate a b slot).val
    let some (_, backing) := (RoundReplay.row j k).precommit
      | throw (IO.userError "Missing precommit row")
    unless tag.toNat == k + 1 && encodeVoteTarget x.val == expected &&
        encodeVoteTarget offer.val == expected && proof == some (k, backing) do
      throw (IO.userError "Saved lock or offer differs from signer evidence")

def run (root : FilePath) (mode : Mode) : IO Unit := do
  let last := mode.last
  let (turns, count) := match mode with
    | .expired _ => (7, 15)
    | _ => (6, 14)
  let width := 2 * turns
  -- Use the keys from the snapshot checked against the pin, without reopening
  -- the registry between registration and signature verification.
  let (committee, keys) ← match mode.pin with
    | some expected => do
      let auth ← LocalValidator.loadSeries (root / "registry") (some expected)
      pure (auth.committee, auth.snapshot.entries.map (·.key))
    | none => do
      let keys ← (List.range 4).mapM fun id => readBounded (root / s!"{id}.pub") 32
      pure (synthetic, keys)
  let a ← loadTarget committee (root / "node0") 1
  let b ← loadTarget committee (root / "node0") 2
  unless encodeVoteTarget a.val != encodeVoteTarget b.val do throw (IO.userError "Identical targets")
  let table ← observe root keys last count a b
  let verified : RoundBallot.Verified := fun id msg sig =>
    table.any fun v => v.id == id && v.message == msg && v.signature == sig
  let slots ← readBounded (root / "rows.bin") (4 * width)
  unless slots.length == 4 * width && (slots.filter (· != 0)).length == table.size do
    throw (IO.userError "Incomplete reservation matrix")
  match mode with
  | .shared _ | .expired _ =>
    unless slots == sharedRows last do throw (IO.userError "Unexpected shared-timer reservations")
  | _ => pure ()
  let mut journals := #[]
  for id in [:4] do
    let j ← history (root / s!"node{id}") a b ((slots.drop (width * id)).take width)
    unless RoundReplay.replay verified j do
      throw (IO.userError s!"RoundReplay rejected validator {id}")
    journals := journals.push j
  for v in table do
    let some j := journals[v.id]? | throw (IO.userError "Missing journal")
    let some x := RoundReplay.selected j v.phase v.round | throw (IO.userError "Unreserved ballot")
    unless RoundBallot.message? v.round v.phase x.val == some v.message do
      throw (IO.userError "Ballot differs from original reservation")
  let locks ← readBounded (root / "locks.bin") (4 * (turns + 1) * 4)
  let checks := locks.toChunks 4
  if mode.pin.isSome then
    for v in table do
      -- Only the expired schedule has a failed turn with a ballot.
      -- sharedRows above also fixes its slot and forbids a precommit.
      let lone := last == 6 && v.round == 5 && v.id == 1 && v.phase == .prevote
      unless v.round == 0 || v.round == 2 || v.round == last || lone do
        throw (IO.userError "Unexpected ballot in a failed turn")
  unless mode.required.all (fun checkpoint => checks.contains checkpoint) do
    throw (IO.userError "Missing lock transition")
  if let .stair _ := mode then
    -- Before the second jump, signer 0 still has its round-zero lock.
    unless checks.contains [0, 4, 1, 1] do
      throw (IO.userError "Missing lock at the intermediate turn")
  for check in checks do
    let [id, cutoff, tag, slot] := check | throw (IO.userError "Invalid lock checkpoint")
    let some j := journals[id.toNat]? | throw (IO.userError "Unknown checkpoint signer")
    unless cutoff.toNat ≤ turns do throw (IO.userError "Unexpected journal prefix")
    compareLock j a b cutoff tag slot
  let dir := root / "node0" / "decision-1"
  unless (← readBounded (dir / "slot") 1) == [50] do throw (IO.userError "Unexpected decision")
  for (name, phase) in [("prevote", Phase.prevote), ("precommit", Phase.precommit)] do
    let (r, votes) ← certificate (dir / s!"{name}.qc") phase turns
    unless r == last && RoundBallot.check committee 1 verified r phase b.val votes do
      throw (IO.userError "Invalid decision certificate")
  let some original := journals[0]? | throw (IO.userError "Missing first journal")
  let finalRow := RoundReplay.row original last
  unless finalRow.justification.map Prod.fst == some 2 do
    throw (IO.userError "Expected the intervening round-two certificate")
  let some (_, backing) := finalRow.precommit | throw (IO.userError "Missing final backing")
  IO.println s!"RoundReplay checked {journals.size} journals and {table.size} ballots"
  -- Even after a later precommit, replay must inspect the old switch.
  for fault in ["missing", "replaced"] do
    let j ← history (root / fault) a b (slots.take width)
    let evidence := (RoundReplay.row j last).justification
    unless evidence == (if fault == "missing" then none else some (last, backing)) do
      throw (IO.userError "Unexpected fault fixture")
    if RoundReplay.replay verified j then
      throw (IO.userError s!"Replay accepted {fault} switch evidence")
  IO.println "Rejected missing and replaced switch evidence"

end JournalTest

public def main : List String → IO Unit
  | [root] => JournalTest.run root .original
  | ["--entry", root, pin] => JournalTest.run root (.entry pin)
  | ["--catchup", root, pin] => JournalTest.run root (.catchup pin)
  | ["--stair", root, pin] => JournalTest.run root (.stair pin)
  | ["--shared", root] => JournalTest.run root (.shared none)
  | ["--expired", root] => JournalTest.run root (.expired none)
  | ["--shared", root, pin] => JournalTest.run root (.shared (some pin))
  | ["--expired", root, pin] => JournalTest.run root (.expired (some pin))
  | _ => throw (IO.userError "Expected ROOT, {--entry|--catchup|--stair} ROOT PIN or {--shared|--expired} ROOT [PIN]")
