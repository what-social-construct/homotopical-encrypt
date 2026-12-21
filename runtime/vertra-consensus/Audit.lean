module

import Protocol.Consensus.RoundCertificate
meta import Protocol.Consensus.RoundCertificate
import Protocol.Consensus.RoundReplay
meta import Protocol.Consensus.RoundReplay

/-!
Replay the fixed two-candidate fault test from its signed output files.
The target files are the checked outputs of RoundNode.initSigner. This audit
reconstructs witnesses for one execution. It does not prove that a signer
flushed its journal before releasing bytes or that no other signatures exist.
-/

set_option autoImplicit false

open System (FilePath)
open HomotopicalEncryption.Protocol
open Consensus
open Evidence.TransferCodec (Bytes decodeVoteTarget encodeVoteTarget)
open Transfer.Owned.BoundedProof (readBounded)
open RoundBallot (Phase)
open RoundLock (AcceptedBlock)
open RoundReplay (Journal)
open ValidatorRegistry (Ballot)

namespace Audit

structure Event where
  round : ℕ
  phase : Phase
  output : ℕ
  id : ℕ

def Event.file (e : Event) : String :=
  s!"{e.round}-{e.phase.byte.toNat}-{e.output}-{e.id}.share"

/-- Round zero times out. Validator 0 reserves and signs its round-two
    precommit, then disconnects before that vote reaches the network. -/
def schedule : List Event :=
  let batch := fun (r : ℕ) (p : Phase) (output : ℕ) (ids : List ℕ) =>
    ids.map fun id => (⟨r, p, output, id⟩ : Event)
  batch 1 .prevote 1 [0, 1] ++ batch 1 .prevote 2 [2, 3] ++
  batch 2 .prevote 1 [0, 1, 2] ++ batch 2 .precommit 1 [0] ++
  batch 3 .prevote 2 [1, 2, 3] ++ batch 4 .prevote 2 [0, 2, 3] ++
  batch 4 .precommit 2 [0, 2, 3]

example : schedule.length = 17 := by decide

structure Observation where
  event : Event
  message : Bytes
  signature : Bytes

def verified (table : List Observation) : RoundBallot.Verified :=
  fun id msg sig => table.any fun v =>
    decide (v.event.id = id ∧ v.message = msg ∧ v.signature = sig)

variable {C : Committee ℕ}

/-- Every observed signature of this key must have its exact encoded
    message among the two possible reservations at a journal index. -/
def origins (table : List Observation) (j : Journal C 1) (id : ℕ) : Bool :=
  table.all fun v => v.event.id != id ||
    (List.range j.length).any fun r =>
      [Phase.prevote, .precommit].any fun p =>
        (RoundReplay.selected j p r).any fun x =>
          decide (RoundBallot.message? r p x.val = some v.message)

theorem origins_sound {table : List Observation} {j : Journal C 1} {id : ℕ}
    (ok : origins table j id = true) : RoundReplay.Origin (verified table) j id := by
  intro msg sig seen
  simp only [verified, List.any_eq_true, decide_eq_true_eq] at seen
  obtain ⟨v, member, same, rfl, _⟩ := seen
  have found := (List.all_eq_true.mp ok) v member
  simp only [same, bne_self_eq_false, Bool.false_or, List.any_eq_true, Option.any_eq_true,
    decide_eq_true_eq] at found
  obtain ⟨r, _, p, _, x, stored, encoded⟩ := found
  exact ⟨r, p, x, stored, encoded⟩

/-- These four concrete histories all follow the checked rules. A crash or
    missing network delivery alone does not count as equivocation. -/
def audit (C : Committee ℕ) (table : List Observation) (journals : ℕ → Journal C 1) : Bool :=
  decide (∀ id ∈ C.members, RoundReplay.replay (verified table) (journals id) = true ∧
    origins table (journals id) id = true)

theorem audit_sound {table : List Observation} {journals : ℕ → Journal C 1}
    (ok : audit C table journals = true) :
    Nonempty (RoundReplay.Trace C 1 (verified table)) := by
  have checks := of_decide_eq_true ok
  exact ⟨{
    faulty := ∅
    registered := Finset.empty_subset _
    below := by simpa [Committee.supportWeight] using C.totalWeight_pos
    journal := journals
    checked := fun id member _ => (checks id member).1
    origin := fun id member _ => origins_sound (checks id member).2 }⟩

def loadTarget (a : LocalValidator.Authority) (node : FilePath) (output : ℕ) :
    IO (AcceptedBlock a.committee 1) := do
  let bytes ← readBounded (node / s!"candidate-{output}.target") 4096
  let some t := decodeVoteTarget bytes | throw (IO.userError "Malformed checked target.")
  if h : t.proposal.committeeDigest = a.committee.digest ∧ t.proposal.epoch = a.committee.epoch ∧
      t.proposal.height = 1 ∧ t.judgment = .Valid then
    return ⟨t, ⟨h.1, h.2.1⟩, h.2.2⟩
  else throw (IO.userError "Unexpected committee, epoch, height or judgment.")

def write (path : FilePath) (bytes : Bytes) : IO Unit := IO.FS.writeBinFile path ⟨bytes.toArray⟩

def observations (a : LocalValidator.Authority) (dir : FilePath)
    (bob carol : AcceptedBlock a.committee 1) : IO (List Observation) := do
  let names := (← dir.readDir).map (·.fileName)
  unless names.size == schedule.length && schedule.all (fun e => names.contains e.file) do
    throw (IO.userError "Unexpected vote file set")
  IO.FS.withTempDir fun tmp => do
    let mut seen := #[]
    for e in schedule do
      let some entry := a.snapshot.entries[e.id]? | throw (IO.userError "Unknown signer.")
      let id :: sig ← readBounded (dir / e.file) 65 | throw (IO.userError "Missing signer byte.")
      unless id.toNat == e.id && sig.length == 64 do
        throw (IO.userError s!"Wrong signer or signature length in {e.file}")
      let x := if e.output == 1 then bob else carol
      let some msg := RoundBallot.message? e.round e.phase x.val
        | throw (IO.userError "Unsupported round.")
      write (tmp / "key") entry.key
      write (tmp / "msg") msg
      write (tmp / "sig") sig
      RoundNode.backend #["verify", (tmp / "key").toString, (tmp / "msg").toString,
        (tmp / "sig").toString]
      seen := seen.push (⟨e, msg, sig⟩ : Observation)
    return seen.toList

/-- Compare every QC byte with its canonical header and the three observed
    shares in registry order. Then apply the same weighted certificate check. -/
def certificate (dir : FilePath) (table : List Observation) (r : ℕ) (p : Phase)
    (x : AcceptedBlock C 1) : IO (List Ballot) := do
  let file := if p = .prevote then s!"{r}.qc" else "commit.qc"
  let ballots := table.filterMap fun v =>
    if v.event.round = r ∧ v.event.phase = p then some (v.event.id, v.signature) else none
  let expected := RoundCertificate.domain ++ (RoundBallot.digits 8 r).reverse ++ [p.byte] ++
    ballots.flatMap (fun b => UInt8.ofNat b.1 :: b.2)
  let bytes ← readBounded (dir / file) RoundCertificate.limit
  unless ballots.length == 3 && bytes == expected do
    throw (IO.userError s!"Certificate differs from observed votes: {file}")
  unless RoundBallot.check C 1 (verified table) r p x.val ballots do
    throw (IO.userError s!"Invalid observed certificate: {file}")
  return ballots

def journal (table : List Observation) (bob carol : AcceptedBlock C 1)
    (qc2 qc3 qc4 : List Ballot) (id : ℕ) : Journal C 1 :=
  (List.range 5).map fun r =>
    let lookup := fun (p : Phase) =>
      (table.find? fun v => decide (v.event.id = id ∧ v.event.round = r ∧ v.event.phase = p)).map
        fun v => if v.event.output == 1 then bob else carol
    { prevote := lookup .prevote
      justification := if r = 4 ∧ (lookup .prevote).isSome then some (3, qc3) else none
      precommit := (lookup .precommit).map fun v => (v, if r = 2 then qc2 else qc4) }

def run (registry : FilePath) (pin : String) (node dir : FilePath) : IO Unit := do
  let a ← LocalValidator.loadRound registry (some pin)
  let bob ← loadTarget a node 1
  let carol ← loadTarget a node 2
  unless bob.val.proposal.parentDigest = carol.val.proposal.parentDigest ∧
      bob.val.proposal.beforeStateRoot = carol.val.proposal.beforeStateRoot ∧
      bob.val.proposal.afterStateRoot ≠ carol.val.proposal.afterStateRoot do
    throw (IO.userError "Expected two distinct successors of one funded parent.")
  let table ← observations a (dir / "votes") bob carol
  let qc2 ← certificate dir table 2 .prevote bob
  let qc3 ← certificate dir table 3 .prevote carol
  let qc4 ← certificate dir table 4 .prevote carol
  discard <| certificate dir table 4 .precommit carol
  let journals := journal table bob carol qc2 qc3 qc4
  unless audit a.committee table journals do throw (IO.userError "Journal replay or origin failed.")
  for r in [3, 4] do
    let some (2, old) := RoundReplay.saved (journals 0) r
      | throw (IO.userError "Missing interrupted round-two lock.")
    unless encodeVoteTarget old.val == encodeVoteTarget bob.val do
      throw (IO.userError "Changed interrupted round-two lock.")
  IO.println s!"Reconstructed 4 vote histories and verified {table.length} shares"

end Audit

public def main (args : List String) : IO Unit := do
  let [registry, pin, node, dir] := args
    | throw (IO.userError "Expected REGISTRY PIN NODE0 AUDIT_DIR.")
  Audit.run registry pin node dir
