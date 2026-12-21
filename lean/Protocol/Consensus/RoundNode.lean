module

public import Protocol.Consensus.LocalValidator
meta import Protocol.Consensus.LocalValidator

public section

/-!
# Independent admission of two competing spends at height one

The inner packet is fixed before consensus. A later proposer carries the exact
same target, including that packet's original round, on a new outer ballot.
The Rust signer pins both checked targets when creating its durable state.
-/

namespace HomotopicalEncryption.Protocol.Consensus.RoundNode

open System (FilePath)
open LocalValidator (Authority loadRound evaluateRound enrollRound)
open Evidence.TransferCodec (Bytes encodeVoteTarget)
open Storage.LocalObjects (digestHex)
open Transfer.Owned.BoundedProof (Evaluation readBounded prepareRound)

def natural (s : String) : IO ℕ := do
  let some n := s.toNat? | throw (IO.userError "Expected a nonnegative integer.")
  return n

def roster (a : Authority) : Bytes := a.snapshot.entries.flatMap (·.key)

def backend (args : Array String) : IO Unit := do
  let cmd := (← IO.getEnv "VERTRA_KEYS").getD "hcp-relay-keys"
  discard <| IO.Process.run {cmd, args}

/-- Retain the checked cell for the archive instead of reopening an input path. -/
structure Candidate where
  output : ℕ
  cell : Bytes
  result : Evaluation

def check (a : Authority) (output : ℕ) (proof cell : Bytes) (ticks : ℕ) : IO Candidate := do
  unless output = 1 ∨ output = 2 do throw (IO.userError "Unknown funded output.")
  let e ← evaluateRound a proof cell output 0 ticks
  unless e.target.judgment = .Valid do
    throw (IO.userError "Only a Valid judgment can enter two-phase voting.")
  return ⟨output, cell, e⟩

def proposed (a : Authority) (dir : FilePath) (output ticks : ℕ) : IO Candidate := do
  let cell ← readBounded (dir / "cell") 128
  check a output (← readBounded (dir / s!"{output}.proof") 264) cell ticks

def initSigner (a : Authority) (node : FilePath) (id : ℕ) (dir : FilePath) (ticks : ℕ) :
    IO Unit :=
  -- Keep both advertised target files and the signed reservation together
  -- across competing provisioning attempts. The Rust helper also takes
  -- the narrower round.lock shared by votes and timeouts.
  Storage.LocalObjects.withWriter node do
    if ← (node / "round.state").pathExists then
      throw (IO.userError "Cannot replace an initialized round signer.")
    let one ← proposed a dir 1 ticks
    let two ← proposed a dir 2 ticks
    let pin := digestHex a.committee.digest
    for c in [one, two] do
      Storage.LocalObjects.writeAtomically (node / s!"candidate-{c.output}.target")
        (encodeVoteTarget c.result.target)
    IO.FS.withTempDir fun tmp => do
      let keys := tmp / "roster"
      IO.FS.writeBinFile keys ⟨(roster a).toArray⟩
      backend #["round-init", node.toString, toString id, pin, keys.toString]
    for c in [one, two] do
      IO.println s!"{c.output} {digestHex c.result.target.proposal.afterStateRoot}"

/-- These commands create the independent unit-weight registry. All four
possession signatures cover the verifier key, funding catalog and roster. -/
def run (args : List String) : IO Unit := do
  match args with
  | ["enroll", dir, id, seed] => enrollRound dir (← natural id) seed
  | ["pin", dir] => IO.println (digestHex (← loadRound dir none).committee.digest)
  | ["prepare", dir, pin, owner, output] =>
    let a ← loadRound dir (some pin)
    prepareRound a.vk owner a.committee.digest (← natural output)
  | ["init", dir, pin, node, id, proposals, ticks] =>
    initSigner (← loadRound dir (some pin)) node (← natural id) proposals (← natural ticks)
  | _ => throw (IO.userError "Expected enroll, pin, prepare or init for the round profile.")

end HomotopicalEncryption.Protocol.Consensus.RoundNode
