module

import Protocol.Consensus.RoundNode
meta import Protocol.Consensus.RoundNode

/-! Local test provisioning only. The individual commands are in Node.lean.
This fixture knows all four seeds. A validator process only receives its own. -/

open HomotopicalEncryption.Protocol

public def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "Expected a new test layout.")
  let root : System.FilePath := directory
  let dir := root / "registry"
  for id in [:4] do
    Consensus.LocalValidator.enrollRound dir id (root / s!"node-{id}" / "seed").toString
  let a ← Consensus.LocalValidator.loadRound dir none
  for output in [1, 2] do
    Transfer.Owned.BoundedProof.prepareRound a.vk (root / s!"owner-{output}") a.committee.digest output
  IO.println (Storage.LocalObjects.digestHex a.committee.digest)
