module

import Protocol.Storage.PublicStack.RoundChain
meta import Protocol.Storage.PublicStack.RoundChain

/-!
# Checkpoint and mirror size regression

From `lean/`, after building `Protocol.Storage.PublicStack.RoundChain`, run

```sh
lake env lean --run ../runtime/vertra-consensus/CheckpointLimits.lean
```

These synthetic records exercise the canonical codec and local reader only.
They require no signing keys, proof setup or network.
-/

open HomotopicalEncryption.Protocol
open Storage Storage.PublicStack
open Transfer.Owned.BoundedProof (seriesGenesis fundingView)

private def accepted (f : IO Unit) : IO Bool := do
  try
    f
    return true
  catch _ => return false

public def main : IO Unit := do
  RoundChain.checkExportSize 1048575
  if ← accepted (RoundChain.checkExportSize 1048576) then
    throw (IO.userError "One byte over the mirror limit was accepted.")
  -- In this range each additional spent ID adds ten encoded bytes.
  let mk := fun n => LedgerCheckpoint.Record.mk (fun _ => 0) fundingView.key
    { seriesGenesis with height := n, spent := Finset.range n }
  for n in [809, 810, 811] do
    let saved := mk n
    let bytes := LedgerCheckpoint.encode saved
    let allowed ← accepted (RoundChain.checkCheckpointSize saved)
    IO.println s!"checkpoint {bytes.length} bytes, allowed={allowed}"
    unless allowed == decide (bytes.length ≤ 8192) do
      throw (IO.userError "Wrong checkpoint writer bound.")
    if n == 810 && bytes.length != 8192 then
      throw (IO.userError "Test missed the exact checkpoint boundary.")
    -- Even the oversized record has its correct pin and canonical encoding.
    IO.FS.withTempDir fun dir => do
      let file := dir / "checkpoint.bin"
      let pin := LocalObjects.digestHex (Sha256.digest bytes)
      IO.FS.writeBinFile file ⟨bytes.toArray⟩
      let readable ← accepted (discard <| RoundChain.readCheckpoint file pin)
      unless readable == allowed do
        throw (IO.userError "Checkpoint reader and writer bounds disagree.")
      if bytes.length == 8192 then
        IO.FS.writeBinFile file ⟨bytes.toArray.push 0⟩
        if ← accepted (discard <| RoundChain.readCheckpoint file pin) then
          throw (IO.userError "Oversized local file was accepted.")
  IO.println "Checkpoint and mirror boundary checks passed."
