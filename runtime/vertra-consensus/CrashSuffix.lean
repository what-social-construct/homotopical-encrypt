module

import Protocol.Storage.PublicStack.ValidatorChain
meta import Protocol.Storage.PublicStack.ValidatorChain

/-!
Test-only process interruption at the active history replacement.
The production worker has no interruption flags. An exit bypasses normal
exception unwinding. The probe exercises the identical exit points with a
flushed marker in place of the tip write.
-/

open HomotopicalEncryption.Protocol.Storage.PublicStack.ValidatorChain

private def interrupt (point : String) (activate : IO Unit) : IO Unit := do
  if point == "before" then IO.Process.exit 81
  activate
  IO.Process.exit 82

private def mark (line : String) : IO Unit := do
  let output ← IO.getStdout
  output.putStrLn line
  output.flush

public def main (args : List String) : IO Unit := do
  let point :: rest := args | throw (IO.userError "Missing interruption point.")
  unless point == "before" || point == "after" do
    throw (IO.userError "Expected before or after.")
  match rest with
  | ["probe"] =>
    try interrupt point (mark "activated")
    finally mark "unwound"
  | [registry, committee, store, prior, token, bundle, target] =>
    discard <| withCheckedSuffix registry committee store prior token bundle target (interrupt point)
  | _ => throw (IO.userError "Expected probe or the arguments of restore-suffix.")
