module

import Protocol.Storage.PublicStack.ValidatorChain
meta import Protocol.Storage.PublicStack.ValidatorChain

/-!
Entry point for the series validator. The legacy consensus launcher
points here. Run.lean serves the separate weighted certificate profile.

The same command dispatcher serves a one-shot CLI or a local parent on
standard input. The latter keeps the Lean environment loaded. Commands
always reopen the actual registry, checkpoint and archived packets.
-/

open HomotopicalEncryption.Protocol.Storage.PublicStack.ValidatorChain

private def worker : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try
      let result ← run ((line.dropEnd 1).toString.splitOn "\t")
      output.putStrLn ("ok\t" ++ result)
    catch e =>
      let reason := (e.toString.replace "\n" " ").replace "\r" " "
      output.putStrLn ("error\t" ++ reason)
    output.flush

public def main (args : List String) : IO Unit := do
  if args == ["worker"] then worker else IO.println (← run args)
