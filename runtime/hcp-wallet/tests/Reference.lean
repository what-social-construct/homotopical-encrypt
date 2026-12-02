import Protocol.Transfer.PathSignature.NativeSignSampler.CheckedRecovery

/-! Cross-check the Rust wallet against both Paper 1 Lean entry points. -/

open HomotopicalEncryption.Protocol.Transfer.PathSignature.NativeSignSampler

private def bits (path : System.FilePath) : IO (Array Bool) := do
  let text ← IO.FS.readFile path
  let mut result := #[]
  for c in text.trimAscii.toString.toList do
    match c with
    | '0' => result := result.push false
    | '1' => result := result.push true
    | _ => throw (IO.userError "Invalid test bit string")
  return result

def main (args : List String) : IO Unit := do
  let [keyPath, messagePath, ciphertextPath] := args
    | throw (IO.userError "Expected KEY MESSAGE CIPHERTEXT")
  let key ← bits keyPath
  let message ← bits messagePath
  if same : key.size = message.size then
    let A : Matrix (Fin key.size) (Fin key.size) ℤ := 1
    let k := fun (i : Fin key.size) => key[i]
    let m := fun (i : Fin key.size) => message[i.val]'(same ▸ i.isLt)
    let bytes := (← IO.FS.readBinFile ciphertextPath).data.toList
    unless bytes == ciphertextBytes A 1 0 k m do
      throw (IO.userError "Rust ciphertext differs from Lean encryption")
    unless ((CheckedRecovery.recover A 1 0 k bytes).map List.ofFn) == some message.toList do
      throw (IO.userError "Lean checked recovery failed on Rust ciphertext")
    IO.println "Rust and Lean agree on the exact ciphertext bytes and recovered bits."
  else
    throw (IO.userError "Test key and message lengths differ")
