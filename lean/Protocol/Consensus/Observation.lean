module

public import Protocol.Consensus.RoundBallot
meta import Protocol.Consensus.RoundBallot
public import Axioms.SpectralV1
meta import Axioms.SpectralV1
public import Protocol.Storage.Sha256
meta import Protocol.Storage.Sha256

public section

/-! # Authentication of a supplied Vertra spectral observation

The detached Ed25519 statement covers both candidate proof hashes. Admission
checks each slot against the same packet. A replica can check the chosen slot
from the archive without the discarded proof. The source key and checkpoint
come from local policy. SpectralV1 separately determines the judgment.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.Observation

open Evidence.TransferCodec (Bytes)
open Storage

private def tag : Bytes :=
  ("VERTRA_OBSERVATION_V1" ++ Axioms.SpectralV1.profile).toUTF8.data.toList

/-- Tag, two uint64 values, two pins, three digests, uint32 ticks, signature. -/
def size : ℕ := tag.length + 2 * 8 + 5 * 32 + 4 + 64

private def authenticate (key body signature : Bytes) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let cmd := (← IO.getEnv "VERTRA_KEYS").getD "hcp-relay-keys"
    let pub := dir / "key"
    let msg := dir / "body"
    let sig := dir / "signature"
    IO.FS.writeBinFile pub ⟨key.toArray⟩
    IO.FS.writeBinFile msg ⟨body.toArray⟩
    IO.FS.writeBinFile sig ⟨signature.toArray⟩
    discard <| IO.Process.run {cmd, args := #["verify", pub.toString, msg.toString, sig.toString]}

/-- The parent is the checkpoint digest, with 32 zero bytes at genesis.
The caller supplies a candidate slot (1 or 2), not the ledger output ID. -/
def verify (key : Bytes) (committee : TCB.Hash32) (epoch height : ℕ) (parent : TCB.Hash32)
    (slot : ℕ) (cell proof packet : Bytes) : IO ℕ := do
  unless key.length == 32 && packet.length == size && !cell.isEmpty && cell.length ≤ 128 &&
      !proof.isEmpty && proof.length ≤ 264 do
    throw (IO.userError "Invalid observation key, packet or candidate size.")
  unless (slot == 1 || slot == 2) && epoch < 2 ^ 64 && 0 < height && height < 2 ^ 64 do
    throw (IO.userError "Invalid observation slot, epoch or height.")
  let prior := List.ofFn parent
  unless height != 1 || prior == List.replicate 32 0 do
    throw (IO.userError "Expected a zero observation parent at genesis.")
  let expected := tag ++ (RoundBallot.digits 8 epoch).reverse ++ (RoundBallot.digits 8 height).reverse
    ++ List.ofFn committee ++ prior ++ Sha256.key (Sha256.digestBytes cell)
  let proofHash := (packet.drop (expected.length + 32 * (slot - 1))).take 32
  unless packet.take expected.length == expected && proofHash == Sha256.key (Sha256.digestBytes proof) do
    throw (IO.userError "Observation context, cell or selected proof differs.")
  let ticks := ((packet.drop (size - 68)).take 4).foldl (fun n b => n * 256 + b.toNat) (0 : ℕ)
  unless ticks < 10 ^ 8 do throw (IO.userError "Observation ticks exceed the decimal input bound.")
  authenticate key (packet.take (size - 64)) (packet.drop (size - 64))
  return ticks

end HomotopicalEncryption.Protocol.Consensus.Observation
