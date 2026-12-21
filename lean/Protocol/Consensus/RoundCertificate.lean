module

public import Protocol.Consensus.RoundBallot
meta import Protocol.Consensus.RoundBallot
public import Protocol.Consensus.RoundNode
meta import Protocol.Consensus.RoundNode

public section

/-!
# Independent verification of two-phase certificates

Both quorums refer to the same consensus round and the same reconstructed
target. The wire contains no claimed weights or trusted verification result.
The external backend receives the registered key and the Lean encoder's bytes.
-/

namespace HomotopicalEncryption.Protocol.Consensus.RoundCertificate

open System (FilePath)
open Evidence.TransferCodec (Bytes)
open RoundBallot (Phase)
open ValidatorRegistry (Ballot)
open LocalValidator (Authority)
open Transfer.Owned.BoundedProof (readBounded)

def domain := "VERTRA_QC_V1".toUTF8.data.toList
def limit := domain.length + 9 + 4 * 65

structure Pair where
  prevote : Bytes
  precommit : Bytes

def readPair (dir : FilePath) : IO Pair := do
  return ⟨← readBounded (dir / "prevote.qc") limit, ← readBounded (dir / "precommit.qc") limit⟩

/-- Store the two certificates together for atomic replacement on retry. -/
def Pair.encode (p : Pair) : Bytes :=
  Storage.CoupledCodec.frame p.prevote p.precommit

def fromFile (path : FilePath) : IO Pair := do
  let bytes ← readBounded path (3 * limit + 1)
  let some (first, rest) := Storage.CoupledCodec.parseFrame bytes
    | throw (IO.userError "Malformed commit evidence.")
  let p : Pair := ⟨first, rest⟩
  unless p.encode == bytes do throw (IO.userError "Noncanonical commit evidence.")
  return p

private def parse (phase : Phase) (bytes : Bytes) : IO (ℕ × List Ballot) := do
  let body := bytes.drop domain.length
  let round := (body.take 8).foldl (fun n b => 256 * n + b.toNat) 0
  let header := domain ++ (RoundBallot.digits 8 round).reverse ++ [phase.byte]
  let shares := bytes.drop header.length
  unless bytes.take header.length == header && (shares.length == 195 || shares.length == 260) do
    throw (IO.userError "Expected three or four complete shares in the requested phase.")
  let mut votes := #[]
  for share in shares.toChunks 65 do
    let id :: sig := share | throw (IO.userError "Missing signer.")
    votes := votes.push (id.toNat, sig)
  return (round, votes.toList)

private def write (file : FilePath) (bytes : Bytes) : IO Unit :=
  IO.FS.writeBinFile file ⟨bytes.toArray⟩

private def verifyPhase (a : Authority) (height : ℕ) (target : VoteTarget) (round : ℕ)
    (phase : Phase) (votes : List Ballot) : IO Unit := do
  let some msg := RoundBallot.message? round phase target
    | throw (IO.userError "Round exceeds the wire bound.")
  IO.FS.withTempDir fun tmp => do
    write (tmp / "message") msg
    let mut verified : Array (ℕ × Bytes × Bytes) := #[]
    for (id, sig) in votes do
      let some entry := a.snapshot.entries[id]? | throw (IO.userError "Unknown round signer.")
      write (tmp / "key") entry.key
      write (tmp / "sig") sig
      RoundNode.backend #["verify", (tmp / "key").toString, (tmp / "message").toString,
        (tmp / "sig").toString]
      verified := verified.push (id, msg, sig)
    let observed := fun id bytes sig => verified.contains (id, bytes, sig)
    unless RoundBallot.check a.committee height observed round phase target votes do
      throw (IO.userError "Invalid target or unordered, duplicate or insufficient support.")

/-- The caller derives the height from the verified prefix. Neither ballot
    supplies the height at which the reader intends to append. -/
def verifyAt (a : Authority) (height : ℕ) (target : VoteTarget) (pair : Pair) : IO ℕ := do
  let (r, prevotes) ← parse .prevote pair.prevote
  let (s, precommits) ← parse .precommit pair.precommit
  unless r == s do throw (IO.userError "Prevote and precommit rounds differ.")
  verifyPhase a height target r .prevote prevotes
  verifyPhase a height target r .precommit precommits
  return r

/-- Preserve the original one-height reader's admission policy. -/
def verify (a : Authority) (target : VoteTarget) (pair : Pair) : IO ℕ :=
  verifyAt a 1 target pair

end HomotopicalEncryption.Protocol.Consensus.RoundCertificate
