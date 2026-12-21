module

public import Protocol.Routing.BucketPath
meta import Protocol.Routing.BucketPath
public import Protocol.Storage.LocalObjects
meta import Protocol.Storage.LocalObjects

public section

/-! Local binary-pipe transport and the signed handoffs used by the TCP runner.
The planner checks signed advertisements using
independently supplied Ed25519 public keys and the supplied-route verifier.
Each process receives the approved route pin through local configuration.
The recipient verifies the ledger history pin separately, after delivery.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Routing.LocalRelay

open System (FilePath)
open TCB.PrimitiveChecks (Bytes SignatureVerifier)
open Storage.LocalObjects (digestHex)
open BucketPath (messageFor pack? unpack?)

private def readPublic (file : FilePath) : IO Bytes := do
  let key ← IO.FS.readBinFile file
  unless key.size == 32 do throw (IO.userError "Expected a 32-byte Ed25519 public key.")
  return key.data.toList

private def keys (args : Array String) : IO Unit := do
  let command := (← IO.getEnv "HCP_RELAY_KEYS").getD "hcp-relay-keys"
  discard <| IO.Process.run { cmd := command, args }

private def verifySignature (publicKey message signature : Bytes) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let pub := dir / "public"
    let msg := dir / "message"
    let sig := dir / "signature"
    IO.FS.writeBinFile pub ⟨publicKey.toArray⟩
    IO.FS.writeBinFile msg ⟨message.toArray⟩
    IO.FS.writeBinFile sig ⟨signature.toArray⟩
    keys #["verify", pub.toString, msg.toString, sig.toString]

/-- Also check the generated signature against the configured public identity. -/
private def sign (secret : String) (publicKey message : Bytes) : IO Bytes :=
  IO.FS.withTempDir fun dir => do
    let msg := dir / "message"
    let sig := dir / "signature"
    IO.FS.writeBinFile msg ⟨message.toArray⟩
    keys #["sign", secret, msg.toString, sig.toString]
    let signature := (← IO.FS.readBinFile sig).data.toList
    verifySignature publicKey message signature
    return signature

private def port (peer cap : String) : IO (Option Port) := do
  match peer, cap with
  | "-", "-" => return none
  | "-", _ | _, "-" => throw (IO.userError "Supply both the peer and capability, or two dashes.")
  | _, _ => return some ⟨← readPublic peer, cap.toUTF8.data.toList⟩

private def writeRoute (file : FilePath) (bytes : Bytes) : IO Unit := do
  let out ← IO.FS.Handle.mk file .writeNew
  try
    out.write ⟨bytes.toArray⟩
    out.flush
  catch error =>
    IO.FS.removeFile file
    throw error

private def advertise (session : String) (epoch : Nat) (pub secret prev inCap next outCap file : String) :
    IO Unit := do
  let issuer ← readPublic pub
  let statement : Advertisement := ⟨issuer, session.toUTF8.data.toList, epoch,
    ← port prev inCap, ← port next outCap⟩
  let signature ← sign secret issuer statement.signingBytes
  writeRoute file (RouteFile.encode [⟨statement, signature⟩])

/-- Verify each ad against the public key supplied for its path position. Keep
the exact verified triples for the pure signature predicate in `checkRoute`. -/
private def plan (session : String) (epoch : Nat) (file : FilePath) (pairs : List String) : IO Unit := do
  let mut path := #[]
  let mut ads := #[]
  let mut verified : Array (Bytes × Bytes × Bytes) := #[]
  for pair in pairs.toChunks 2 do
    let [pub, adFile] := pair | throw (IO.userError "Expected public-key and advertisement pairs.")
    let publicKey ← readPublic pub
    let some [ad] := RouteFile.decode (← IO.FS.readBinFile adFile).data.toList
      | throw (IO.userError "Expected one canonical signed advertisement.")
    let message := ad.statement.signingBytes
    verifySignature publicKey message ad.signature
    path := path.push publicKey
    ads := ads.push ad
    verified := verified.push (publicKey, message, ad.signature)
  let backend : SignatureVerifier Bytes := ⟨fun key msg sig => verified.contains (key, msg, sig)⟩
  let registry := BucketPath.registry path.toList
  unless checkRoute backend registry session.toUTF8.data.toList epoch path.toList ads.toList do
    throw (IO.userError "The signed advertisements do not approve the supplied route and scope.")
  let route := RouteFile.encode ads.toList
  writeRoute file route
  IO.println (digestHex (Storage.Sha256.digest route))

private def unpackHop (packet : ByteArray) (pin : Storage.Sha256.DigestBytes) (edge : Nat)
    (sender : Bytes) : IO ByteArray := do
  let some (signature, payload) := unpack? packet
    | throw (IO.userError "Expected a signed handoff carrying a nonempty payload.")
  verifySignature sender (messageFor pin edge payload) signature
  return payload

private def matchesCapability (port : Option Port) (label : String) : Bool :=
  match port with
  | none => label == "-"
  | some p => label != "-" && p.capability == label.toUTF8.data.toList

private def hop (file : FilePath) (expected : String) (slot : Nat) (pub secret : String)
    (links : Option (String × String) := none) :
    IO Unit := do
  let route := (← IO.FS.readBinFile file).data.toList
  let pin := Storage.Sha256.digestBytes route
  unless digestHex (Storage.Sha256.toHash32 pin) == expected do throw (IO.userError "Route pin mismatch.")
  let some ads := RouteFile.decode route | throw (IO.userError "Invalid route encoding.")
  let some ad := ads[slot]? | throw (IO.userError "Position outside the approved route.")
  let self ← readPublic pub
  unless self == ad.statement.issuer do throw (IO.userError "Wrong relay at this position.")
  if let some (incoming, outgoing) := links then
    unless matchesCapability ad.statement.incoming incoming &&
        matchesCapability ad.statement.outgoing outgoing do
      throw (IO.userError "The configured endpoints do not match the approved handoffs.")
  unless ad.statement.outgoing.isNone == (secret == "-") do
    throw (IO.userError "A forwarding relay needs its signing key. Use a dash at the recipient.")
  let input ← (← IO.getStdin).readBinToEnd
  let payload ← match ad.statement.incoming with
    | some incoming => unpackHop input pin (slot - 1) incoming.peer
    | none => pure input
  if payload.isEmpty then throw (IO.userError "Missing bucket payload.")
  let output ← match ad.statement.outgoing with
    | none => pure payload
    | some _ => do
      let sig ← sign secret self (messageFor pin slot payload)
      let some packet := pack? sig payload
        | throw (IO.userError "Invalid signature width or missing payload.")
      pure packet
  let out ← IO.getStdout
  out.write output
  out.flush

private def natural (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Expected a nonnegative integer.")
  return n

def run (args : List String) : IO Unit := do
  match args with
  | ["advertise", session, epoch, pub, secret, prev, inCap, next, outCap, file] =>
    advertise session (← natural epoch) pub secret prev inCap next outCap file
  | "plan" :: session :: epoch :: file :: pairs => plan session (← natural epoch) file pairs
  | ["hop", route, pin, index, pub, secret] => hop route pin (← natural index) pub secret
  | ["tcp-hop", route, pin, index, pub, secret, incoming, outgoing] =>
    hop route pin (← natural index) pub secret (some (incoming, outgoing))
  | _ => throw (IO.userError
      "Use advertise SESSION EPOCH PUB SECRET PREV IN_CAP NEXT OUT_CAP NEW_AD, plan SESSION EPOCH NEW_ROUTE (PUB AD)..., hop ROUTE PIN SLOT PUB SECRET_OR_DASH, or tcp-hop ROUTE PIN SLOT PUB SECRET_OR_DASH IN_CAP OUT_CAP.")

end HomotopicalEncryption.Protocol.Routing.LocalRelay

def main (args : List String) : IO Unit :=
  HomotopicalEncryption.Protocol.Routing.LocalRelay.run args
