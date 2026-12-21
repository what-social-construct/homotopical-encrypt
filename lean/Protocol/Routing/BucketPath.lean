module

public import Protocol.Routing.RouteFile
public import Protocol.Storage.Sha256

@[expose] public section

/-!
# Delivery of an unchanged bucket over an approved path

The local relay signs the route digest, edge index and SHA-256 digest of
the entire payload. Each honest sender frames the bytes it received, and
the next process receives that exact frame. This is an explicit forwarding
rule. Signed advertisements alone do not imply that a peer follows it.

The endpoint check takes the same independent history pin on both paths.
The result concerns delivered bytes, with no claim about availability,
traffic privacy or the behavior of a relay that replaces the payload.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Routing.BucketPath

open TCB.PrimitiveChecks (Bytes SignatureVerifier)
open Storage.Sha256 (DigestBytes)

def packetDomain := "HODGE_BUCKET_HOP_V1".toUTF8

def messageFor (route : DigestBytes) (edge : Nat) (payload : ByteArray) : Bytes :=
  "HODGE_BUCKET_FORWARD_V1".toUTF8.data.toList ++ route.val.data.toList ++
    Storage.CoupledCodec.encodeNat edge (VCVio.Algorithms.Sha2.sha256 payload).data.toList

/-- The frame has a fixed-width signature and a nonempty payload. -/
def pack? (signature : Bytes) (payload : ByteArray) : Option ByteArray :=
  if signature.length = 64 ∧ 0 < payload.size then
    some (packetDomain ++ (signature.toByteArray ++ payload))
  else none

/-- Keep the bucket in a byte array. Only the signature needs a list view. -/
def unpack? (packet : ByteArray) : Option (Bytes × ByteArray) :=
  let start := packetDomain.size
  let stop := start + 64
  if stop < packet.size ∧ packet.extract 0 start = packetDomain then
    some ((packet.extract start stop).data.toList, packet.extract stop packet.size)
  else none

theorem unpack_pack {sig : Bytes} {payload packet : ByteArray}
    (packed : pack? sig payload = some packet) :
    unpack? packet = some (sig, payload) := by
  unfold pack? at packed
  split at packed
  · rename_i valid
    cases packed
    have width : sig.toByteArray.size = 64 := by simpa using valid.1
    have head := ByteArray.extract_append_eq_left (a := packetDomain)
      (b := sig.toByteArray ++ payload) rfl
    have enough : packetDomain.size + 64 <
        (packetDomain ++ (sig.toByteArray ++ payload)).size := by
      simp only [ByteArray.size_append, width]
      omega
    have signature : (packetDomain ++ (sig.toByteArray ++ payload)).extract packetDomain.size
        (packetDomain.size + 64) = sig.toByteArray := by
      have h := ByteArray.extract_append_size_add (a := packetDomain)
        (b := sig.toByteArray ++ payload) (i := 0) (j := 64)
      rw [Nat.add_zero] at h
      exact h.trans (ByteArray.extract_append_eq_left width.symm)
    have body : (packetDomain ++ (sig.toByteArray ++ payload)).extract (packetDomain.size + 64)
        (packetDomain ++ (sig.toByteArray ++ payload)).size = payload := by
      rw [ByteArray.size_append, ByteArray.extract_append_size_add]
      exact ByteArray.extract_append_eq_right width.symm ByteArray.size_append
    simp only [unpack?, ite_eq_left (And.intro enough head), signature, body]
    simp
  · contradiction

/-- Pure counterpart of parsing and then verifying with the configured
    incoming peer key, expected route digest and expected edge. -/
def openHop? (backend : SignatureVerifier Bytes) (pin : DigestBytes) (edge : Nat)
    (sender : Bytes) (packet : ByteArray) : Option ByteArray := do
  let (signature, payload) ← unpack? packet
  if backend.verify sender (messageFor pin edge payload) signature then some payload else none

theorem checked_hop (backend : SignatureVerifier Bytes) (pin : DigestBytes)
    (edge : Nat) (sender sig : Bytes) (source : ByteArray)
    (present : 0 < source.size) (width : sig.length = 64)
    (verified : backend.verify sender (messageFor pin edge source) sig = true) :
    (pack? sig source).bind (openHop? backend pin edge sender) = some source := by
  have packed : pack? sig source = some (packetDomain ++ (sig.toByteArray ++ source)) :=
    ite_eq_left ⟨width, present⟩
  rw [packed, Option.bind_some, openHop?, unpack_pack packed]
  simp [verified]

/-- One signature per edge, each on the source bucket under the sending
    advertisement's issuer. A different route requires its own signatures. -/
def Matching (backend : SignatureVerifier Bytes) (pin : DigestBytes) (source : ByteArray) :
    Nat → List SignedAdvertisement → List Bytes → Prop
  | _, [_], [] => True
  | edge, left :: right :: rest, sig :: sigs =>
    sig.length = 64 ∧
    backend.verify left.statement.issuer (messageFor pin edge source) sig = true ∧
    Matching backend pin source (edge + 1) (right :: rest) sigs
  | _, _, _ => False

/-- Every forwarding step packs the preceding result unchanged and passes
    the actual frame to the receiver. Verification reads the receiver's
    incoming port. Only the last endpoint returns the unframed payload. -/
def forward? (backend : SignatureVerifier Bytes) (pin : DigestBytes) :
    Nat → List SignedAdvertisement → List Bytes → ByteArray → Option ByteArray
  | _, [_], [], payload => some payload
  | edge, _ :: right :: rest, sig :: sigs, payload => do
    let incoming ← right.statement.incoming
    let received ← (pack? sig payload).bind (openHop? backend pin edge incoming.peer)
    forward? backend pin (edge + 1) (right :: rest) sigs received
  | _, _, _, _ => none

theorem forward_eq_source {backend : SignatureVerifier Bytes} {pin : DigestBytes}
    {source : ByteArray} {edge : Nat} {ads : List SignedAdvertisement} {sigs : List Bytes}
    (present : 0 < source.size)
    (joinedPath : ads.IsChain fun left right => joined left right = true)
    (matching : Matching backend pin source edge ads sigs) :
    forward? backend pin edge ads sigs source = some source := by
  induction sigs generalizing edge ads with
  | nil =>
    match ads with
    | [_] => rfl
    | [] | _ :: _ :: _ => simp [Matching] at matching
  | cons sig sigs ih =>
    match ads with
    | [] | [_] => simp [Matching] at matching
    | left :: right :: rest =>
      obtain ⟨first, tail⟩ := List.isChain_cons_cons.mp joinedPath
      obtain ⟨cap, _, incoming⟩ := (joined_iff left right).mp first
      rw [Matching] at matching
      obtain ⟨width, verified, later⟩ := matching
      have hop := checked_hop backend pin edge left.statement.issuer sig source present width verified
      rw [forward?, incoming]
      change ((pack? sig source).bind (openHop? backend pin edge left.statement.issuer)).bind
        (forward? backend pin (edge + 1) (right :: rest) sigs) = some source
      rw [hop]
      exact ih tail later

/-- The planner uses the public keys of the supplied route itself. -/
def registry (path : List Bytes) (issuer : Bytes) : Option Bytes :=
  if path.contains issuer then some issuer else none

/-- Two routes can have different intermediate keys, capability bytes,
    lengths, and route digests, with the same named endpoints and scope. -/
structure Delivery (backend : SignatureVerifier Bytes) (session : Bytes) (epoch : Nat)
    (sender recipient : Bytes) (source : ByteArray) where
  via : List Bytes
  ads : List SignedAdvertisement
  signatures : List Bytes
  approved : checkRoute backend (registry (sender :: via ++ [recipient]))
    session epoch (sender :: via ++ [recipient]) ads = true
  matching : Matching backend (Storage.Sha256.digestBytes (RouteFile.encode ads))
    source 0 ads signatures

variable {backend : SignatureVerifier Bytes} {session : Bytes} {epoch : Nat}
  {sender recipient : Bytes} {source : ByteArray}

def Delivery.receive? (d : Delivery backend session epoch sender recipient source) :
    Option ByteArray :=
  forward? backend (Storage.Sha256.digestBytes (RouteFile.encode d.ads)) 0 d.ads d.signatures source

theorem Delivery.receive_eq_source (d : Delivery backend session epoch sender recipient source)
    (present : 0 < source.size) : d.receive? = some source :=
  forward_eq_source present ((checkRoute_iff ..).mp d.approved).2.2 d.matching

/-- The same deterministic recipient check, including its independently
    pinned history, returns the same result on either honest delivery. -/
theorem path_independent {Result : Type} (endpoint : ByteArray → Result)
    (left right : Delivery backend session epoch sender recipient source)
    (present : 0 < source.size) :
    left.receive?.map endpoint = right.receive?.map endpoint := by
  rw [left.receive_eq_source present, right.receive_eq_source present]

end HomotopicalEncryption.Protocol.Routing.BucketPath
