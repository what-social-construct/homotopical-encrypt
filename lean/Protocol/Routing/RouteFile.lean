module

public import Protocol.Routing.Handoff

@[expose] public section

/-! The route file carries the signed advertisements in forwarding order.
Each record frames the issuer's original signing bytes and its opaque
signature separately. The reader supplies the expected path, trust registry,
session, and epoch to `checkRoute` after decoding.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Routing.RouteFile

open TCB.PrimitiveChecks (Bytes)
open Storage.CoupledCodec (frame parseFrame parseFrame_frame frame_append encodeNat parseNat
  encodeNat_append)

/-- ASCII domain `HODGE_RELAY_ROUTE_V1`. -/
def domain : Bytes :=
  [72, 79, 68, 71, 69, 95, 82, 69, 76, 65, 89, 95, 82, 79, 85, 84, 69, 95, 86, 49]

def encodeAds : List SignedAdvertisement → Bytes → Bytes
  | [], rest => rest
  | ad :: ads, rest => frame ad.statement.signingBytes (frame ad.signature (encodeAds ads rest))

def parseAds : Nat → Bytes → Option (List SignedAdvertisement × Bytes)
  | 0, bytes => some ([], bytes)
  | count + 1, bytes => do
    let (statementBytes, bytes) ← parseFrame bytes
    let statement ← Advertisement.decode statementBytes
    let (signature, bytes) ← parseFrame bytes
    let (ads, rest) ← parseAds count bytes
    some (⟨statement, signature⟩ :: ads, rest)

@[simp] theorem parseAds_encodeAds (ads : List SignedAdvertisement) (rest : Bytes) :
    parseAds ads.length (encodeAds ads rest) = some (ads, rest) := by
  induction ads with
  | nil => rfl
  | cons ad ads ih => simp [encodeAds, parseAds, parseFrame_frame, ih]

def encode (ads : List SignedAdvertisement) : Bytes :=
  domain ++ encodeNat ads.length (encodeAds ads [])

def parseBody (bytes : Bytes) : Option (List SignedAdvertisement × Bytes) := do
  let (count, bytes) ← parseNat bytes
  parseAds count bytes

/-- Only completely consumed, canonical bytes under the route-file domain are accepted. -/
def decode (bytes : Bytes) : Option (List SignedAdvertisement) :=
  match parseBody (bytes.drop domain.length) with
  | none => none
  | some (ads, rest) =>
    if rest = [] ∧ bytes = encode ads then some ads else none

@[simp] theorem decode_encode (ads : List SignedAdvertisement) :
    decode (encode ads) = some ads := by
  simp [decode, encode, parseBody]

theorem decode_eq_some_iff (bytes : Bytes) (ads : List SignedAdvertisement) :
    decode bytes = some ads ↔ bytes = encode ads := by
  constructor
  · intro found
    unfold decode at found
    cases parsed : parseBody (bytes.drop domain.length) with
    | none => simp [parsed] at found
    | some pair =>
      obtain ⟨other, rest⟩ := pair
      simp only [parsed] at found
      split at found
      next canonical => exact canonical.2.trans (congrArg encode (Option.some.inj found))
      next => contradiction
  · rintro rfl
    exact decode_encode ads

theorem encode_injective : Function.Injective encode := by
  intro left right same
  simpa only [decode_encode, Option.some.injEq] using congrArg decode same

/-- The first complete route must exhaust its file, including when another
well-formed route follows it. -/
theorem decode_rejects_trailing (ads : List SignedAdvertisement) (suffix : Bytes)
    (nonempty : suffix ≠ []) : decode (encode ads ++ suffix) = none := by
  have appendAds (records : List SignedAdvertisement) (rest : Bytes) :
      encodeAds records rest ++ suffix = encodeAds records (rest ++ suffix) := by
    induction records with
    | nil => rfl
    | cons ad remaining ih => simp [encodeAds, frame_append, ih]
  have parsed : parseBody ((encode ads ++ suffix).drop domain.length) = some (ads, suffix) := by
    rw [encode, List.append_assoc, List.drop_left, encodeNat_append, appendAds]
    simp [parseBody]
  simp [decode, parsed, nonempty]

end HomotopicalEncryption.Protocol.Routing.RouteFile
