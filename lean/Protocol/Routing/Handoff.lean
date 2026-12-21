module

public import TCB.PrimitiveChecks
public import Protocol.Storage.CoupledCodec
public import Mathlib.Data.List.Chain

@[expose] public section

/-! Off-chain verification of signed local advertisements on a supplied relay path.
The caller chooses the ordered relays, session, current epoch, and issuer key registry.
Each statement is valid for exactly its signed epoch. A capability is an opaque
byte string agreed on by the two participants in a directed handoff.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Routing

open TCB.PrimitiveChecks (Bytes SignatureVerifier)
open Storage.CoupledCodec (frame parseFrame parseFrame_frame encodeNat parseNat)

structure Port where
  peer : Bytes
  capability : Bytes
  deriving DecidableEq

structure Advertisement where
  issuer : Bytes
  session : Bytes
  epoch : Nat
  incoming : Option Port
  outgoing : Option Port
  deriving DecidableEq

namespace Advertisement

/-- ASCII domain `HODGE_RELAY_ADVERTISEMENT_V1`. -/
def domain : Bytes :=
  [72, 79, 68, 71, 69, 95, 82, 69, 76, 65, 89, 95, 65, 68,
   86, 69, 82, 84, 73, 83, 69, 77, 69, 78, 84, 95, 86, 49]

def encodePort : Option Port → Bytes → Bytes
  | none, rest => 0 :: rest
  | some port, rest => 1 :: frame port.peer (frame port.capability rest)

def parsePort : Bytes → Option (Option Port × Bytes)
  | 0 :: rest => some (none, rest)
  | 1 :: rest => do
    let (peer, rest) ← parseFrame rest
    let (capability, rest) ← parseFrame rest
    some (some ⟨peer, capability⟩, rest)
  | _ => none

@[simp] theorem parsePort_encodePort (port : Option Port) (rest : Bytes) :
    parsePort (encodePort port rest) = some (port, rest) := by
  cases port <;> simp [encodePort, parsePort, parseFrame_frame]

/-- The issuer signs both directed ports, including the distinction between
an absent port and a port carrying an empty byte string. -/
def signingBytes (ad : Advertisement) : Bytes :=
  domain ++ frame ad.issuer (frame ad.session (encodeNat ad.epoch
    (encodePort ad.incoming (encodePort ad.outgoing []))))

def parseBody (bytes : Bytes) : Option (Advertisement × Bytes) := do
  let (issuer, bytes) ← parseFrame bytes
  let (session, bytes) ← parseFrame bytes
  let (epoch, bytes) ← parseNat bytes
  let (incoming, bytes) ← parsePort bytes
  let (outgoing, bytes) ← parsePort bytes
  some (⟨issuer, session, epoch, incoming, outgoing⟩, bytes)

/-- Require the exact version, canonical fields, and complete consumption. -/
def decode (bytes : Bytes) : Option Advertisement := do
  let (ad, rest) ← parseBody (bytes.drop domain.length)
  if rest = [] ∧ bytes = ad.signingBytes then some ad else none

@[simp] theorem decode_signingBytes (ad : Advertisement) :
    decode ad.signingBytes = some ad := by
  cases ad
  simp [decode, signingBytes, parseBody, parseFrame_frame]

theorem signingBytes_injective : Function.Injective signingBytes := by
  intro a b equal
  simpa only [decode_signingBytes, Option.some.injEq] using congrArg decode equal

end Advertisement

structure SignedAdvertisement where
  statement : Advertisement
  signature : Bytes

variable {Key : Type}

def checkIssuer (backend : SignatureVerifier Key) (keyFor : Bytes → Option Key)
    (session : Bytes) (epoch : Nat) (ad : SignedAdvertisement) : Bool :=
  decide (ad.statement.session = session ∧ ad.statement.epoch = epoch) &&
    (keyFor ad.statement.issuer).any fun key =>
      backend.verify key ad.statement.signingBytes ad.signature

/-- Each issuer must name the other at the shared edge and specify the same capability. -/
def joined (left right : SignedAdvertisement) : Bool :=
  match left.statement.outgoing, right.statement.incoming with
  | some outgoing, some incoming => decide (outgoing.peer = right.statement.issuer ∧
      incoming.peer = left.statement.issuer ∧ outgoing.capability = incoming.capability)
  | _, _ => false

theorem joined_iff (left right : SignedAdvertisement) :
    joined left right = true ↔ ∃ cap,
      left.statement.outgoing = some ⟨right.statement.issuer, cap⟩ ∧
      right.statement.incoming = some ⟨left.statement.issuer, cap⟩ := by
  cases ho : left.statement.outgoing with
  | none => simp [joined, ho]
  | some outgoing =>
    cases hi : right.statement.incoming with
    | none => simp [joined, ho, hi]
    | some incoming =>
      obtain ⟨peerOut, capOut⟩ := outgoing
      obtain ⟨peerIn, capIn⟩ := incoming
      simp only [joined, ho, hi, decide_eq_true_eq, Option.some.injEq, Port.mk.injEq]
      constructor
      · rintro ⟨outPeer, inPeer, same⟩
        exact ⟨capOut, ⟨outPeer, rfl⟩, ⟨inPeer, same.symm⟩⟩
      · rintro ⟨cap, ⟨outPeer, outCap⟩, ⟨inPeer, inCap⟩⟩
        exact ⟨outPeer, inPeer, outCap.trans inCap.symm⟩

/-- The entire client-side path is supplied independently of the advertisements.
There must be a first handoff, and both ends close at the supplied path boundary. -/
def checkRoute (backend : SignatureVerifier Key) (keyFor : Bytes → Option Key)
    (session : Bytes) (epoch : Nat) (path : List Bytes) (ads : List SignedAdvertisement) : Bool :=
  decide (2 ≤ path.length ∧ ads.map (·.statement.issuer) = path ∧
    ads.head?.bind (·.statement.incoming) = none ∧ ads.getLast?.bind (·.statement.outgoing) = none) &&
    ads.all (checkIssuer backend keyFor session epoch) &&
    decide (ads.IsChain fun left right => joined left right = true)

/-- Exact acceptance conditions for a supplied path, with key lookup and signature
verification stated on the particular signed bytes of every advertisement. -/
theorem checkRoute_iff (backend : SignatureVerifier Key) (keyFor : Bytes → Option Key)
    (session : Bytes) (epoch : Nat) (path : List Bytes) (ads : List SignedAdvertisement) :
    checkRoute backend keyFor session epoch path ads = true ↔
      (2 ≤ path.length ∧ ads.map (·.statement.issuer) = path ∧
        ads.head?.bind (·.statement.incoming) = none ∧ ads.getLast?.bind (·.statement.outgoing) = none) ∧
      (∀ ad ∈ ads, (ad.statement.session = session ∧ ad.statement.epoch = epoch) ∧
        ∃ key, keyFor ad.statement.issuer = some key ∧
          backend.verify key ad.statement.signingBytes ad.signature = true) ∧
      ads.IsChain (fun left right => joined left right = true) := by
  simp [checkRoute, checkIssuer, List.all_eq_true, Option.any_eq_true, and_assoc]

/-- At every consecutive pair in an accepted path, both signed restrictions
identify the same directed handoff and forwarding capability. -/
theorem adjacent_handoff {backend : SignatureVerifier Key} {keyFor : Bytes → Option Key}
    {session : Bytes} {epoch : Nat} {path : List Bytes} {before after : List SignedAdvertisement}
    {left right : SignedAdvertisement}
    (accepted : checkRoute backend keyFor session epoch path (before ++ left :: right :: after) = true) :
    left.statement.session = right.statement.session ∧
    left.statement.epoch = right.statement.epoch ∧
    ∃ cap, left.statement.outgoing = some ⟨right.statement.issuer, cap⟩ ∧
      right.statement.incoming = some ⟨left.statement.issuer, cap⟩ := by
  obtain ⟨_, issuers, chain⟩ := (checkRoute_iff ..).mp accepted
  have l := (issuers left (by simp)).1
  have r := (issuers right (by simp)).1
  exact ⟨l.1.trans r.1.symm, l.2.trans r.2.symm,
    (joined_iff ..).mp (List.isChain_append_cons_cons.mp chain).2.1⟩

end HomotopicalEncryption.Protocol.Routing
