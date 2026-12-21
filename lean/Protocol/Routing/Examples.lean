module

import Protocol.Routing.Handoff

/-! Kernel-checked examples for the supplied-route verifier. Each registered
relay has a distinct test key. A fixture signature consists of the key byte
followed by the exact signing bytes of its advertisement. -/

namespace HomotopicalEncryption.Protocol.Routing.Examples

open TCB.PrimitiveChecks (Bytes SignatureVerifier)

private def alice : Bytes := [1]
private def bob : Bytes := [2]
private def carol : Bytes := [3]
private def dave : Bytes := [4]
private def session : Bytes := [17]
private def epoch : Nat := 9

private def keyFor : Bytes → Option UInt8
  | [1] => some 41
  | [2] => some 42
  | [3] => some 43
  | [4] => some 44
  | _ => none

private def verifier : SignatureVerifier UInt8 where
  verify key message signature := signature == key :: message

private def signWith (key : UInt8) (ad : Advertisement) : SignedAdvertisement :=
  ⟨ad, key :: ad.signingBytes⟩

private def sign (ad : Advertisement) : SignedAdvertisement :=
  signWith ((keyFor ad.issuer).getD 0) ad

private def origin (middle : Bytes) : Advertisement :=
  ⟨alice, session, epoch, none, some ⟨middle, [71]⟩⟩

private def relay (middle : Bytes) : Advertisement :=
  ⟨middle, session, epoch, some ⟨alice, [71]⟩, some ⟨carol, [72]⟩⟩

private def destination (middle : Bytes) : Advertisement :=
  ⟨carol, session, epoch, some ⟨middle, [72]⟩, none⟩

private def via (middle : Bytes) (advertisement : SignedAdvertisement) : Bool :=
  checkRoute verifier keyFor session epoch [alice, middle, carol]
    [sign (origin middle), advertisement, sign (destination middle)]

-- A change of relay works when both neighbors authorize the new handoffs.
example : via bob (sign (relay bob)) = true := by decide
example : via dave (sign (relay dave)) = true := by decide
example : via dave (sign (relay bob)) = false := by decide

-- Authentication uses the issuer's registered key and the complete statement.
example : via bob (signWith 44 (relay bob)) = false := by decide
example : via [5] (sign (relay [5])) = false := by decide
example : via bob ⟨relay bob, (sign { relay bob with epoch := 10 }).signature⟩ =
    false := by decide

-- Here the relay signs each changed statement anew. The context and overlap
-- checks still reject it, even with a matching fixture signature.
example : via bob (sign { relay bob with session := [18] }) = false := by decide
example : via bob (sign { relay bob with epoch := 8 }) = false := by decide
example : via bob (sign { relay bob with incoming := some ⟨dave, [71]⟩ }) = false := by decide
example : via bob (sign { relay bob with outgoing := some ⟨carol, [73]⟩ }) = false := by decide

-- A claimed outside port on the last relay and a missing signed relay both fail.
example : checkRoute verifier keyFor session epoch [alice, bob, carol]
    [sign (origin bob), sign (relay bob),
     sign { destination bob with outgoing := some ⟨dave, [73]⟩ }] = false := by decide
example : checkRoute verifier keyFor session epoch [alice, bob, carol]
    [sign (origin bob), sign (destination bob)] = false := by decide
example : checkRoute verifier keyFor session epoch [] [] = false := by decide
example : checkRoute verifier keyFor session epoch [alice]
    [sign ⟨alice, session, epoch, none, none⟩] = false := by decide
example : checkRoute verifier keyFor session epoch [alice, carol]
    [sign (origin carol), sign ⟨carol, session, epoch, some ⟨alice, [71]⟩, none⟩] =
    true := by decide

end HomotopicalEncryption.Protocol.Routing.Examples
