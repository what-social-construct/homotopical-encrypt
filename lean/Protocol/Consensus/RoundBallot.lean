module

public import Protocol.Consensus.RoundLock
public import Protocol.Consensus.ValidatorRegistry

@[expose] public section

/-!
# Outer ballots for a fixed accepted proposal

The outer consensus round and phase precede the complete original vote target.
A later proposer's round does not change the proposed block. The signature
backend used here is a table of observed, verified triples indexed by the
registered validator ID, exact signed message and signature. The caller
authenticates that table under the independently pinned committee.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundBallot

open Evidence.TransferCodec (Bytes encodeVoteTarget encodeVoteTarget_injective)
open ValidatorRegistry (Ballot checkSupport)
open RoundLock (AcceptedBlock Quorum Votes)

inductive Phase
  | prevote
  | precommit
  deriving DecidableEq, Repr

def Phase.byte : Phase → UInt8
  | .prevote => 0
  | .precommit => 1

theorem Phase.byte_injective : Function.Injective Phase.byte := by
  intro a b
  cases a <;> cases b <;> decide

/-- Produce exactly the requested number of base-256 digits, low byte first. -/
def digits : ℕ → ℕ → Bytes
  | 0, _ => []
  | width + 1, r => UInt8.ofNat r :: digits width (r / 256)

theorem digits_length (width r : ℕ) : (digits width r).length = width := by
  induction width generalizing r with
  | zero => rfl
  | succ n ih => simp [digits, ih]

private def value : Bytes → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

private theorem value_digits (width r : ℕ) (fits : r < 256 ^ width) :
    value (digits width r) = r := by
  induction width generalizing r with
  | zero => simpa [digits, value] using (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)).symm
  | succ n ih =>
    have smaller : r / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using fits
    rw [digits, value, ih _ smaller, UInt8.toNat_ofNat']
    exact Nat.mod_add_div r 256

def domain : Bytes := "VERTRA_ROUND_V1".toUTF8.data.toList

/-- Unsigned 64-bit big-endian round, one phase byte, then the exact
    self-delimiting inner target. Out-of-range round numbers are rejected. -/
def message? (round : ℕ) (phase : Phase) (target : VoteTarget) : Option Bytes :=
  if round < 2 ^ 64 then
    some (domain ++ ((digits 8 round).reverse ++ phase.byte :: encodeVoteTarget target))
  else none

/-- Any two successful encodings of the same bytes agree on all fields. -/
theorem message_injective {r s : ℕ} {p q : Phase} {x y : VoteTarget} {bytes : Bytes}
    (left : message? r p x = some bytes) (right : message? s q y = some bytes) :
    r = s ∧ p = q ∧ x = y := by
  unfold message? at left right
  split at left <;> [skip; contradiction]
  rename_i hr
  split at right <;> [skip; contradiction]
  rename_i hs
  have same := List.append_cancel_left (Option.some.inj (left.trans right.symm))
  obtain ⟨rounds, body⟩ := List.append_inj same (by simp [digits_length])
  have rd := congrArg value (List.reverse_injective rounds)
  rw [value_digits 8 r hr, value_digits 8 s hs] at rd
  obtain ⟨phases, targets⟩ := List.cons.inj body
  exact ⟨rd, Phase.byte_injective phases, encodeVoteTarget_injective targets⟩

example : (digits 8 0x0102030405060708).reverse = [1, 2, 3, 4, 5, 6, 7, 8] := by decide
example (p : Phase) (t : VoteTarget) : message? (2 ^ 64) p t = none := by simp [message?]

abbrev Verified := ℕ → Bytes → Bytes → Bool

/-- A certificate has strictly increasing IDs, fixed-width signatures,
    registered support above two thirds, and a Valid target at this height. -/
def check (committee : Committee ℕ) (height : ℕ) (verify : Verified)
    (round : ℕ) (phase : Phase) (target : VoteTarget) (shares : List Ballot) : Bool :=
  match message? round phase target with
  | none => false
  | some msg =>
    checkSupport committee target shares &&
    decide (target.proposal.height = height ∧ target.judgment = .Valid ∧
      (shares.map Prod.fst).Pairwise (· < ·)) &&
    shares.all fun b => decide (b.2.length = 64) && verify b.1 msg b.2

/-- Only actual observation-table entries are votes. In particular an
    unobserved signature that could verify is not an event in this trace. -/
def votes {C : Committee ℕ} {height : ℕ} (verify : Verified) (p : Phase) :
    Votes (AcceptedBlock C height) :=
  fun id r x => ∃ msg sig, message? r p x.val = some msg ∧ verify id msg sig = true

/-- Lift the very shares checked above to a strict registered quorum for
    either phase. No assumption of distinct signers is supplied externally. -/
theorem quorum_of_check {C : Committee ℕ} {height r : ℕ} {verify : Verified}
    {p : Phase} {t : VoteTarget} {shares : List Ballot}
    (ok : check C height verify r p t shares = true) :
    ∃ x : AcceptedBlock C height, x.val = t ∧ Quorum C (votes verify p) r x := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i msg encoded
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨support, heightEq, valid, _⟩, sigs⟩ := ok
    unfold checkSupport at support
    dsimp only at support
    obtain ⟨_, digest, epoch, registered, threshold⟩ := of_decide_eq_true support
    refine ⟨⟨t, ⟨digest, epoch⟩, heightEq, valid⟩, rfl, (shares.map Prod.fst).toFinset,
      ⟨registered, threshold⟩, ?_⟩
    intro id signed
    obtain ⟨b, belongs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp signed)
    exact ⟨msg, b.2, encoded, (sigs b belongs).2⟩

end HomotopicalEncryption.Protocol.Consensus.RoundBallot
