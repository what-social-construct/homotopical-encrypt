module

public import Protocol.Consensus.RoundResend

@[expose] public section

/-!
# Interruption after one delivery of a reserved prevote

At height two, validator 1 retains validator 3's verified round-one prevote.
Validator 2 has yet to see any such vote for this target. Their tables may
otherwise differ. An exact retry at the recovered signer can be delivered
independently to either receiver. Count only verified deliveries, allowing
loss, delay and repetition of the same share.

The comparisons hold for the stated receiver snapshots and the indicated
insertions. They do not imply network delivery, a precommit or a decision.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundHandoff

open Evidence.TransferCodec (Bytes)
open RoundBallot (Verified Phase check votes)
open RoundLock (AcceptedBlock Quorum)
open RoundResend (Signer Retried body encoded retry copies support_iff observed_once)
open ValidatorRegistry (Ballot checkSupport)

variable {C : Committee ℕ} {x : AcceptedBlock C 2} {k : Signer}
  {early late : Verified}

/-- The witnesses may contain unrelated events from the interval in
which the signer was offline. Only the first receiver has this prevote. -/
structure Split (k : Signer) (x : AcceptedBlock C 2) (early late : Verified) : Prop where
  retained : early 3 (body x) (k.sign (body x)) = true
  missing : ¬ votes late .prevote 3 1 x

/-- Count accepted copies at this receiver independently of releases
at the signer. Every copy contains the original signature. -/
def deliveries (k : Signer) (x : AcceptedBlock C 2) (v : Verified) : ℕ → Verified
  | 0 => v
  | n + 1 => k.observe x (deliveries k x v n)

theorem received (k : Signer) (x : AcceptedBlock C 2) (v : Verified) (n : ℕ) :
    deliveries k x v (n + 1) = k.observe x v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deliveries, ih, observed_once]

/-- The first copy can have arrived before other observations. Retaining
the triple suffices for every further copy to preserve the entire table. -/
theorem unchanged (seen : early 3 (body x) (k.sign (body x)) = true) (m : ℕ) :
    deliveries k x early m = early := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [received, Signer.observe]
    split
    · funext id msg sig
      by_cases same : msg = body x ∧ id = 3 ∧ sig = k.sign (body x)
      · obtain ⟨rfl, rfl, rfl⟩ := same
        simp [HeightIsolation.Event.insert, seen]
      · simp [HeightIsolation.Event.insert, same]
    · rfl

/-- The second receiver gains exactly one verified triple. Even an
alternative signature for the same target is unaffected. -/
theorem inserted_iff (signed : k.Checked x) (v : Verified) (n id : ℕ) (msg sig : Bytes) :
    deliveries k x v (n + 1) id msg sig = true ↔ v id msg sig = true ∨
      (msg = body x ∧ id = 3 ∧ sig = k.sign (body x)) := by
  unfold Signer.Checked at signed
  rw [received, Signer.observe, ite_eq_left signed]
  simp [HeightIsolation.Event.insert]

/-- Apply H198 to the recovered signer's next release after `j` retries.
Receiver 1 can get any number of copies, including zero. For receiver 2
one or more copies give a strict gain, limited to this one vote. -/
theorem partial_delivery {v : Verified} {s t : RoundJournal.State C 2}
    (recovered : Retried v k s t x) (views : Split k x early late) (j m n : ℕ) :
    (retry k (copies t x j) x).2 = (retry k s x).2 ∧
    (retry k (copies t x j) x).2 = some (k.share x) ∧
    deliveries k x early m = early ∧
    deliveries k x late (n + 1) ≠ late ∧
    ∀ (p : Phase) (id r : ℕ) (y : AcceptedBlock C 2),
      votes (deliveries k x late (n + 1)) p id r y ↔
        votes late p id r y ∨ (id = 3 ∧ r = 1 ∧ p = .prevote ∧ y = x) := by
  have signed : k.Checked x :=
    ⟨by simpa [Signer.share] using recovered.width, recovered.verified⟩
  rw [recovered.exact, recovered.original.2, received]
  refine ⟨rfl, rfl, unchanged views.retained m, ?_, support_iff signed late⟩
  intro same
  have yes := (support_iff signed late .prevote 3 1 x).mpr (.inr ⟨rfl, rfl, rfl, rfl⟩)
  exact views.missing (same ▸ yes)

/-- The same registered supporting IDs suffice for an identical quorum
judgment. Other targets, phases, rounds and signature bytes may differ. -/
theorem quorum_iff (signed : k.Checked x) (views : Split k x early late)
    (others : ∀ id ∈ C.members, id ≠ 3 →
      (votes early .prevote id 1 x ↔ votes late .prevote id 1 x)) (m n : ℕ) :
    Quorum C (votes (deliveries k x early m) .prevote) 1 x ↔
      Quorum C (votes (deliveries k x late (n + 1)) .prevote) 1 x := by
  rw [unchanged views.retained, received]
  have same : ∀ id ∈ C.members, votes early .prevote id 1 x ↔
      votes (k.observe x late) .prevote id 1 x := by
    intro id member
    rw [support_iff signed]
    by_cases h : id = 3
    · subst id
      exact iff_of_true ⟨body x, _, encoded x, views.retained⟩ (.inr ⟨rfl, rfl, rfl, rfl⟩)
    · simpa [h] using others id member h
  constructor
  · rintro ⟨ids, enough, seen⟩
    exact ⟨ids, enough, fun id hi => (same id (enough.1 hi)).mp (seen id hi)⟩
  · rintro ⟨ids, enough, seen⟩
    exact ⟨ids, enough, fun id hi => (same id (enough.1 hi)).mpr (seen id hi)⟩

/-- In the isolated interval, the first receiver sees only 1 and 3
and the second at most 3. If the registered weight of 1 and 3 is
insufficient, no number of copies can establish a prevote quorum. -/
theorem no_quorum (signed : k.Checked x) (v : Verified)
    (few : 3 * C.supportWeight {1, 3} ≤ 2 * C.totalWeight)
    (only : ∀ id ∈ C.members, votes v .prevote id 1 x → id = 1 ∨ id = 3) (n : ℕ) :
    ¬ Quorum C (votes (deliveries k x v n) .prevote) 1 x := by
  rintro ⟨ids, enough, observed⟩
  have subset : ids ⊆ ({1, 3} : Finset ℕ) := by
    intro id hi
    have seen := observed id hi
    have member := enough.1 hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases n with
    | zero => exact only id member seen
    | succ n =>
      rw [received, support_iff signed] at seen
      exact seen.elim (only id member) (fun h => .inr h.1)
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left 3 (C.supportWeight_mono subset)).trans few)) enough.2

/-- The active signers' ordered round-one prevote certificate. -/
def ballots (k : Signer) (x : AcceptedBlock C 2) (a b : Bytes) : List Ballot :=
  [(1, a), (2, b), (3, k.sign (body x))]

/-- Specific signatures at the other two IDs, already verified locally. -/
def Ready (v : Verified) (x : AcceptedBlock C 2) (a b : Bytes) : Prop :=
  a.length = 64 ∧ v 1 (body x) a = true ∧ b.length = 64 ∧ v 2 (body x) b = true

private theorem check_iff (signed : k.Checked x) (v : Verified) (a b : Bytes) :
    check C 2 v 1 .prevote x.val (ballots k x a b) = true ↔
      C.IsQuorum {1, 2, 3} ∧ Ready v x a b ∧ v 3 (body x) (k.sign (body x)) = true := by
  have bound : checkSupport C x.val (ballots k x a b) = true ↔ C.IsQuorum {1, 2, 3} := by
    simp [checkSupport, ballots, x.property.1.1, x.property.1.2, Committee.IsQuorum]
  have sorted : ((ballots k x a b).map Prod.fst).Pairwise (· < ·) := by
    change List.Pairwise (· < ·) [1, 2, 3]
    decide
  have valid : x.val.judgment = .Valid := x.property.2.2
  simp only [check, encoded x, Bool.and_eq_true, decide_eq_true_eq, bound,
    x.property.2.1, valid, sorted, and_true]
  simp [ballots, Ready, signed.1, and_assoc]

/-- Exactly the remaining obligations for this concrete certificate.
The retry supplies neither of the other two signatures nor voting weight
beyond that assigned to the three distinct IDs. -/
theorem certificate_iff (signed : k.Checked x) (v : Verified) (a b : Bytes) (n : ℕ) :
    check C 2 (deliveries k x v (n + 1)) 1 .prevote x.val (ballots k x a b) = true ↔
      C.IsQuorum {1, 2, 3} ∧ Ready v x a b := by
  rw [check_iff signed]
  simp [Ready, inserted_iff signed]

/-- If the other two shares already suffice with the reserved one,
the first receiver could check this certificate before the retry. The
second could not, and can now check the identical list of shares. -/
theorem certificate_catchup (signed : k.Checked x) (views : Split k x early late)
    (enough : C.IsQuorum {1, 2, 3}) {a b : Bytes}
    (left : Ready early x a b) (right : Ready late x a b) (m n : ℕ) :
    let qc := ballots k x a b
    check C 2 early 1 .prevote x.val qc = true ∧
    check C 2 late 1 .prevote x.val qc = false ∧
    check C 2 (deliveries k x early m) 1 .prevote x.val qc = true ∧
    check C 2 (deliveries k x late (n + 1)) 1 .prevote x.val qc = true := by
  dsimp only
  have first := (check_iff signed early a b).mpr ⟨enough, left, views.retained⟩
  rw [unchanged views.retained]
  refine ⟨first, ?_, first, (certificate_iff signed late a b n).mpr ⟨enough, right⟩⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  exact views.missing ⟨body x, _, encoded x, ((check_iff signed late a b).mp ok).2.2⟩

end HomotopicalEncryption.Protocol.Consensus.RoundHandoff
