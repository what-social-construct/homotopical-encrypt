module

public import Protocol.Consensus.RoundBuffered
public import Protocol.Consensus.CertifiedPrefix

@[expose] public section

/-!
# Delayed votes and reports across a height change

Keep the same committee, roster and signer IDs. A delayed observation
contributes precisely its original signed bytes to the verification table.
Even if these are retained, no check at a different height changes. A
certificate carrying the old target also fails its explicit height test.

For catch-up we model the first guard of peer.py's receive method. The
height appears directly in the fixed-width scope before the two target
digests. A delayed frame cannot reach the continuation that authenticates
records and updates the sender maxima. Verification of signatures, the
choice of current height and the correspondence to actual I/O are external.
No assumption about distinct hash outputs is used.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.HeightIsolation

open RoundBallot (Verified Phase message? check votes)
open RoundLock (AcceptedBlock)
open RoundCatchup (Feed Report Second)
open RoundHeal (Enabled)
open CertifiedPrefix (Certified)
open ValidatorRegistry (Ballot)
open Evidence.TransferCodec (Bytes encodeVoteTarget)

variable {C : Committee ℕ} {height : ℕ}

/-! ## Signed ballots -/

/-- Observation at an exact signer, canonical message and signature,
as in RoundCertificate.verifyPhase. An old signature is never silently
re-indexed under the receiver's locally reconstructed message. -/
structure Event where
  signer : ℕ
  round : ℕ
  phase : Phase
  target : VoteTarget
  message : Bytes
  signature : Bytes
  encoded : message? round phase target = some message

def Event.insert (e : Event) (v : Verified) : Verified :=
  fun id msg sig => v id msg sig ||
    decide (msg = e.message ∧ id = e.signer ∧ sig = e.signature)

theorem different_message {e : Event} {r : ℕ} {p : Phase} {x : VoteTarget} {msg : Bytes}
    (other : e.target.proposal.height ≠ x.proposal.height)
    (encoded : message? r p x = some msg) : msg ≠ e.message := by
  intro same
  have equal := (RoundBallot.message_injective e.encoded (encoded.trans (congrArg some same))).2.2
  exact other (congrArg (fun t => t.proposal.height) equal)

/-- No new supporting signer, even for exactly the same round and phase. -/
theorem votes_iff (e : Event) (other : e.target.proposal.height ≠ height)
    (v : Verified) (p : Phase) (id r : ℕ) (x : AcceptedBlock C height) :
    votes (e.insert v) p id r x ↔ votes v p id r x := by
  have different : e.target.proposal.height ≠ x.val.proposal.height :=
    fun h => other (h.trans x.property.2.1)
  constructor
  · rintro ⟨msg, sig, enc, seen⟩
    exact ⟨msg, sig, enc, by simpa [Event.insert, different_message different enc] using seen⟩
  · rintro ⟨msg, sig, enc, seen⟩
    exact ⟨msg, sig, enc, by simp [Event.insert, seen]⟩

/-- Forwarding the old target intact cannot bypass the independent
height in the checker, even under an unrestricted verification table. -/
theorem wrong_target (v : Verified) (r : ℕ) (p : Phase) (x : VoteTarget)
    (shares : List Ballot) (other : x.proposal.height ≠ height) :
    check C height v r p x shares = false := by
  unfold check
  split <;> simp [other]

/-- The complete check is unchanged for every candidate list. If a
signature was already independently observed on the new exact bytes,
it remains available there. Nothing here infers signature uniqueness. -/
theorem check_unchanged (e : Event) (other : e.target.proposal.height ≠ height)
    (v : Verified) (r : ℕ) (p : Phase) (x : VoteTarget) (shares : List Ballot) :
    check C height (e.insert v) r p x shares = check C height v r p x shares := by
  by_cases current : x.proposal.height = height
  · have different : e.target.proposal.height ≠ x.proposal.height :=
      fun h => other (h.trans current)
    unfold check
    split
    · rfl
    · rename_i msg enc
      simp [Event.insert, different_message different enc]
  · rw [wrong_target _ _ _ _ _ current, wrong_target _ _ _ _ _ current]

/-- A relabelled share in a successful certificate would need a separate
observation on the receiver's own signed bytes, even when the signer ID,
round, phase and signature bytes are all reused. -/
theorem recheck_required (e : Event) (other : e.target.proposal.height ≠ height)
    (v : Verified) (r : ℕ) (p : Phase) (x : VoteTarget) (shares : List Ballot)
    (used : (e.signer, e.signature) ∈ shares)
    (ok : check C height (e.insert v) r p x shares = true) :
    ∃ msg, message? r p x = some msg ∧ msg ≠ e.message ∧ v e.signer msg e.signature = true := by
  rw [check_unchanged e other] at ok
  unfold check at ok
  split at ok
  · contradiction
  · rename_i msg enc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    have same := ok.1.2.1
    exact ⟨msg, enc, different_message (fun eq => other (eq.trans same)) enc, (ok.2 _ used).2⟩

/-- One observation may be delivered to every successor table. It
cannot turn an uncertified suffix into a certified one, or conversely. -/
theorem certified_iff (e : Event) {offset : ℕ} (old : e.target.proposal.height ≤ offset)
    (v : ℕ → Verified) (targets : List VoteTarget) :
    Certified C (fun h => e.insert (v h)) offset targets ↔ Certified C v offset targets := by
  unfold Certified
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  exact exists_congr fun r => exists_congr fun bs => by
    rw [check_unchanged e (by omega)]

/-! ## The outer peer frame -/

structure Candidates where
  one : VoteTarget
  two : VoteTarget

def domain : Bytes := "VERTRA_PEER_V1".toUTF8.data.toList

/-- The committee pin, digest of the ordered raw roster, big-endian height
and both canonical target digests, in peer.proposal_scope order. -/
def scope (C : Committee ℕ) (roster : Bytes) (h : ℕ) (x : Candidates) : Bytes :=
  (domain ++ List.ofFn C.digest ++ List.ofFn (Storage.Sha256.digest roster)) ++
    ((RoundBallot.digits 8 h).reverse ++
      (List.ofFn (Storage.Sha256.digest (encodeVoteTarget x.one)) ++
        List.ofFn (Storage.Sha256.digest (encodeVoteTarget x.two))))

theorem scope_length (roster : Bytes) (h : ℕ) (x : Candidates) :
    (scope C roster h x).length = domain.length + 136 := by
  simp only [scope, List.length_append, List.length_ofFn, List.length_reverse,
    RoundBallot.digits_length]

/-- Use the existing injectivity theorem for the same eight-byte field
in RoundBallot. The fixed target here is just a common suffix. -/
private theorem u64_injective {a b : ℕ} (fitsA : a < 2^64) (fitsB : b < 2^64)
    (same : (RoundBallot.digits 8 a).reverse = (RoundBallot.digits 8 b).reverse)
    (x : VoteTarget) : a = b := by
  obtain ⟨msg, enc⟩ : ∃ msg, message? a .prevote x = some msg := by
    rw [message?, ite_eq_left fitsA]
    exact ⟨_, rfl⟩
  have eq : message? b .prevote x = message? a .prevote x := by
    simp only [message?, ite_eq_left fitsA, ite_eq_left fitsB, same]
  exact (RoundBallot.message_injective enc (eq.trans enc)).1

theorem scope_height {a b : ℕ} {x y : Candidates} {roster : Bytes}
    (fitsA : a < 2^64) (fitsB : b < 2^64)
    (same : scope C roster a x = scope C roster b y) : a = b := by
  unfold scope at same
  have body := List.append_cancel_left same
  have pair := List.append_inj body (by simp [RoundBallot.digits_length])
  exact u64_injective fitsA fitsB pair.1 x.one

/-- A complete signed status has a sender byte and a big-endian round.
The records and trailing signature can be arbitrary for this first gate. -/
def frame (C : Committee ℕ) (roster : Bytes) (h : ℕ) (x : Candidates)
    (m : Report) (records signature : Bytes) : Bytes :=
  scope C roster h x ++
    (UInt8.ofNat m.sender :: (RoundBallot.digits 8 m.round).reverse ++ records ++ signature)

/-- Raw membership and signature checks are downstream of this guard.
A rejected frame does not call the continuation. This includes the case
of a perfectly authenticated, delayed frame from the same sender. -/
def receive {α : Type} (expected data : Bytes) (state : α) (process : α → Bytes → α) : α :=
  if data.take expected.length = expected ∧ expected.length + 9 + 64 ≤ data.length ∧
      data.length ≤ 1536 then process state data else state

variable {a b : ℕ} {roster : Bytes} {x y : Candidates}

theorem stale_frame (fitsA : a < 2^64) (fitsB : b < 2^64) (other : a ≠ b)
    (tail : Bytes) :
    (scope C roster a x ++ tail).take (scope C roster b y).length ≠ scope C roster b y := by
  rw [List.take_left' (by rw [scope_length, scope_length])]
  exact fun eq => other (scope_height fitsA fitsB eq)

theorem feed_unchanged {w : RoundOpportunity.Window C b}
    (fitsA : a < 2^64) (fitsB : b < 2^64) (other : a ≠ b)
    (roster : Bytes) (x y : Candidates) (m : Report) (records sig : Bytes)
    (f : Feed w) (process : Feed w → Bytes → Feed w) :
    receive (scope C roster b y) (frame C roster a x m records sig) f process = f := by
  unfold receive frame
  exact ite_eq_right fun ok => stale_frame fitsA fitsB other _ ok.1

/-- Neither the earliest time with two future senders nor the pair ranked
by the second-highest rule can be changed by the stale status. -/
theorem catchup_iff {w : RoundOpportunity.Window C b}
    (fitsA : a < 2^64) (fitsB : b < 2^64) (other : a ≠ b)
    (roster : Bytes) (x y : Candidates) (m : Report) (records sig : Bytes)
    (f : Feed w) (process : Feed w → Bytes → Feed w) (i r t : ℕ) (p q : Report) :
    let updated := receive (scope C roster b y) (frame C roster a x m records sig) f process
    (Enabled updated i r t ↔ Enabled f i r t) ∧ (Second updated i t p q ↔ Second f i t p q) := by
  dsimp only
  rw [feed_unchanged fitsA fitsB other]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ## The recovered payment and its successor -/

/-- Even with one current, genuinely advanced sender, a delayed report at
round five from a different signer cannot complete the pair at height two.
The current receiver can be behind round five. -/
theorem one_sender {w : RoundOpportunity.Window C 2} (roster : Bytes) (x y : Candidates)
    (sender sent received : ℕ) (records sig : Bytes) (f : Feed w)
    (process : Feed w → Bytes → Feed w) (i r t active : ℕ)
    (only : ∀ m, f.accepted i m → m.received ≤ t → r < m.round → m.sender = active) :
    ¬ Enabled (receive (scope C roster 2 y)
      (frame C roster 1 x ⟨sender, 5, sent, received⟩ records sig) f process) i r t := by
  rw [feed_unchanged (by decide) (by decide) (by decide)]
  exact RoundHeal.single_sender active only

/-- The original lone vote released by validator 1 at height one. -/
def isolated (z : RoundBuffered.Case C 1) : Event where
  signer := 1
  round := 5
  phase := .prevote
  target := z.x.val
  message := z.bytes
  signature := z.signature 5 .prevote 1
  encoded := by rfl

/-- The first certificate is supplied by the recovery theorem. Even
putting the genuine failed-turn observation into the next table leaves
exactly the obligation for a new certificate. This is target-list
certification, independent of the application-level parent link. -/
theorem buffered_successor {z : RoundBuffered.Case C 1} (h : RoundBuffered.Window z)
    (v : Verified) (next : VoteTarget) :
    z.observed 1 z.bytes (z.signature 5 .prevote 1) = true ∧
    check C 1 z.observed 6 .precommit z.x.val (z.final.precommits 0) = true ∧
    (Certified C (fun k => if k = 1 then z.observed else (isolated z).insert v)
      0 [z.x.val, next] ↔ ∃ r shares, check C 2 v r .precommit next shares = true) := by
  have first : check C 1 z.observed 6 .precommit z.x.val (z.final.precommits 0) = true :=
    (h.checked 0 h.members.1).2.2.2.1
  have other : (isolated z).target.proposal.height ≠ 2 := by
    change z.x.val.proposal.height ≠ 2
    rw [z.x.property.2.1]
    decide
  refine ⟨h.replay.1, first, ?_⟩
  constructor
  · intro certified
    obtain ⟨r, shares, valid⟩ := certified 1 (by simp)
    change check C 2 ((isolated z).insert v) r .precommit next shares = true at valid
    rw [check_unchanged _ other] at valid
    exact ⟨r, shares, valid⟩
  · rintro ⟨r, shares, valid⟩ i hi
    have positions : i = 0 ∨ i = 1 := by
      change i < 2 at hi
      omega
    rcases positions with rfl | rfl
    · exact ⟨6, z.final.precommits 0, first⟩
    · exact ⟨r, shares, (check_unchanged (C := C) _ other v r .precommit next shares).trans valid⟩

end HomotopicalEncryption.Protocol.Consensus.HeightIsolation
