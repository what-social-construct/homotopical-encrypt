module

public import Protocol.Consensus.RoundHandoff

@[expose] public section

/-!
# Recover a locked precommit after one delivery

Validator 3's latest reservation is a height-two, round-one precommit.
The committed guard authenticates the cursor. The peer must also retain
the separate lock file. Reachability ties both recovered objects to a
checked prevote certificate, without requiring equal ghost histories.

The original frame may also carry a standalone prevote. The comparison
below is of the precommit share and its supporting certificate. At each
receiver, use the observation table after verifying the carried prevotes.
Transport, storage integrity and subsequent decisions remain external.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundPrecommit

open Evidence.TransferCodec (Bytes encodeVoteTarget encodeVoteTarget_injective)
open RoundBallot (Verified Phase check votes message? message_injective)
open RoundJournal (State Reachable)
open RoundRejoin (Snapshot)
open RoundResend (Signer)
open RoundLock (AcceptedBlock Quorum)
open ValidatorRegistry (Ballot)
open HeightIsolation (Event)

variable {C : Committee ℕ} {x : AcceptedBlock C 2} {k : Signer}
  {v early late : Verified} {s t : State C 2} {g : Snapshot C} {bs : List Ballot}

/-! ## Persistent lock and its unique supporting file -/

/-- Each staging step requires the entire evidence key to be unused.
The key includes the admitted target, reservation phase and round. -/
theorem unique_file (run : Reachable v s) (x : AcceptedBlock C 2) :
    ∀ a b, (.precommit, 1, x, 1, a) ∈ s.files →
      (.precommit, 1, x, 1, b) ∈ s.files → a = b := by
  induction run with
  | init => simp
  | stage _ unused ih =>
    intro a b ha hb
    rcases List.mem_cons.mp ha with headA | restA
    · rcases List.mem_cons.mp hb with headB | restB
      · simpa only [Prod.mk.injEq, true_and] using headA.trans headB.symm
      · simp only [Prod.mk.injEq] at headA
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := headA
        exact (unused 1 b restB).elim
    · rcases List.mem_cons.mp hb with headB | restB
      · simp only [Prod.mk.injEq] at headB
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := headB
        exact (unused 1 a restA).elim
      · exact ih a b restA restB
  | prevote _ _ _ _ ih => exact ih
  | precommit _ _ _ _ _ ih => exact ih
  | timeout _ _ _ ih => exact ih
  | release _ _ _ ih => exact ih

structure Backed (v : Verified) (s : State C 2) (x : AcceptedBlock C 2) (bs : List Ballot) :
    Prop where
  latest : s.cursor = .vote 1 .precommit x
  lock : s.locked = some (1, x)
  file : (.precommit, 1, x, 1, bs) ∈ s.files
  row : (RoundReplay.row s.journal 1).precommit = some (x, bs)
  checked : check C 2 v 1 .prevote x.val bs = true
  quorum : Quorum C (votes v .prevote) 1 x

/-- Derive the lock from the precommit cursor and the reachable history.
A staged certificate by itself cannot supply the cursor. -/
theorem backed (run : Reachable v s) (latest : s.cursor = .vote 1 .precommit x) :
    ∃ bs, Backed v s x bs := by
  have chosen := (run.selected .precommit 1).trans (run.consistent.latest _ _ _ latest)
  have locked := (run.lock_eq 2 (by rw [latest]; exact le_rfl)).symm.trans
    (RoundReplay.precommit_replaces_lock _ 1 x chosen)
  obtain ⟨proof, file, row, checked⟩ := run.retained locked
  obtain ⟨y, same, quorum⟩ := RoundBallot.quorum_of_check checked
  exact ⟨proof, latest, locked, file, row, checked, (Subtype.ext same : y = x) ▸ quorum⟩

/-- An authenticated read under the original guard and decoder, together
with retention of the lock file at just this one key. No assumption of
equal lock fields, equal replay journals or identical caches is needed. -/
structure Recovery (v : Verified) (g : Snapshot C) (s t : State C 2) (x : AcceptedBlock C 2) :
    Prop where
  original : Reachable v s
  latest : s.cursor = .vote 1 .precommit x
  saved : g.load = some s.cursor
  reopened : g.load = some t.cursor
  recovered : Reachable v t
  kept : ∀ proof, (.precommit, 1, x, 1, proof) ∈ s.files →
    (.precommit, 1, x, 1, proof) ∈ t.files

theorem recovered_lock (h : Recovery v g s t x) :
    ∃ proof, Backed v s x proof ∧ Backed v t x proof := by
  have latest := (Option.some.inj (h.reopened.symm.trans h.saved)).trans h.latest
  obtain ⟨a, left⟩ := backed h.original h.latest
  obtain ⟨b, right⟩ := backed h.recovered latest
  have same := unique_file h.recovered x a b (h.kept a left.file) right.file
  exact ⟨a, left, same.symm ▸ right⟩

/-! ## The exact same-step request -/

def body (x : AcceptedBlock C 2) : Bytes :=
  (message? 1 .precommit x.val).getD []

theorem encoded (x : AcceptedBlock C 2) : message? 1 .precommit x.val = some (body x) := by
  simp [body, message?]

def share (k : Signer) (x : AcceptedBlock C 2) : Bytes :=
  3 :: k.sign (body x)

def Signed (k : Signer) (x : AcceptedBlock C 2) : Prop :=
  (k.sign (body x)).length = 64 ∧ k.verify 3 (body x) (k.sign (body x)) = true

/-- The signer checks the supplied same-round prevotes again on a retry.
The peer uses the retained proof. The signer can check any supplied list
and never authorizes a different target in the occupied step. -/
def retry (v : Verified) (k : Signer) (s : State C 2) (request : AcceptedBlock C 2)
    (proof : Option (List Ballot)) : State C 2 × Option Bytes :=
  match s.cursor, proof with
  | .vote 1 .precommit y, some qc =>
    if encodeVoteTarget request.val = encodeVoteTarget y.val ∧
        check C 2 v 1 .prevote request.val qc = true then
      ({s with released := body request :: s.released}, some (share k request))
    else (s, none)
  | _, _ => (s, none)

def copies (s : State C 2) (x : AcceptedBlock C 2) (n : ℕ) : State C 2 :=
  {s with released := List.replicate n (body x) ++ s.released}

theorem copies_reachable (run : Reachable v s) (latest : s.cursor = .vote 1 .precommit x)
    (n : ℕ) : Reachable v (copies s x n) := by
  induction n with
  | zero => simpa [copies] using run
  | succ n ih =>
    have step := Reachable.release ih
      (show (copies s x n).cursor = .vote 1 .precommit x from latest) (encoded x)
    simpa [copies, List.replicate_succ] using step

structure Retried (v : Verified) (k : Signer) (s t : State C 2) (x : AcceptedBlock C 2)
    (bs : List Ballot) : Prop where
  before : Backed v s x bs
  signed : Signed k x
  width : (share k x).length = 65
  original : (retry v k s x (some bs)).2 = some (share k x)
  exact : ∀ n, retry v k (copies t x n) x (some bs) =
    (copies t x (n + 1), some (share k x))
  conflict : ∀ n y proof, y ≠ x → retry v k (copies t x n) y proof = (copies t x n, none)
  missing : ∀ n, retry v k (copies t x n) x none = (copies t x n, none)
  invalid : ∀ n qc, check C 2 v 1 .prevote x.val qc = false →
    retry v k (copies t x n) x (some qc) = (copies t x n, none)
  safe : ∀ n, Reachable v (copies t x n) ∧ Backed v (copies t x n) x bs ∧
    (copies t x n).journal = t.journal ∧ (copies t x n).files = t.files ∧
    RoundReplay.replay v (copies t x n).journal = true

/-- A deterministic signer under the same key returns the original share.
Every retry keeps the recovered lock, file, journal and replay result. -/
theorem exact_retry (h : Recovery v g s t x) (signed : Signed k x) :
    ∃ proof, Retried v k s t x proof := by
  obtain ⟨proof, earlier, later⟩ := recovered_lock h
  refine ⟨proof, earlier, signed, by simp [share, signed.1],
    by simp [retry, earlier.latest, earlier.checked], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp [retry, copies, later.latest, later.checked, List.replicate_succ]
  · intro n y candidate other
    have neq : encodeVoteTarget y.val ≠ encodeVoteTarget x.val :=
      fun eq => other (Subtype.ext (encodeVoteTarget_injective eq))
    cases candidate <;> simp [retry, copies, later.latest, neq]
  · intro n
    simp [retry, copies, later.latest]
  · intro n qc bad
    simp [retry, copies, later.latest, bad]
  · intro n
    have run := copies_reachable h.recovered later.latest n
    exact ⟨run, ⟨later.latest, later.lock, later.file, later.row, later.checked, later.quorum⟩,
      rfl, rfl, run.replay⟩

/-! ## Verified delivery to two different receiver views -/

def event (k : Signer) (x : AcceptedBlock C 2) : Event :=
  ⟨3, 1, .precommit, x.val, body x, k.sign (body x), encoded x⟩

/-- The table supplied here includes verified entries from the carried
prevote certificate. Only the precommit insertion is being modeled. -/
def receive (k : Signer) (x : AcceptedBlock C 2) (bs : List Ballot) (v : Verified) : Verified :=
  if check C 2 v 1 .prevote x.val bs = true ∧ (k.sign (body x)).length = 64 ∧
      k.verify 3 (body x) (k.sign (body x)) = true then
    (event k x).insert v
  else v

def deliveries (k : Signer) (x : AcceptedBlock C 2) (bs : List Ballot) (v : Verified) :
    ℕ → Verified
  | 0 => v
  | n + 1 => receive k x bs (deliveries k x bs v n)

/-- The precommit's different phase byte protects every prevote check,
including checks of unrelated targets and checks which already failed. -/
theorem prevote_check_unchanged (k : Signer) (x : AcceptedBlock C 2) (bs : List Ballot)
    (v : Verified) (n r : ℕ) (target : VoteTarget) (proof : List Ballot) :
    check C 2 (deliveries k x bs v n) r .prevote target proof =
      check C 2 v r .prevote target proof := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [deliveries, receive]
    split
    · refine Eq.trans ?_ ih
      unfold check
      split
      · rfl
      · rename_i msg enc
        have different : msg ≠ body x := by
          intro eq
          have phase := (message_injective (enc.trans (congrArg some eq)) (encoded x)).2.1
          contradiction
        simp [event, Event.insert, different]
    · exact ih

theorem invalid_ignored (k : Signer) (bad : check C 2 v 1 .prevote x.val bs = false) (n : ℕ) :
    deliveries k x bs v n = v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [deliveries, ih, receive, bad]

theorem received (signed : Signed k x) (qc : check C 2 v 1 .prevote x.val bs = true)
    (n : ℕ) : deliveries k x bs v (n + 1) = (event k x).insert v := by
  induction n with
  | zero => exact ite_eq_left ⟨qc, signed⟩
  | succ n ih =>
    rw [deliveries, receive, prevote_check_unchanged, ite_eq_left ⟨qc, signed⟩, ih]
    funext id msg sig
    simp [Event.insert]

theorem unchanged (seen : early 3 (body x) (k.sign (body x)) = true)
    (bs : List Ballot) (m : ℕ) : deliveries k x bs early m = early := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [deliveries, ih, receive]
    split
    · funext id msg sig
      by_cases same : msg = body x ∧ id = 3 ∧ sig = k.sign (body x)
      · obtain ⟨rfl, rfl, rfl⟩ := same
        simp [event, Event.insert, seen]
      · simp [event, Event.insert, same]
    · rfl

theorem support_iff (signed : Signed k x) (qc : check C 2 v 1 .prevote x.val bs = true)
    (n : ℕ) (phase : Phase) (id r : ℕ) (y : AcceptedBlock C 2) :
    votes (deliveries k x bs v (n + 1)) phase id r y ↔
      votes v phase id r y ∨ (id = 3 ∧ r = 1 ∧ phase = .precommit ∧ y = x) := by
  rw [received signed qc]
  constructor
  · rintro ⟨msg, sig, enc, seen⟩
    rcases Bool.or_eq_true_iff.mp seen with old | delivered
    · exact .inl ⟨msg, sig, enc, old⟩
    · obtain ⟨same, sender, _⟩ := of_decide_eq_true delivered
      obtain ⟨round, step, target⟩ := message_injective
        (enc.trans (congrArg some same)) (encoded x)
      exact .inr ⟨sender, round, step, Subtype.ext target⟩
  · rintro (⟨msg, sig, enc, old⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨msg, sig, enc, Bool.or_eq_true_iff.mpr (.inl old)⟩
    · exact ⟨body y, k.sign (body y), encoded y, by simp [event, Event.insert]⟩

/-- The early receiver retains the exact triple, while the other has
verified the backing prevotes but lacks this precommit. Only the latter
gains support when the recovered share is delivered. -/
theorem partial_delivery (recovered : Retried v k s t x bs)
    (first : early 3 (body x) (k.sign (body x)) = true)
    (missing : ¬ votes late .precommit 3 1 x)
    (qc : check C 2 late 1 .prevote x.val bs = true) (j m n : ℕ) :
    (retry v k (copies t x j) x (some bs)).2 = (retry v k s x (some bs)).2 ∧
    (retry v k (copies t x j) x (some bs)).2 = some (share k x) ∧
    deliveries k x bs early m = early ∧
    deliveries k x bs late (n + 1) ≠ late ∧
    ∀ (p : Phase) (id r : ℕ) (y : AcceptedBlock C 2),
      votes (deliveries k x bs late (n + 1)) p id r y ↔
        votes late p id r y ∨ (id = 3 ∧ r = 1 ∧ p = .precommit ∧ y = x) := by
  rw [recovered.exact, recovered.original]
  refine ⟨rfl, rfl, unchanged first bs m, ?_, support_iff recovered.signed qc n⟩
  intro same
  have yes := (support_iff recovered.signed qc n .precommit 3 1 x).mpr (.inr ⟨rfl, rfl, rfl, rfl⟩)
  exact missing (same ▸ yes)

/-- Apply separately to the two post-retry views, bounded by {1,3}
and {2,3} in the four-unit fixture. Repeating the delivery cannot
supply a third precommitter, even with a valid prevote quorum. -/
theorem no_quorum (signed : Signed k x) (qc : check C 2 v 1 .prevote x.val bs = true)
    (ids : Finset ℕ) (includes : 3 ∈ ids)
    (few : 3 * C.supportWeight ids ≤ 2 * C.totalWeight)
    (only : ∀ id ∈ C.members, votes v .precommit id 1 x → id ∈ ids) (n : ℕ) :
    ¬ Quorum C (votes (deliveries k x bs v n) .precommit) 1 x := by
  rintro ⟨support, enough, observed⟩
  have subset : support ⊆ ids := by
    intro id hi
    have seen := observed id hi
    have member := enough.1 hi
    cases n with
    | zero => exact only id member seen
    | succ n =>
      rw [support_iff signed qc] at seen
      rcases seen with old | gain
      · exact only id member old
      · rw [gain.1]
        exact includes
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left 3 (C.supportWeight_mono subset)).trans few)) enough.2

end HomotopicalEncryption.Protocol.Consensus.RoundPrecommit
