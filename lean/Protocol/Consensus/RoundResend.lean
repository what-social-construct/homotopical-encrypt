module

public import Protocol.Consensus.RoundRejoin

@[expose] public section

/-!
# Releasing a reserved first prevote after interruption

At height two, validator 3 has closed zero, persisted a prevote at one
and stopped before broadcasting it. The signer may already have produced
a local share. The recovered process requests the same unlocked step
without a justification. Only the ghost history of releases grows.

This is the committed branch of the local signer. Decoding the compact
image under the original key, guard, roster and candidate pair, preserving
the lock and retaining a reachable history are obligations of recovery.
The fixed signing function models a deterministic backend under that key.
A local signature check and a peer's observation are different events.
No delivery or subsequent decision is assumed or established.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundResend

open Evidence.TransferCodec (Bytes encodeVoteTarget encodeVoteTarget_injective)
open RoundBallot (Verified message? message_injective check Phase)
open RoundJournal (State Reachable reserve)
open RoundRejoin (Snapshot Reopen Sequence Advance)
open RoundCatchup (close)
open RoundLock (AcceptedBlock)
open ValidatorRegistry (Ballot checkSupport)
open HeightIsolation (Event)

variable {C : Committee ℕ} {v : Verified} {s t : State C 2}
  {x : AcceptedBlock C 2} {g : Snapshot C}

/-- The canonical message in this exercise. Both candidate targets must
already have passed admission under the pinned snapshot. -/
def body (x : AcceptedBlock C 2) : Bytes :=
  (message? 1 .prevote x.val).getD []

theorem encoded (x : AcceptedBlock C 2) : message? 1 .prevote x.val = some (body x) := by
  simp [body, message?]

structure Signer where
  sign : Bytes → Bytes
  verify : Verified

def Signer.share (k : Signer) (x : AcceptedBlock C 2) : Bytes :=
  3 :: k.sign (body x)

/-- Local checks at the registered key. No assumption that a remote
verifier has already observed this share is needed. -/
def Signer.Checked (k : Signer) (x : AcceptedBlock C 2) : Prop :=
  (k.sign (body x)).length = 64 ∧ k.verify 3 (body x) (k.sign (body x)) = true

/-- Committed image only. As in RoundRejoin, the decoder projects the
cursor. Faithful restoration of the separately saved lock is explicit.
Ghost tables and release histories need not be supplied as equal. -/
structure Recovery (v : Verified) (g : Snapshot C) (s t : State C 2) : Prop where
  saved : g.load = some s.cursor
  reopened : g.load = some t.cursor
  lock : t.locked = s.locked
  reachable : Reachable v t

/-- Same-step retry with no quorum file on an unlocked signer. Requests
are compared by the full admitted target bytes. This operation grants no
permission to advance to a different round or phase. -/
def retry (k : Signer) (s : State C 2) (request : AcceptedBlock C 2) :
    State C 2 × Option Bytes :=
  match s.cursor with
  | .vote 1 .prevote y =>
    if encodeVoteTarget request.val = encodeVoteTarget y.val ∧ s.locked.isNone then
      ({s with released := body request :: s.released}, some (k.share request))
    else (s, none)
  | _ => (s, none)

/-- The release list is a proof witness. It is not a second signer log. -/
def copies (s : State C 2) (x : AcceptedBlock C 2) (n : ℕ) : State C 2 :=
  {s with released := List.replicate n (body x) ++ s.released}

/-- The cursor and the actual journal rule out even an older release of
a different prevote in this step, independently of signature determinism. -/
theorem released_only (ok : Reachable v s) (latest : s.cursor = .vote 1 .prevote x)
    {y : AcceptedBlock C 2} (seen : body y ∈ s.released) : y = x := by
  obtain ⟨r, p, z, stored, bytes⟩ := ok.consistent.origin _ seen
  obtain ⟨rfl, rfl, target⟩ := message_injective bytes (encoded y)
  have same := Option.some.inj (stored.symm.trans (ok.consistent.latest _ _ _ latest))
  exact (Subtype.ext target).symm.trans same

theorem copies_reachable (ok : Reachable v s) (latest : s.cursor = .vote 1 .prevote x)
    (n : ℕ) : Reachable v (copies s x n) := by
  induction n with
  | zero => simpa [copies] using ok
  | succ n ih =>
    have step := RoundJournal.Reachable.release ih
      (show (copies s x n).cursor = .vote 1 .prevote x from latest) (encoded x)
    simpa [copies, List.replicate_succ] using step

/-- The counter is the number of additional local releases after reopening.
The next retry returns the uninterrupted share at every counter value.
Only the ghost release list can change. A rejected request changes nothing. -/
structure Retried (v : Verified) (k : Signer) (s t : State C 2) (x : AcceptedBlock C 2) :
    Prop where
  original : Reachable v s ∧ (retry k s x).2 = some (k.share x)
  width : (k.share x).length = 65
  verified : k.verify 3 (body x) (k.share x).tail = true
  exact : ∀ n, retry k (copies t x n) x = (copies t x (n+1), some (k.share x))
  conflict : ∀ n y, y ≠ x → retry k (copies t x n) y = (copies t x n, none)
  safe : ∀ n, Reachable v (copies t x n) ∧ (copies t x n).journal = t.journal ∧
    RoundReplay.replay v (copies t x n).journal = true ∧
    RoundReplay.selected (copies t x n).journal .prevote 1 = some x ∧
    RoundReplay.selected (copies t x n).journal .precommit 1 = none ∧
    ∀ y : AcceptedBlock C 2, body y ∈ (copies t x n).released → y = x

variable {k : Signer}

theorem exact_retry (ok : Reachable v s) (latest : s.cursor = .vote 1 .prevote x)
    (unlocked : s.locked = none) (recovery : Recovery v g s t) (signed : k.Checked x) :
    Retried v k s t x := by
  have current := (Option.some.inj (recovery.reopened.symm.trans recovery.saved)).trans latest
  have free := recovery.lock.trans unlocked
  refine ⟨⟨ok, by simp [retry, latest, unlocked]⟩, by simp [Signer.share, signed.1],
    signed.2, ?_, ?_, ?_⟩
  · intro n
    simp [retry, copies, current, free, List.replicate_succ]
  · intro n y different
    have neq : encodeVoteTarget y.val ≠ encodeVoteTarget x.val :=
      fun eq => different (Subtype.ext (encodeVoteTarget_injective eq))
    simp [retry, copies, current, neq]
  · intro n
    have run := copies_reachable recovery.reachable current n
    have saved : (copies t x n).cursor = .vote 1 .prevote x := current
    refine ⟨run, rfl, run.replay, (run.selected _ _).trans
      (run.consistent.latest _ _ _ saved), ?_, fun _ => released_only run saved⟩
    rw [run.selected, RoundJournal.pick, run.consistent.free 1 (by rw [saved]; exact le_rfl)]
    rfl

/-- The funded interruption starts with a timeout at zero. It needs no
advanced report from another key. The reservation is derived from idleness. -/
theorem retry_after_timeout (ok : Reachable v s) (idle : s.cursor = .idle)
    (recovery : Recovery v g (reserve (close s 1) 1 x none) t) (signed : k.Checked x) :
    Retried v k (reserve (close s 1) 1 x none) t x := by
  have unlocked : s.locked = none := by
    rw [← ok.lock_eq 0 (by rw [idle]; exact le_rfl)]
    rfl
  have closed : Reachable v (close s 1) :=
    .timeout ok (by rw [idle]; exact Nat.zero_le _) (by decide)
  have legal : Reachable v (reserve (close s 1) 1 x none) :=
    .prevote closed le_rfl (by decide) (.same (by simp [close, unlocked]))
  exact exact_retry legal rfl unlocked recovery signed

/-- Alternatively, the previous two-reporter jump reaches the same step.
The committed guard used after reservation is distinct in role from the
earlier admission snapshot. -/
theorem retry_after_rejoin {w : RoundOpportunity.Window C 2} {l : RoundRejoin.Link w}
    {xs : List RoundRejoin.Packet} {p q : RoundRejoin.Packet} {alarm : ℕ}
    {admission : Snapshot C} {before out : State C 2}
    (sequence : Sequence l xs p q alarm) (admitted : Reopen v admission before s)
    (jump : Advance (l.feed (xs ++ [q])) q.m.received s out)
    (recovery : Recovery v g (reserve out 1 x none) t) (signed : k.Checked x) :
    Retried v k (reserve out 1 x none) t x := by
  rw [RoundRejoin.jump_one sequence] at jump
  subst out
  exact retry_after_timeout admitted.recovered admitted.idle_again recovery signed

/-! ## Observation and certificate support -/

/-- Record the exact released bytes only upon receipt and verification.
The caller supplies the registered key and the original signed message. -/
def Signer.observe (k : Signer) (x : AcceptedBlock C 2) (v : Verified) : Verified :=
  if (k.sign (body x)).length = 64 ∧ k.verify 3 (body x) (k.sign (body x)) = true then
    Event.insert ⟨3, 1, .prevote, x.val, body x, k.sign (body x), encoded x⟩ v
  else v

/-- Even the first successful delivery can add only validator 3's vote
for this exact round, phase and target to an arbitrary observation table. -/
theorem support_iff (signed : k.Checked x) (v : Verified) (phase : Phase) (id r : ℕ)
    (y : AcceptedBlock C 2) :
    RoundBallot.votes (k.observe x v) phase id r y ↔
      RoundBallot.votes v phase id r y ∨ (id = 3 ∧ r = 1 ∧ phase = .prevote ∧ y = x) := by
  unfold Signer.Checked at signed
  rw [Signer.observe, ite_eq_left signed]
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
    · exact ⟨body y, k.sign (body y), encoded y, by simp [Event.insert]⟩

/-- Re-observing an identical verified triple leaves the observation
table unchanged, hence also every later call to the ballot checker. -/
theorem observed_once (k : Signer) (x : AcceptedBlock C 2) (v : Verified) :
    k.observe x (k.observe x v) = k.observe x v := by
  unfold Signer.observe
  split
  · funext id msg sig
    simp [Event.insert]
  · rfl

/-- A certificate cannot count the same signer twice, even with
different signatures and otherwise sufficient distinct support. -/
theorem duplicate_rejected (C : Committee ℕ) (height : ℕ) (v : Verified)
    (r : ℕ) (phase : Phase) (target : VoteTarget) (id : ℕ) (a b : Bytes)
    (pre mid post : List Ballot) :
    check C height v r phase target (pre ++ (id, a) :: (mid ++ (id, b) :: post)) = false := by
  have dup : ¬ ((pre ++ (id, a) :: (mid ++ (id, b) :: post)).map Prod.fst).Nodup := by
    intro unique
    rw [List.map_append] at unique
    have rest := (List.nodup_append.mp unique).2.1
    exact (List.nodup_cons.mp rest).1 (by simp)
  simp only [List.map_append, List.map_cons] at dup
  unfold check
  split <;> simp [checkSupport, dup]

end HomotopicalEncryption.Protocol.Consensus.RoundResend
