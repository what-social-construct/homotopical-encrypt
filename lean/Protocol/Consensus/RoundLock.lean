module

public import Protocol.Consensus.Quorum

@[expose] public section

/-!
# A two-phase safety model at one height

This candidate discipline separates a consensus round from the original
proposal inside the block. A later round can propose the identical block.
The phase-zero development certificate is not a precommit certificate.

An honest signer records at most one prevote and one precommit per round.
Precommit requires a same-round prevote quorum and replaces the lock.
Abstention (including a timeout) keeps the lock. To prevote a different
block, the signer must have a prevote quorum for it strictly between the
lock round and the current round. A restart must preserve the local record.

The model concerns authenticated votes under one committee and height.
It proves safety, without a network schedule, proposer rule or progress
assumption. Linking signatures and crash recovery to these traces is separate.
-/

namespace HomotopicalEncryption.Protocol.Consensus.RoundLock

/-- The original complete target stays fixed when the outer round changes. -/
abbrev AcceptedBlock (C : Committee ℕ) (height : ℕ) :=
  { t : VoteTarget // C.BindsProposal t.proposal ∧ t.proposal.height = height ∧ t.IsAccept }

variable {Block : Type} {C : Committee ℕ}

/-- Faulty signers may appear on several values in one phase. -/
abbrev Votes (Block : Type) := ℕ → ℕ → Block → Prop

def Quorum (C : Committee ℕ) (votes : Votes Block) (round : ℕ) (value : Block) : Prop :=
  ∃ signers, C.IsQuorum signers ∧ ∀ id ∈ signers, votes id round value

/-- Every nonempty precommit replaces the lock. The first round starts unlocked. -/
def lock (precommit : ℕ → Option Block) : ℕ → Option (ℕ × Block)
  | 0 => none
  | r + 1 => match precommit r with
    | none => lock precommit r
    | some value => some (r, value)

/-- A single local history must account for every observed honest signature.
Votes can be absent from the delivered trace. An unseen precommit still locks. -/
structure LocalHistory (C : Committee ℕ) (prevotes precommits : Votes Block) (id : ℕ) where
  prevote : ℕ → Option Block
  precommit : ℕ → Option Block
  sawPrevote : ∀ r v, prevotes id r v → prevote r = some v
  sawPrecommit : ∀ r v, precommits id r v → precommit r = some v
  backed : ∀ r v, precommit r = some v → Quorum C prevotes r v
  respectsLock : ∀ r v l x, prevote r = some v → lock precommit r = some (l, x) →
    v = x ∨ ∃ k, l < k ∧ k < r ∧ Quorum C prevotes k v

structure Execution (C : Committee ℕ) (Block : Type) where
  prevotes : Votes Block
  precommits : Votes Block
  faulty : Finset ℕ
  registered : faulty ⊆ C.members
  below : 3 * C.supportWeight faulty < C.totalWeight
  honest : ∀ id, id ∈ C.members → id ∉ faulty →
    LocalHistory C prevotes precommits id

namespace Execution

variable (run : Execution C Block) {i j : ℕ} {x y : Block}

/-- One honest voter in the intersection fixes the common prevote. -/
theorem prevote_unique (first : Quorum C run.prevotes i x)
    (second : Quorum C run.prevotes i y) : x = y := by
  obtain ⟨s, hs, vs⟩ := first
  obtain ⟨t, ht, vt⟩ := second
  obtain ⟨id, a, b, good⟩ :=
    C.quorum_intersection_contains_nonfaulty hs ht run.registered run.below
  let h := run.honest id (hs.1 a) good
  exact Option.some.inj ((h.sawPrevote i x (vs id a)).symm.trans (h.sawPrevote i y (vt id b)))

theorem precommit_backed (committed : Quorum C run.precommits i x) :
    Quorum C run.prevotes i x := by
  obtain ⟨s, hs, vs⟩ := committed
  obtain ⟨id, a, _, good⟩ :=
    C.quorum_intersection_contains_nonfaulty hs hs run.registered run.below
  let h := run.honest id (hs.1 a) good
  exact h.backed i x (h.sawPrecommit i x (vs id a))

/-- Up to a putative first conflicting quorum, an honest committer keeps
the same locked block. Its lock round can advance, including after a restart. -/
private theorem lock_until {id : ℕ} (h : LocalHistory C run.prevotes run.precommits id)
    (signed : run.precommits id i x) (later : i < j)
    (earlier : ∀ k, i < k → k < j → ∀ z, Quorum C run.prevotes k z → z = x) :
    ∃ l, i ≤ l ∧ lock h.precommit j = some (l, x) := by
  suffices ∀ n, i + 1 ≤ n → n ≤ j → ∃ l, i ≤ l ∧ lock h.precommit n = some (l, x) from
    this j later le_rfl
  intro n start
  induction n, start using Nat.le_induction with
  | base =>
    intro _
    exact ⟨i, le_rfl, by simp [lock, h.sawPrecommit i x signed]⟩
  | succ n hn ih =>
    intro bound
    cases chosen : h.precommit n with
    | none =>
      obtain ⟨l, il, eq⟩ := ih (by omega)
      exact ⟨l, il, by simp [lock, chosen, eq]⟩
    | some z =>
      have same := earlier n hn bound z (h.backed n z chosen)
      exact ⟨n, by omega, by simp [lock, chosen, same]⟩

/-- A later conflicting prevote quorum would require a strictly earlier
conflicting prevote quorum, still later than the initial commit. -/
theorem prevote_after_commit (committed : Quorum C run.precommits i x)
    (later : i < j) (next : Quorum C run.prevotes j y) : y = x := by
  induction j using Nat.strong_induction_on generalizing y with
  | h j ih =>
    obtain ⟨s, hs, vs⟩ := committed
    obtain ⟨t, ht, vt⟩ := next
    obtain ⟨id, a, b, good⟩ :=
      C.quorum_intersection_contains_nonfaulty hs ht run.registered run.below
    let h := run.honest id (hs.1 a) good
    obtain ⟨l, il, saved⟩ := run.lock_until h (vs id a) later
      (fun k akt kj z proof => ih k kj akt proof)
    rcases h.respectsLock j y l x (h.sawPrevote j y (vt id b)) saved with same | ⟨k, lk, kj, q⟩
    · exact same
    · exact ih k kj (lt_of_le_of_lt il lk) q

/-- Two strict precommit quorums agree even if their rounds differ. -/
theorem agreement (first : Quorum C run.precommits i x)
    (second : Quorum C run.precommits j y) : x = y := by
  rcases lt_trichotomy i j with before | same | after
  · exact (run.prevote_after_commit first before (run.precommit_backed second)).symm
  · subst j
    exact run.prevote_unique (run.precommit_backed first) (run.precommit_backed second)
  · exact run.prevote_after_commit second after (run.precommit_backed first)

end Execution

/-- Specialization to complete accepted targets of the pinned epoch and height. -/
theorem committed_target_eq {height i j : ℕ} (run : Execution C (AcceptedBlock C height))
    {x y : AcceptedBlock C height} (first : Quorum C run.precommits i x)
    (second : Quorum C run.precommits j y) : x.val = y.val :=
  congrArg Subtype.val (run.agreement first second)

end HomotopicalEncryption.Protocol.Consensus.RoundLock
