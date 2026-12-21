module

public import Protocol.Consensus.RoundOpportunity

@[expose] public section

/-!
# From a compact signer to a replay journal

At a single height the signer keeps a cursor and a lock. A peer stores
certificates by phase, reservation round and admitted target. Its replaceable
latest-certificate cache plays no role here. The table and released messages
are ghost history for the proof. No transition consults them to authorize a
vote. In particular a staged certificate alone never establishes a lock.

A step models a successful operation after recovery of the authenticated
snapshot and guard. A crash may leave only a staged file, or a reservation
without a released signature. Exact retries can release the current message
again. Decoding, durable storage, one signer per key and authentication of
the observed messages are external obligations.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundJournal

open RoundLock (AcceptedBlock)
open RoundBallot (Phase Verified check message?)
open RoundReplay (Row Journal prevoteOK precommitOK)
open ValidatorRegistry (Ballot)
open Evidence.TransferCodec (Bytes)

variable {C : Committee ℕ} {height : ℕ}

inductive Cursor (C : Committee ℕ) (height : ℕ)
  | idle
  | vote (r : ℕ) (phase : Phase) (target : AcceptedBlock C height)
  | closed (r : ℕ)

/-- The first wholly unused round. -/
def Cursor.limit : Cursor C height → ℕ
  | .idle => 0
  | .vote r _ _ | .closed r => r + 1

/-- A precommit can still follow a prevote in its own round. -/
def Cursor.nextCommit : Cursor C height → ℕ
  | .vote r .prevote _ => r
  | other => other.limit

theorem Cursor.bounds (c : Cursor C height) :
    c.nextCommit ≤ c.limit ∧ c.limit ≤ c.nextCommit + 1 := by
  cases c with
  | vote r phase _ => cases phase <;> simp [nextCommit, limit]
  | _ => simp [nextCommit, limit]

abbrev EvidenceFile (C : Committee ℕ) (height : ℕ) :=
  Phase × ℕ × AcceptedBlock C height × ℕ × List Ballot

abbrev Table (C : Committee ℕ) (height : ℕ) := ℕ → Row C height

structure State (C : Committee ℕ) (height : ℕ) where
  cursor : Cursor C height := .idle
  locked : Option (ℕ × AcceptedBlock C height) := none
  files : List (EvidenceFile C height) := []
  table : Table C height := fun _ => {}
  released : List Bytes := []

/-- Only a change away from a lock needs a journal justification.
An optional certificate for an unchanged target can be omitted on replay. -/
inductive Permitted (v : Verified) (s : State C height) (r : ℕ)
    (x : AcceptedBlock C height) : Option (ℕ × List Ballot) → Prop
  | same (safe : ∀ l y, s.locked = some (l, y) → x = y) : Permitted v s r x none
  | switch {l k y votes} (old : s.locked = some (l, y)) (later : l < k) (prior : k < r)
      (file : (.prevote, r, x, k, votes) ∈ s.files)
      (valid : check C height v k .prevote x.val votes = true) :
      Permitted v s r x (some (k, votes))

def reserve (s : State C height) (r : ℕ) (x : AcceptedBlock C height)
    (proof : Option (ℕ × List Ballot)) : State C height :=
  { s with cursor := .vote r .prevote x
           table := Function.update s.table r { prevote := some x, justification := proof } }

def commit (s : State C height) (r : ℕ) (x : AcceptedBlock C height)
    (shares : List Ballot) : State C height :=
  { s with cursor := .vote r .precommit x
           locked := some (r, x)
           table := Function.update s.table r { s.table r with precommit := some (x, shares) } }

/-- Reserve and release are distinct. A timeout can skip any number of
rounds or close the current step. A retry never rewrites the journal. -/
inductive Reachable (v : Verified) : State C height → Prop
  | init : Reachable v {}
  | stage {s p r x k votes} (prev : Reachable v s)
      (unused : ∀ j bs, (p, r, x, j, bs) ∉ s.files) :
      Reachable v { s with files := (p, r, x, k, votes) :: s.files }
  | prevote {s r x proof} (prev : Reachable v s) (fresh : s.cursor.limit ≤ r)
      (fits : r < 2^64) (ok : Permitted v s r x proof) :
      Reachable v (reserve s r x proof)
  | precommit {s r x votes} (prev : Reachable v s) (fresh : s.cursor.nextCommit ≤ r)
      (fits : r < 2^64) (file : (.precommit, r, x, r, votes) ∈ s.files)
      (valid : check C height v r .prevote x.val votes = true) :
      Reachable v (commit s r x votes)
  | timeout {s r} (prev : Reachable v s) (forward : s.cursor.limit ≤ r + 1)
      (fits : r < 2^64) : Reachable v { s with cursor := .closed r }
  | release {s r p x msg} (prev : Reachable v s) (latest : s.cursor = .vote r p x)
      (bytes : message? r p x.val = some msg) :
      Reachable v { s with released := msg :: s.released }

variable {v : Verified} {s : State C height} {r : ℕ} {x : AcceptedBlock C height}
  {proof : Option (ℕ × List Ballot)} {shares : List Ballot}

def pick (t : Table C height) (p : Phase) (k : ℕ) :=
  match p with
  | .prevote => (t k).prevote
  | .precommit => (t k).precommit.map Prod.fst

def prior (t : Table C height) := RoundLock.lock (pick t .precommit)

structure Checked (v : Verified) (files : List (EvidenceFile C height)) (r : ℕ)
    (old : Option (ℕ × AcceptedBlock C height)) (a : Row C height) : Prop where
  pv : prevoteOK v r old a = true
  pc : precommitOK v r a = true
  change : ∀ x k bs, a.prevote = some x → a.justification = some (k, bs) →
    (.prevote, r, x, k, bs) ∈ files
  backing : ∀ x bs, a.precommit = some (x, bs) → (.precommit, r, x, r, bs) ∈ files

private theorem silent (v : Verified) (files : List (EvidenceFile C height)) (r old) :
    Checked v files r old {} :=
  ⟨rfl, rfl, by simp, by simp⟩

structure Consistent (v : Verified) (s : State C height) : Prop where
  fits : s.cursor.limit ≤ 2^64
  empty : ∀ k, s.cursor.limit ≤ k → s.table k = {}
  free : ∀ k, s.cursor.nextCommit ≤ k → (s.table k).precommit = none
  agrees : ∀ k, s.cursor.nextCommit ≤ k → prior s.table k = s.locked
  legal : ∀ k, Checked v s.files k (prior s.table k) (s.table k)
  latest : ∀ k p y, s.cursor = .vote k p y → pick s.table p k = some y
  origin : ∀ msg ∈ s.released, ∃ k p y, pick s.table p k = some y ∧ message? k p y.val = some msg

private theorem before (t : Table C height) (r : ℕ) (a : Row C height) (k : ℕ) (le : k ≤ r) :
    prior (Function.update t r a) k = prior t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold prior at *
    simp only [RoundLock.lock, ih (by omega)]
    simp [pick, Function.update_of_ne (show k ≠ r by omega)]

private theorem after (t : Table C height) (r : ℕ) (a : Row C height)
    (empty : ∀ k, r < k → t k = {}) (k : ℕ) (lt : r < k) :
    prior (Function.update t r a) k =
      match a.precommit with
      | none => prior t r
      | some (y, _) => some (r, y) := by
  induction k, lt using Nat.le_induction with
  | base =>
    change RoundLock.lock _ (r+1) = _
    rw [RoundLock.lock]
    have h := before t r a r le_rfl
    unfold prior at h
    rw [h]
    simp [pick]
    cases a.precommit <;> rfl
  | succ k hk ih =>
    change RoundLock.lock _ (k+1) = _
    rw [RoundLock.lock]
    simp [pick, Function.update_of_ne (show k ≠ r by omega), empty k hk]
    exact ih

private theorem Consistent.write (h : Consistent v s) {a : Row C height}
    (fresh : s.cursor.nextCommit ≤ r) (ok : Checked v s.files r s.locked a) (k : ℕ) :
    Checked v s.files k (prior (Function.update s.table r a) k)
      (Function.update s.table r a k) := by
  rcases lt_trichotomy k r with lt | eq | gt
  · rw [before _ _ _ _ lt.le, Function.update_of_ne lt.ne]
    exact h.legal k
  · subst k
    rw [Function.update_self, before _ _ _ _ le_rfl, h.agrees r fresh]
    exact ok
  · rw [Function.update_of_ne gt.ne', h.empty k (s.cursor.bounds.2.trans (by omega))]
    exact silent _ _ _ _

private theorem Consistent.preserve (h : Consistent v s) {a : Row C height}
    (same : ∀ p y, pick s.table p r = some y →
      pick (Function.update s.table r a) p r = some y) :
    ∀ msg ∈ s.released, ∃ k p y, pick (Function.update s.table r a) p k = some y ∧
      message? k p y.val = some msg := by
  intro msg seen
  obtain ⟨k, p, y, chosen, bytes⟩ := h.origin msg seen
  refine ⟨k, p, y, ?_, bytes⟩
  by_cases eq : k = r
  · subst k
    exact same _ _ chosen
  · simpa [pick, Function.update_of_ne eq] using chosen

private theorem Permitted.checked (ok : Permitted v s r x proof) :
    Checked v s.files r s.locked { prevote := some x, justification := proof } := by
  cases ok with
  | same safe =>
    refine ⟨?_, rfl, by simp, by simp⟩
    cases old : s.locked with
    | none => rfl
    | some pair =>
      obtain ⟨l, y⟩ := pair
      simp [prevoteOK, safe l y old]
  | switch old later prior file valid =>
    refine ⟨?_, rfl, ?_, by simp⟩
    · simp [prevoteOK, old, later, prior, valid]
    · intro y k bs hy hs
      obtain rfl := Option.some.inj hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact file

private theorem Consistent.prevote (h : Consistent v s) (fresh : s.cursor.limit ≤ r)
    (fits : r < 2^64) (ok : Permitted v s r x proof) :
    Consistent v (reserve s r x proof) := by
  have first := s.cursor.bounds.1.trans fresh
  have blank : ∀ k, r ≤ k → s.table k = {} := fun k hk => h.empty k (fresh.trans hk)
  refine ⟨fits, ?_, ?_, ?_, h.write first ok.checked, ?_, h.preserve ?_⟩
  · intro k hk
    change r + 1 ≤ k at hk
    simp [reserve, Function.update_of_ne (show k ≠ r by omega), blank k (by omega)]
  · intro k hk
    change r ≤ k at hk
    rcases hk.eq_or_lt with eq | lt
    · subst k
      simp [reserve]
    · simp [reserve, Function.update_of_ne lt.ne', blank k lt.le]
  · intro k hk
    change r ≤ k at hk
    rcases hk.eq_or_lt with eq | lt
    · subst k
      exact (before _ _ _ _ le_rfl).trans (h.agrees _ first)
    · unfold reserve
      dsimp only
      rw [after _ _ _ (fun i hi => blank i hi.le) _ lt]
      exact h.agrees _ first
  · intro k p y eq
    simp only [reserve, Cursor.vote.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    simp [pick, reserve]
  · intro p y chosen
    cases p <;> simp [pick, blank r le_rfl] at chosen

private theorem Consistent.precommit (h : Consistent v s) (fresh : s.cursor.nextCommit ≤ r)
    (fits : r < 2^64) (file : (.precommit, r, x, r, shares) ∈ s.files)
    (valid : check C height v r .prevote x.val shares = true) :
    Consistent v (commit s r x shares) := by
  have blank : ∀ k, r < k → s.table k = {} :=
    fun k hk => h.empty k (s.cursor.bounds.2.trans (by omega))
  have prev := h.legal r
  rw [h.agrees _ fresh] at prev
  refine ⟨fits, ?_, ?_, ?_, h.write fresh ?_, ?_, h.preserve ?_⟩
  · intro k hk
    change r < k at hk
    simp [commit, Function.update_of_ne hk.ne', blank k hk]
  · intro k hk
    change r < k at hk
    simp [commit, Function.update_of_ne hk.ne', blank k hk]
  · intro k hk
    change r < k at hk
    unfold commit
    dsimp only
    rw [after _ _ _ blank _ hk]
  · refine ⟨?_, valid, prev.change, ?_⟩
    · simpa [prevoteOK] using prev.pv
    · intro y bs stored
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stored)
      exact file
  · intro k p y eq
    simp only [commit, Cursor.vote.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    simp [pick, commit]
  · intro p y chosen
    cases p with
    | prevote => simpa [pick] using chosen
    | precommit => simp [pick, h.free _ fresh] at chosen

theorem Reachable.consistent (run : Reachable v s) : Consistent v s := by
  induction run with
  | init =>
    refine ⟨Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ => silent _ _ _ _,
      by simp, by simp⟩
    intro k _
    induction k with
    | zero => rfl
    | succ k ih => exact ih (Nat.zero_le _)
  | stage _ _ ih =>
    refine ⟨ih.fits, ih.empty, ih.free, ih.agrees, ?_, ih.latest, ih.origin⟩
    intro k
    have c := ih.legal k
    exact ⟨c.pv, c.pc, fun x j bs pv eq => List.mem_cons_of_mem _ (c.change x j bs pv eq),
      fun x bs eq => List.mem_cons_of_mem _ (c.backing x bs eq)⟩
  | prevote _ fresh fits ok ih => exact ih.prevote fresh fits ok
  | precommit _ fresh fits file valid ih => exact ih.precommit fresh fits file valid
  | @timeout st k _ forward fits ih =>
    have le := st.cursor.bounds.1.trans forward
    exact ⟨fits, fun i hi => ih.empty i (forward.trans hi), fun i hi => ih.free i (le.trans hi),
      fun i hi => ih.agrees i (le.trans hi), ih.legal, by simp, ih.origin⟩
  | release _ latest bytes ih =>
    refine ⟨ih.fits, ih.empty, ih.free, ih.agrees, ih.legal, ih.latest, ?_⟩
    intro msg seen
    rcases List.mem_cons.mp seen with eq | rest
    · subst msg
      exact ⟨_, _, _, ih.latest _ _ _ latest, bytes⟩
    · exact ih.origin msg rest

/-- The list is a proof witness. A large timeout gap needs no empty files. -/
def State.journal (s : State C height) : Journal C height :=
  (List.range s.cursor.limit).map s.table

namespace Reachable

variable (run : Reachable v s)
include run

theorem row (k : ℕ) : RoundReplay.row s.journal k = s.table k := by
  by_cases h : k < s.cursor.limit
  · simp [RoundReplay.row, State.journal, h]
  · have le := Nat.le_of_not_gt h
    have short : s.journal.length ≤ k := by simpa [State.journal] using le
    simp [RoundReplay.row, List.getElem?_eq_none short, run.consistent.empty _ le]

theorem selected (p : Phase) (k : ℕ) : RoundReplay.selected s.journal p k = pick s.table p k := by
  cases p <;> simp [RoundReplay.selected, pick, run.row]

theorem saved (k : ℕ) : RoundReplay.saved s.journal k = prior s.table k := by
  unfold RoundReplay.saved prior
  rw [show RoundReplay.selected s.journal .precommit = pick s.table .precommit from
    funext (run.selected .precommit)]

/-- Both vote checks hold at every journal index, including skipped and
reserved but unpublished rounds. No replay hypothesis is needed. -/
theorem replay : RoundReplay.replay v s.journal = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa [State.journal] using run.consistent.fits),
    List.all_eq_true.mpr ?_⟩
  intro k _
  rw [run.row, run.saved]
  exact Bool.and_eq_true_iff.mpr ⟨(run.consistent.legal k).pv, (run.consistent.legal k).pc⟩

/-- On any fresh round, the compact lock is exactly the last reservation. -/
theorem lock_eq (k : ℕ) (fresh : s.cursor.nextCommit ≤ k) :
    RoundReplay.saved s.journal k = s.locked :=
  (run.saved k).trans (run.consistent.agrees k fresh)

/-- The active lock points to the retained, verified same-round prevotes.
The file selected by a lock may be older than the replaceable latest cache. -/
theorem retained (locked : s.locked = some (r, x)) :
    ∃ bs, (.precommit, r, x, r, bs) ∈ s.files ∧
      (RoundReplay.row s.journal r).precommit = some (x, bs) ∧
      check C height v r .prevote x.val bs = true := by
  obtain ⟨_, bs, stored, signed⟩ := RoundOpportunity.backing run.replay
    ((run.lock_eq _ s.cursor.bounds.1).trans locked)
  refine ⟨bs, (run.consistent.legal r).backing _ _ ?_, stored, signed⟩
  rwa [run.row] at stored

/-- A prevote against a lock has a retained justification strictly
between the lock and the new reservation, even after subsequent changes. -/
theorem switched {l : ℕ} {y : AcceptedBlock C height}
    (locked : RoundReplay.saved s.journal r = some (l, y))
    (chosen : RoundReplay.selected s.journal .prevote r = some x) (changed : x ≠ y) :
    ∃ k bs, l < k ∧ k < r ∧ (.prevote, r, x, k, bs) ∈ s.files ∧
      check C height v k .prevote x.val bs = true := by
  have ok := (RoundReplay.checked_row run.replay r).1
  change (RoundReplay.row s.journal r).prevote = some x at chosen
  unfold prevoteOK at ok
  rw [chosen, locked] at ok
  rcases Bool.or_eq_true_iff.mp ok with eq | justified
  · exact (changed (Subtype.ext (Evidence.TransferCodec.encodeVoteTarget_injective
      (of_decide_eq_true eq)))).elim
  obtain ⟨⟨k, bs⟩, stored, good⟩ := (Option.any_eq_true ..).mp justified
  obtain ⟨between, valid⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨later, earlier⟩ := of_decide_eq_true between
  rw [run.row] at stored chosen
  exact ⟨k, bs, later, earlier, (run.consistent.legal r).change _ _ _ chosen stored, valid⟩

/-- Authenticity connects each observed message to a release by this key.
The signer transitions establish its exact reservation. -/
theorem origin {id : ℕ} (auth : ∀ msg sig, v id msg sig = true → msg ∈ s.released) :
    RoundReplay.Origin v s.journal id := by
  intro msg sig seen
  obtain ⟨k, p, y, chosen, encoded⟩ := run.consistent.origin msg (auth msg sig seen)
  exact ⟨k, p, y, (run.selected p k).trans chosen, encoded⟩

end Reachable

/-- Supply checked histories for the existing agreement and rotation results.
The faulty set need not obey the machine. -/
def trace (states : ℕ → State C height) (faulty : Finset ℕ) (registered : faulty ⊆ C.members)
    (below : 3 * C.supportWeight faulty < C.totalWeight)
    (runs : ∀ i ∈ C.members, i ∉ faulty → Reachable v (states i))
    (auth : ∀ i ∈ C.members, i ∉ faulty → ∀ msg sig, v i msg sig = true →
      msg ∈ (states i).released) : RoundReplay.Trace C height v where
  faulty := faulty
  registered := registered
  below := below
  journal i := (states i).journal
  checked i hi honest := (runs i hi honest).replay
  origin i hi honest := (runs i hi honest).origin (auth i hi honest)

end HomotopicalEncryption.Protocol.Consensus.RoundJournal
