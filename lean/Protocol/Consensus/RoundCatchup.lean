module

public import Protocol.Consensus.RoundEntry

@[expose] public section

/-!
# Finite failed turns, authenticated catch-up and a checked decision

Each of the three responders can follow a different finite path. A failed
turn can include signer operations and new locks before a local timeout or
a jump to the second-highest reported round. Reports are authenticated
status messages in this epoch and height. They are not prevote certificates.
All operation times use one clock. No sender timestamp is trusted.

We require the paths to reach a common turn. We derive fresh journals,
retention, the entry interval and proposer coverage there. Nothing forces
the paths to converge, the network to stabilize, or the signer and status
observations to be faithful to real disk and network events.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundCatchup

open RoundBallot (Verified check message?)
open RoundJournal (State Reachable Permitted reserve commit)
open RoundOpportunity (Window Inputs Retains)
open RoundEntry (Aligned Exchange Limits Timely Stages CheckedBy)

variable {C : Committee ℕ} {height : ℕ} {v : Verified}

/-! ## Signer operations within a failed turn -/

/-- A finite extension from this signer's actual state. Only reservations
for the current turn are allowed. Staging and release are separate operations. -/
inductive Work (v : Verified) (r : ℕ) (a : State C height) : State C height → Prop
  | idle : Work v r a a
  | stage {s p x k votes} (before : Work v r a s)
      (unused : ∀ j bs, (p, r, x, j, bs) ∉ s.files) :
      Work v r a { s with files := (p, r, x, k, votes) :: s.files }
  | prevote {s x proof} (before : Work v r a s) (fresh : s.cursor.limit ≤ r)
      (ok : Permitted v s r x proof) : Work v r a (reserve s r x proof)
  | precommit {s x votes} (before : Work v r a s) (fresh : s.cursor.nextCommit ≤ r)
      (file : (.precommit, r, x, r, votes) ∈ s.files)
      (valid : check C height v r .prevote x.val votes = true) :
      Work v r a (commit s r x votes)
  | release {s p x msg} (before : Work v r a s) (latest : s.cursor = .vote r p x)
      (bytes : message? r p x.val = some msg) :
      Work v r a { s with released := msg :: s.released }

variable {a b : State C height} {r j : ℕ}

theorem Work.legal (work : Work v r a b) (prior : Reachable v a)
    (fresh : a.cursor.limit ≤ r) (fits : r < 2^64) :
    Reachable v b ∧ b.cursor.limit ≤ r + 1 := by
  induction work with
  | idle => exact ⟨prior, Nat.le_succ_of_le fresh⟩
  | stage _ unused ih => exact ⟨.stage ih.1 unused, ih.2⟩
  | prevote _ free ok ih => exact ⟨.prevote ih.1 free fits ok, le_rfl⟩
  | precommit _ free file valid ih => exact ⟨.precommit ih.1 free fits file valid, le_rfl⟩
  | release _ latest bytes ih => exact ⟨.release ih.1 latest bytes, ih.2⟩

/-- The backing files and all rows strictly before this turn survive,
even if a successful precommit replaces the old active lock. -/
theorem Work.preserve (work : Work v r a b) :
    a.files ⊆ b.files ∧ ∀ k < r, b.table k = a.table k := by
  induction work with
  | idle => exact ⟨List.Subset.refl _, fun _ _ => rfl⟩
  | stage _ _ ih => exact ⟨fun _ mem => List.mem_cons_of_mem _ (ih.1 mem), ih.2⟩
  | prevote _ _ _ ih =>
    exact ⟨ih.1, fun k hk => (Function.update_of_ne hk.ne _ _).trans (ih.2 k hk)⟩
  | precommit _ _ _ _ ih =>
    exact ⟨ih.1, fun k hk => (Function.update_of_ne hk.ne _ _).trans (ih.2 k hk)⟩
  | release _ _ _ ih => exact ih

/-- Close through the predecessor of the newly entered round. -/
def close (s : State C height) (j : ℕ) : State C height :=
  { s with cursor := .closed (j - 1) }

theorem close_preserves (prior : Reachable v b) (limit : b.cursor.limit ≤ r + 1)
    (later : r < j) (fits : j < 2^64) :
    Reachable v (close b j) ∧ (close b j).cursor.limit = j ∧
    (close b j).locked = b.locked ∧ (close b j).files = b.files ∧
    ∀ k, RoundReplay.row (close b j).journal k = RoundReplay.row b.journal k := by
  have reached : Reachable v (close b j) := .timeout prior (by omega) (by omega)
  refine ⟨reached, ?_, rfl, rfl, fun k => (reached.row k).trans (prior.row k).symm⟩
  change j - 1 + 1 = j
  omega

/-! ## What licenses a jump -/

/-- The times are actual emission and verified receipt on the common clock. -/
structure Report where
  sender : ℕ
  round : ℕ
  sent : ℕ
  received : ℕ

/-- The externally authenticated status log, scoped to this committee and
height. Honest reports reflect genuine progress at emission. An outsider
may report any round, but cannot report under another registered key. -/
structure Feed (w : Window C height) where
  accepted : ℕ → Report → Prop
  present : ℕ → ℕ → ℕ → Prop
  registered : ∀ i m, accepted i m →
    m.sender ∈ C.members ∧ m.sender ≠ i ∧ m.sent ≤ m.received
  accurate : ∀ i m, accepted i m → m.sender ∉ w.trace.faulty →
    present m.sender m.round m.sent

variable {w : Window C height} {f : Feed w} {i t : ℕ} {p q : Report}

/-- One sender at or above the jump and the largest round among *other*
senders. Older reports from either sender cannot create a second identity. -/
structure Second (f : Feed w) (i t : ℕ) (p q : Report) : Prop where
  first : f.accepted i p
  second : f.accepted i q
  distinct : p.sender ≠ q.sender
  seen : p.received ≤ t ∧ q.received ≤ t
  order : q.round ≤ p.round
  maximal : ∀ m, f.accepted i m → m.received ≤ t → m.sender ≠ p.sender → m.round ≤ q.round

theorem Second.unique {u z : Report} (h : Second f i t p q) (other : Second f i t u z) :
    q.round = z.round := by
  have bound : ∀ {x y a b}, Second f i t x y → Second f i t a b → b.round ≤ y.round := by
    intro x y a b left right
    by_cases same : b.sender = x.sender
    · exact right.order.trans (left.maximal a right.first right.seen.1
        (fun eq => right.distinct (eq.trans same.symm)))
    · exact left.maximal b right.second right.seen.2 same
  exact Nat.le_antisymm (bound other h) (bound h other)

/-- A single key cannot push the jump above all honest senders' rounds.
Either witness may be faulty. The claim is about historical presence,
not whether the sender still occupies that round at receipt. -/
theorem Second.honest (h : Second f i t p q) :
    ∃ id ∈ w.ids, id ≠ i ∧ ∃ k ≥ q.round, ∃ emitted ≤ t, f.present id k emitted := by
  obtain ⟨hp, np, tp⟩ := f.registered i p h.first
  obtain ⟨hq, nq, tq⟩ := f.registered i q h.second
  by_cases a : p.sender ∈ w.ids
  · exact ⟨p.sender, a, np, p.round, h.order, p.sent, tp.trans h.seen.1,
      f.accurate i p h.first (w.honest _ a)⟩
  have b : q.sender ∈ w.ids := by
    by_contra absent
    have sub := Finset.insert_subset hq (Finset.insert_subset hp w.registered)
    have count := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [h.distinct.symm, absent]),
      Finset.card_insert_of_notMem (by simpa using a),
      List.toFinset_card_of_nodup w.sorted.nodup, w.three, w.roster, Finset.card_range] at count
    contradiction
  exact ⟨q.sender, b, nq, q.round, le_rfl, q.sent, tq.trans h.seen.2,
    f.accurate i q h.second (w.honest _ b)⟩

/-- W is the local timeout and R bounds the work of advancing. For a
jump, both reports were sent by entry + F and delivered within D. -/
structure Clock where
  W : ℕ
  R : ℕ
  F : ℕ
  D : ℕ

def Clock.jumpCost (c : Clock) := min c.W (c.F + c.D) + c.R

def trigger (t : ℕ) (p q : Report) := max t (max p.received q.received)

/-- A timeout consumes one round. A jump skips directly to the second
reported round. Its triggering records may have arrived before local entry. -/
inductive Exit (f : Feed w) (c : Clock) (i r t : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | timeout {u} (waited : t + c.W ≤ u) (advanced : u ≤ t + c.W + c.R) :
      Exit f c i r t (r + 1) u 1 0
  | jump {p q u} (reports : Second f i (trigger t p q) p q) (later : r < q.round)
      (before : trigger t p q ≤ t + c.W)
      (sent : p.sent ≤ t + c.F ∧ q.sent ≤ t + c.F)
      (delivered : p.received ≤ p.sent + c.D ∧ q.received ≤ q.sent + c.D)
      (started : trigger t p q ≤ u) (advanced : u ≤ trigger t p q + c.R) :
      Exit f c i r t q.round u 0 1

variable {c : Clock} {u n k : ℕ}

theorem Exit.bounds (step : Exit f c i r t j u n k) :
    r < j ∧ t + n * c.W ≤ u ∧ u ≤ t + n * (c.W + c.R) + k * c.jumpCost := by
  cases step with
  | timeout waited advanced => simpa [Nat.add_assoc] using And.intro waited advanced
  | jump _ later before sent delivered started advanced =>
    simp only [zero_mul, one_mul, Nat.add_zero, Clock.jumpCost]
    unfold trigger at *
    omega

theorem Exit.witness (step : Exit f c i r t j u n k) (jump : k = 1) :
    ∃ id ∈ w.ids, id ≠ i ∧ ∃ b ≥ j, ∃ emitted ≤ u, f.present id b emitted := by
  cases step with
  | timeout => contradiction
  | jump reports _ _ _ _ started _ =>
    obtain ⟨id, mem, ne, b, hi, emitted, time, present⟩ := reports.honest
    exact ⟨id, mem, ne, b, hi, emitted, time.trans started, present⟩

/-! ## Different finite paths to a common turn -/

structure Entry (C : Committee ℕ) (height : ℕ) where
  round : ℕ
  tick : ℕ
  state : State C height

/-- Indices count timeouts and jumps separately. No work is performed in
skipped rounds. The last point is an entry, before any work in its turn. -/
inductive Path (f : Feed w) (c : Clock) (i : ℕ) (a : Entry C height) :
    Entry C height → ℕ → ℕ → Prop
  | here : Path f c i a a 0 0
  | more {b n k s j u dn dk} (earlier : Path f c i a b n k)
      (work : Work w.observed b.round b.state s)
      (step : Exit f c i b.round b.tick j u dn dk) (fits : j < 2^64) :
      Path f c i a ⟨j, u, close s j⟩ (n + dn) (k + dk)

namespace Path

variable {first last : Entry C height} (path : Path f c i first last n k)
include path

theorem bounds :
    first.round + n + k ≤ last.round ∧ first.tick + n * c.W ≤ last.tick ∧
    last.tick ≤ first.tick + n * (c.W + c.R) + k * c.jumpCost := by
  induction path with
  | here => simp
  | more _ _ step _ ih =>
    have elapsed := step.bounds
    have count : ∀ {r t j u n k}, Exit f c i r t j u n k → n + k = 1 := by
      intro _ _ _ _ _ _ h
      cases h <;> rfl
    have single := count step
    simp only [Nat.add_mul]
    omega

theorem reached (prior : Reachable w.observed first.state)
    (fresh : first.state.cursor.limit ≤ first.round) :
    Reachable w.observed last.state ∧ last.state.cursor.limit ≤ last.round := by
  induction path with
  | here => exact ⟨prior, fresh⟩
  | more _ work step fits ih =>
    have later := step.bounds.1
    obtain ⟨legal, limit⟩ := work.legal ih.1 ih.2 (later.trans fits)
    obtain ⟨closed, cursor, _⟩ := close_preserves legal limit later fits
    exact ⟨closed, cursor.le⟩

theorem preserve :
    first.state.files ⊆ last.state.files ∧
      ∀ r < first.round, last.state.table r = first.state.table r := by
  induction path with
  | here => exact ⟨List.Subset.refl _, fun _ _ => rfl⟩
  | more prev work _ _ ih =>
    have elements := work.preserve
    refine ⟨fun _ mem => elements.1 (ih.1 mem), ?_⟩
    intro r lt
    have past := prev.bounds.1
    exact (elements.2 r (by omega)).trans (ih.2 r lt)

/-- The initial lock need not remain active. Its original file and the
reservation it justified still occur in the final replay journal. -/
theorem backing (prior : Reachable w.observed first.state)
    (fresh : first.state.cursor.limit ≤ first.round) {x : RoundLock.AcceptedBlock C height}
    (locked : first.state.locked = some (r, x)) :
    ∃ bs, (.precommit, r, x, r, bs) ∈ last.state.files ∧
      (RoundReplay.row last.state.journal r).precommit = some (x, bs) ∧
      check C height w.observed r .prevote x.val bs = true := by
  have seen := (prior.lock_eq _ (first.state.cursor.bounds.1.trans fresh)).trans locked
  have earlier := (RoundOpportunity.backing prior.replay seen).1
  obtain ⟨bs, file, stored, valid⟩ := prior.retained locked
  refine ⟨bs, path.preserve.1 file, ?_, valid⟩
  rwa [(path.reached prior fresh).1.row, path.preserve.2 _ earlier, ← prior.row]

end Path

/-- The bounds are uniform, but the number of timeouts and jumps may
differ for each signer. Entries at the first points lie between 0 and S. -/
structure Counts where
  S : ℕ
  least : ℕ
  most : ℕ
  jumps : ℕ

def Counts.lower (b : Counts) (c : Clock) := b.least * c.W
def Counts.upper (b : Counts) (c : Clock) :=
  b.S + b.most * (c.W + c.R) + b.jumps * c.jumpCost
def Counts.skew (b : Counts) (c : Clock) := b.upper c - b.lower c

/-- The common pre-voting trace authenticates the observation table.
Its responsive journals describe the endpoints of these paths, not a
truncation. Initial rounds and advance mechanisms can differ. -/
structure Routes (f : Feed w) (c : Clock) (b : Counts) (first : ℕ → Entry C height)
    (states : ℕ → State C height) (entry : ℕ → ℕ) : Prop where
  reached : ∀ i ∈ w.ids, Reachable w.observed (first i).state
  fresh : ∀ i ∈ w.ids, (first i).state.cursor.limit ≤ (first i).round
  started : ∀ i ∈ w.ids, (first i).tick ≤ b.S
  paths : ∀ i ∈ w.ids, ∃ n k, b.least ≤ n ∧ n ≤ b.most ∧ k ≤ b.jumps ∧
    Path f c i (first i) ⟨w.start, entry i, states i⟩ n k
  journals : ∀ i ∈ w.ids, w.trace.journal i = (states i).journal

namespace Routes

variable {b : Counts} {first : ℕ → Entry C height} {states : ℕ → State C height}
  {entry : ℕ → ℕ} (routes : Routes f c b first states entry)

include routes

theorem aligned : Aligned w states := by
  refine ⟨?_, routes.journals, ?_⟩
  · intro i hi
    obtain ⟨_, _, _, _, _, path⟩ := routes.paths i hi
    exact (path.reached (routes.reached i hi) (routes.fresh i hi)).1
  · intro i hi
    obtain ⟨_, _, _, _, _, path⟩ := routes.paths i hi
    exact (path.reached (routes.reached i hi) (routes.fresh i hi)).2

theorem interval (i : ℕ) (hi : i ∈ w.ids) :
    b.lower c ≤ entry i ∧ entry i ≤ b.upper c := by
  obtain ⟨n, k, low, high, jumps, path⟩ := routes.paths i hi
  have early := routes.started i hi
  have lo := Nat.mul_le_mul_right c.W low
  have hi := Nat.mul_le_mul_right (c.W + c.R) high
  have bound := Nat.mul_le_mul_right c.jumpCost jumps
  have elapsed := path.bounds.2
  dsimp only at elapsed
  unfold Counts.lower Counts.upper
  omega

theorem spread (i : ℕ) (hi : i ∈ w.ids) (j : ℕ) (hj : j ∈ w.ids) :
    entry i ≤ entry j + b.skew c := by
  have top := (routes.interval i hi).2
  have bottom := (routes.interval j hj).1
  unfold Counts.skew
  omega

variable {s : Inputs C height} {x : Exchange C height} {l : Limits}

/-- If the common turn belongs to the fourth key, close it with one
additional silent timeout. The skew increases by R, independently of W. -/
theorem successor_entries
    (wait : ∀ i ∈ w.ids, entry i + c.W ≤ s.time.entry i ∧
      s.time.entry i ≤ entry i + c.W + c.R) :
    RoundEntry.Entries w s (b.lower c + c.W) (b.skew c + c.R) := by
  intro i hi
  have old := routes.interval i hi
  have elapsed := wait i hi
  unfold Counts.skew
  omega

theorem progress_after_outsider (missing : w.start % 4 ∉ w.ids)
    (room : w.start + 1 + 3 < 2^64)
    (wait : ∀ i ∈ w.ids, entry i + c.W ≤ s.time.entry i ∧
      s.time.entry i ≤ entry i + c.W + c.R)
    (fits : l.Fits (b.skew c + c.R))
    (delivery : Timely (RoundEntry.successor w states routes.aligned room)
      (RoundEntry.closed w states) x l)
    (kept : Retains w.observed s.observed)
    (stages : Stages (RoundEntry.successor w states routes.aligned room)
      (RoundEntry.closed w states) x s l) :
    let u := RoundEntry.successor w states routes.aligned room
    u.start = w.start + 1 ∧ u.start % 4 ∈ w.ids ∧
    CheckedBy (RoundEntry.run u (RoundEntry.closed w states) x s l)
      (b.lower c + c.W + (b.skew c + c.R + l.G + 4 * l.P + 3 * l.D)) := by
  have proposer := RoundEntry.successor_proposer w states routes.aligned room missing
  exact ⟨rfl, proposer, RoundEntry.progress _ _ x s l
    (RoundEntry.successor_aligned w states routes.aligned room) proposer
    (routes.successor_entries wait) fits delivery kept stages⟩

omit routes

variable (arrivals : Routes f c b first states s.time.entry)
include arrivals

theorem entries : RoundEntry.Entries w s (b.lower c) (b.skew c) := by
  intro i hi
  have interval := arrivals.interval i hi
  unfold Counts.skew
  omega

/-- The gather bound alone gives coverage of the current locks, without
assumptions on the vote traffic or the decision deadline. -/
theorem ready (proposer : w.start % 4 ∈ w.ids) (enough : b.skew c + l.A + l.D ≤ l.G)
    (delivery : Timely w states x l) :
    RoundProposal.Fresh w ∧ RoundProposal.Covers w (RoundEntry.inbox w states x s l) :=
  RoundEntry.ready w states x s l arrivals.aligned proposer arrivals.entries enough delivery

/-- A checked decision in the common turn. The remaining conditions concern
only emission, delivery, verification, local service and expiry in that turn. -/
theorem progress (proposer : w.start % 4 ∈ w.ids) (fits : l.Fits (b.skew c))
    (delivery : Timely w states x l) (kept : Retains w.observed s.observed)
    (stages : Stages w states x s l) :
    CheckedBy (RoundEntry.run w states x s l)
      (b.lower c + (b.skew c + l.G + 4 * l.P + 3 * l.D)) :=
  RoundEntry.progress _ _ x s l arrivals.aligned proposer arrivals.entries fits delivery kept stages

end Routes

/-! ## Examples -/

-- No pair of reports signed by the same key suffices, even if both are
-- authentic and both rounds are in the future.
example : ¬ Second f i 13 ⟨2, 8, 11, 13⟩ ⟨2, 5, 11, 12⟩ := fun h => h.distinct rfl

-- Two local timeouts take this responder from 0 to 2 by tick 11. At
-- tick 13 two different reports support jumping to 5, not to 8. Advancing
-- costs one more tick. Rounds 3 and 4 do not require separate waits.
example (reports : Second f i 13 ⟨2, 8, 11, 13⟩ ⟨3, 5, 11, 12⟩) :
    Path f ⟨5, 1, 1, 2⟩ i ⟨0, 0, {}⟩ ⟨5, 14, {cursor := .closed 4}⟩ 2 1 := by
  let clock : Clock := ⟨5, 1, 1, 2⟩
  have one : Exit f clock i 0 0 1 5 1 0 := .timeout (by decide) (by decide)
  have two : Exit f clock i 1 5 2 11 1 0 := .timeout (by decide) (by decide)
  have jump : Exit f clock i 2 11 5 14 0 1 :=
    .jump (p := ⟨2, 8, 11, 13⟩) (q := ⟨3, 5, 11, 12⟩) reports
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have start : Path f clock i ⟨0, 0, {}⟩ ⟨0, 0, {}⟩ 0 0 := .here
  exact ((start.more .idle one (by decide)).more .idle two (by decide)).more .idle jump (by decide)

-- From initial skew 2, two or three timeouts and at most one jump give
-- [20,40]. A gather of 25 covers the skew and summary costs. At a local
-- timeout of 59 the deadline can meet expiry, so strict slack is necessary.
example :
    let b : Counts := ⟨2, 2, 3, 1⟩
    let c : Clock := ⟨10, 1, 2, 2⟩
    b.lower c = 20 ∧ b.upper c = 40 ∧ b.skew c = 20 ∧
      Limits.Fits ⟨2, 2, 3, 25, 60⟩ (b.skew c) ∧
      ¬ Limits.Fits ⟨2, 2, 3, 25, 59⟩ (b.skew c) := by
  dsimp only [Limits.Fits]
  decide

end HomotopicalEncryption.Protocol.Consensus.RoundCatchup
