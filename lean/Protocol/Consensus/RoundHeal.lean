module

public import Protocol.Consensus.RoundCatchup

@[expose] public section

/-!
# A sufficient restart pattern for common entry after a partition

Two honest responders reopen at the same fresh turn. The third reopens at
an arbitrary earlier turn. Its first pair of distinct future senders drives
the advance. No path to a common destination is supplied. Until overlap,
the status frontier excludes higher rounds and delayed intermediate rounds
at the lagging receiver. The fourth key may remain silent.

Time zero is the first responsive reopen. The emission allowance F includes
any remaining wait for the links to heal. The feed is externally authenticated
and scoped to the actual restarts, committee and height. Receipt includes
verification. At a shared tick any pair that can trigger the rule must give
the same destination. Separate clock-error allowances protect gathering and
expiry. This is a sufficient buffered schedule with bounded work, not a
proof that partitions heal, processes restart, or timers satisfy the bounds.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundHeal

open RoundOpportunity (Window Inputs Retains)
open RoundJournal (State Reachable)
open RoundCatchup (Report Feed Second close close_preserves)
open RoundEntry (Aligned Timely Stages Exchange Limits CheckedBy)

variable {C : Committee ℕ} {height : ℕ} {w : Window C height}

/-- The initial alarm is an actual time. W is the nominal timeout and E
the permitted early expiry in elapsed ticks. S bounds reopening, F bounds
emission after both ends reopen, Dc bounds delivery and R the advance. -/
structure Restart where
  lag : ℕ
  old : ℕ
  boot : ℕ → ℕ
  alarm : ℕ → ℕ
  work : ℕ
  S : ℕ
  F : ℕ
  Dc : ℕ
  R : ℕ
  W : ℕ
  E : ℕ

def Restart.cutoff (a : Restart) := a.S + a.F + a.Dc
def Restart.B (a : Restart) := a.cutoff + a.R

/-- Only the two leading responders must send to the laggard. Any other
eligible report, including a retry, is subject to the same frontier. -/
structure Healing (f : Feed w) (a : Restart) : Prop where
  member : a.lag ∈ w.ids
  behind : a.old < w.start
  online : ∀ i ∈ w.ids, a.boot i ≤ a.S
  timers : ∀ i ∈ w.ids, a.boot i + a.W ≤ a.alarm i + a.E
  slack : a.B + a.E < a.W
  bounded : a.work ≤ a.R
  opened : ∀ m, f.accepted a.lag m → a.boot a.lag ≤ m.received
  frontier : ∀ i ∈ w.ids, ∀ m, f.accepted i m → m.received ≤ a.B → m.round ≤ w.start
  gap : ∀ m, f.accepted a.lag m → m.received ≤ a.cutoff → a.old < m.round → w.start ≤ m.round
  status : ∀ i ∈ w.ids, i ≠ a.lag → ∃ m, f.accepted a.lag m ∧ m.sender = i ∧
    m.round = w.start ∧ max (a.boot i) (a.boot a.lag) ≤ m.sent ∧
    m.sent ≤ max (a.boot i) (a.boot a.lag) + a.F ∧ m.received ≤ m.sent + a.Dc

/-- Raw threshold, before sorting or choosing a destination. There are two
distinct senders somewhere in the accumulated future reports. Their per-key
maxima cross the threshold exactly when such a pair exists. -/
structure PairAt (f : Feed w) (i r t : ℕ) (p q : Report) : Prop where
  left : f.accepted i p
  right : f.accepted i q
  distinct : p.sender ≠ q.sender
  future : r < p.round ∧ r < q.round
  seen : p.received ≤ t ∧ q.received ≤ t

def Enabled (f : Feed w) (i r t : ℕ) : Prop := ∃ p q, PairAt f i r t p q

variable {f : Feed w} {a : Restart} {i r t : ℕ}

/-- Repeated reports from one advanced peer cannot initiate catch-up. -/
theorem single_sender (sender : ℕ)
    (only : ∀ m, f.accepted i m → m.received ≤ t → r < m.round → m.sender = sender) :
    ¬ Enabled f i r t := by
  rintro ⟨p, q, h⟩
  exact h.distinct ((only p h.left h.seen.1 h.future.1).trans
    (only q h.right h.seen.2 h.future.2).symm)

namespace Healing

variable (h : Healing f a)
include h

theorem before_alarm (i : ℕ) (hi : i ∈ w.ids) : a.B < a.alarm i := by
  have := h.timers i hi
  have := h.slack
  omega

theorem no_higher (i : ℕ) (hi : i ∈ w.ids) : ¬ Enabled f i w.start a.B := by
  rintro ⟨p, _, pair⟩
  exact (Nat.not_lt_of_le (h.frontier i hi p pair.left pair.seen.1)) pair.future.1

private theorem delivered (i : ℕ) (hi : i ∈ w.ids) (other : i ≠ a.lag) :
    ∃ m, f.accepted a.lag m ∧ m.sender = i ∧ a.old < m.round ∧ m.received ≤ a.cutoff := by
  obtain ⟨m, seen, id, atTurn, _, sent, received⟩ := h.status i hi other
  have := h.online i hi
  have := h.online a.lag h.member
  refine ⟨m, seen, id, atTurn.symm ▸ h.behind, ?_⟩
  unfold Restart.cutoff
  omega

/-- The two other members of the triple suffice, without requiring
either report to be the first one observed. -/
theorem enabled_by_cutoff : Enabled f a.lag a.old a.cutoff := by
  have two : 1 < (w.ids.toFinset.erase a.lag).card := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr h.member),
      List.toFinset_card_of_nodup w.sorted.nodup, w.three]
    decide
  obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨li, mi⟩ := Finset.mem_erase.mp hi
  obtain ⟨lj, mj⟩ := Finset.mem_erase.mp hj
  obtain ⟨p, hp, ip, lp, tp⟩ := h.delivered i (List.mem_toFinset.mp mi) li
  obtain ⟨q, hq, jq, lq, tq⟩ := h.delivered j (List.mem_toFinset.mp mj) lj
  exact ⟨p, q, hp, hq, by rwa [ip, jq], ⟨lp, lq⟩, tp, tq⟩

theorem exists_trigger : ∃ t, Enabled f a.lag a.old t := ⟨_, h.enabled_by_cutoff⟩

noncomputable def first : ℕ := by
  classical
  exact Nat.find h.exists_trigger

theorem first_spec : Enabled f a.lag a.old h.first ∧ h.first ≤ a.cutoff ∧
    ∀ t < h.first, ¬ Enabled f a.lag a.old t := by
  classical
  exact ⟨Nat.find_spec h.exists_trigger, Nat.find_min' h.exists_trigger h.enabled_by_cutoff,
    fun _ lt => Nat.find_min h.exists_trigger lt⟩

theorem first_bounds : a.boot a.lag ≤ h.first ∧ h.first + a.work ≤ a.B := by
  obtain ⟨⟨p, _, pair⟩, upper, _⟩ := h.first_spec
  have := h.bounded
  unfold Restart.B
  exact ⟨(h.opened p pair.left).trans pair.seen.1, by omega⟩

/-- Even at a tie, every pair crossing the threshold at the first tick
realizes the second-highest rule. No destination is a premise of PairAt. -/
theorem first_pair {p q : Report} (pair : PairAt f a.lag a.old h.first p q) :
    Second f a.lag h.first p q ∧ q.round = w.start ∧
    RoundCatchup.trigger (a.boot a.lag) p q = h.first := by
  have cutoff := h.first_spec.2.1
  have finish : h.first ≤ a.B := by unfold Restart.B; omega
  have pin : ∀ m, f.accepted a.lag m → a.old < m.round → m.received ≤ h.first →
      m.round = w.start := by
    intro m ok future seen
    exact Nat.le_antisymm (h.frontier _ h.member _ ok (seen.trans finish))
      (h.gap _ ok (seen.trans cutoff) future)
  have left := pin p pair.left pair.future.1 pair.seen.1
  have right := pin q pair.right pair.future.2 pair.seen.2
  refine ⟨⟨pair.left, pair.right, pair.distinct, pair.seen, by omega, ?_⟩, right, ?_⟩
  · intro m ok seen _
    exact (h.frontier _ h.member _ ok (seen.trans finish)).trans right.ge
  · apply Nat.le_antisymm
    · exact max_le h.first_bounds.1 (max_le pair.seen.1 pair.seen.2)
    · by_contra! earlier
      apply h.first_spec.2.2 _ earlier
      exact ⟨p, q, { pair with seen := by unfold RoundCatchup.trigger; omega }⟩

/-- A local alarm would advance by one. A strictly earlier authenticated
pair selects the lower of its two reports and incurs the local work. -/
def advance (a : Restart) (atTick : ℕ) (p q : Report) : ℕ × ℕ :=
  if a.alarm a.lag ≤ atTick then (a.old + 1, a.alarm a.lag)
  else (min p.round q.round, atTick + a.work)

noncomputable def entry (i : ℕ) := if i = a.lag then h.first + a.work else a.boot i

theorem jump {p q : Report} (pair : PairAt f a.lag a.old h.first p q) :
    advance a h.first p q = (w.start, h.entry a.lag) := by
  obtain ⟨second, destination, _⟩ := h.first_pair pair
  have late := h.before_alarm _ h.member
  have upper := h.first_bounds.2
  rw [advance, ite_eq_right (show ¬ a.alarm a.lag ≤ h.first by omega), min_eq_right second.order,
    destination, entry, ite_eq_left rfl]

/-- The first enabled tick actually exists and selects the common turn.
Both leaders and the laggard enter by B, before all initial alarms, with
no higher jump enabled during this interval. -/
theorem overlap :
    (∃ p q, PairAt f a.lag a.old h.first p q ∧ Second f a.lag h.first p q ∧
      advance a h.first p q = (w.start, h.entry a.lag)) ∧
    (∀ t < h.first, ¬ Enabled f a.lag a.old t) ∧
    ∀ i ∈ w.ids, h.entry i ≤ a.B ∧ a.B < a.alarm i ∧ ¬ Enabled f i w.start a.B := by
  obtain ⟨⟨p, q, pair⟩, _, earliest⟩ := h.first_spec
  refine ⟨⟨p, q, pair, (h.first_pair pair).1, h.jump pair⟩, earliest, ?_⟩
  intro i hi
  refine ⟨?_, h.before_alarm i hi, h.no_higher i hi⟩
  rw [entry]
  split
  · exact h.first_bounds.2
  · have := h.online i hi
    unfold Restart.B Restart.cutoff
    omega

end Healing

/-! ## The fresh turn seen by the signer -/

/-- Initial journals at the three different reboot points. The laggard
can be arbitrarily far behind. This sufficient schedule makes no new
reservations before the jump or in the skipped slots. -/
structure Prior (w : Window C height) (a : Restart) (states : ℕ → State C height) : Prop where
  reached : ∀ i ∈ w.ids, Reachable w.observed (states i)
  journals : ∀ i ∈ w.ids, w.trace.journal i = (states i).journal
  fresh : ∀ i ∈ w.ids, (states i).cursor.limit ≤ if i = a.lag then a.old else w.start

def resumed (w : Window C height) (a : Restart) (states : ℕ → State C height) (i : ℕ) :=
  if i = a.lag then close (states i) w.start else states i

def journal (w : Window C height) (a : Restart) (states : ℕ → State C height) (i : ℕ) :=
  if i ∈ w.ids then (resumed w a states i).journal else w.trace.journal i

variable {states : ℕ → State C height}

namespace Healing

variable (h : Healing f a) (log : Prior w a states)
include h log

theorem fresh (i : ℕ) (hi : i ∈ w.ids) :
    Reachable w.observed (resumed w a states i) ∧
    (resumed w a states i).cursor.limit ≤ w.start := by
  have cursor := log.fresh i hi
  unfold resumed
  split
  · rename_i lag
    rw [ite_eq_left lag] at cursor
    obtain ⟨legal, atRound, _⟩ := close_preserves (log.reached i hi)
      (Nat.le_succ_of_le cursor) h.behind (lt_of_le_of_lt (Nat.le_add_right _ 3) w.room)
    exact ⟨legal, atRound.le⟩
  · rename_i leader
    rw [ite_eq_right leader] at cursor
    exact ⟨log.reached i hi, cursor⟩

/-- Closing the skipped rounds consumes cursor space but changes no prior
vote, backing file or switch proof. -/
theorem reservations (i : ℕ) (p : RoundBallot.Phase) (k : ℕ) :
    RoundReplay.selected (journal w a states i) p k =
      RoundReplay.selected (w.trace.journal i) p k := by
  by_cases hi : i ∈ w.ids
  · rw [journal, ite_eq_left hi, log.journals i hi, (h.fresh log i hi).1.selected,
      (log.reached i hi).selected]
    unfold resumed
    split <;> rfl
  · rw [journal, ite_eq_right hi]

def after : Window C height :=
  { w with trace := { w.trace with
      journal := journal w a states
      checked := by
        intro i reg honest
        by_cases hi : i ∈ w.ids
        · rw [journal, ite_eq_left hi]
          exact (h.fresh log i hi).1.replay
        · rw [journal, ite_eq_right hi]
          exact w.trace.checked i reg honest
      origin := by
        intro i reg honest msg sig seen
        obtain ⟨k, p, x, reserved, encoded⟩ := w.trace.origin i reg honest msg sig seen
        exact ⟨k, p, x, (h.reservations log i p k).trans reserved, encoded⟩ } }

theorem aligned : Aligned (h.after log) (resumed w a states) where
  reached i hi := (h.fresh log i hi).1
  journals i hi := ite_eq_left (show i ∈ w.ids from hi)
  fresh i hi := (h.fresh log i hi).2

end Healing

/-! ## Nominal timers and actual elapsed time -/

/-- G and T are configured intervals. The actual gather is g. Every
expiry used for voting is at least T−E ticks from actual local entry. -/
def elapsed (l : Limits) (E g : ℕ) : Limits := { l with G := g, T := l.T - E }

structure Drift (l : Limits) (J E g : ℕ) : Prop where
  early : l.G ≤ g + E
  late : g ≤ l.G + E
  gather : J + l.A + l.D + E ≤ l.G
  expiry : J + l.G + E + 4 * l.P + 3 * l.D + E < l.T

variable {l : Limits} {J E g L : ℕ} {s : Inputs C height} {x : Exchange C height}

theorem Drift.fits (d : Drift l J E g) : (elapsed l E g).Fits J := by
  obtain ⟨early, late, gather, expiry⟩ := d
  unfold Limits.Fits elapsed
  dsimp only
  omega

/-- The earliest possible gather protects coverage. The latest possible
gather and earliest possible expiry jointly protect the voting deadline. -/
theorem Drift.progress (d : Drift l J E g) (aligned : Aligned w states)
    (proposer : w.start % 4 ∈ w.ids) (entries : RoundEntry.Entries w s L J)
    (delivery : Timely w states x (elapsed l E g)) (kept : Retains w.observed s.observed)
    (service : Stages w states x s (elapsed l E g)) :
    CheckedBy (RoundEntry.run w states x s (elapsed l E g))
      (L + (J + l.G + E + 4 * l.P + 3 * l.D)) := by
  intro i hi
  obtain ⟨bound, rest⟩ := RoundEntry.progress _ _ _ _ _ aligned proposer entries
    d.fits delivery kept service i hi
  refine ⟨bound.trans ?_, rest⟩
  have := d.late
  simp only [elapsed]
  omega

namespace Healing

variable (h : Healing f a)

/-- The two leaders keep their original expiry. Only the catch-up step
arms a fresh timer, whose expiry is supplied by the voting schedule. -/
noncomputable def voting (s : Inputs C height) : Inputs C height :=
  { s with time := { s.time with
      entry := h.entry
      expiry := fun i => if i = a.lag then s.time.expiry i else a.alarm i } }

include h

theorem entries (s : Inputs C height) : RoundEntry.Entries w (h.voting s) 0 a.B := by
  intro i hi
  rw [Nat.zero_add]
  exact ⟨Nat.zero_le _, (h.overlap.2.2 i hi).1⟩

variable (log : Prior w a states)
include log

/-- With a new alarm at the laggard, all three fresh slots are open at B.
This uses only the residual timer bounds, before any voting service. -/
theorem active (s : Inputs C height)
    (reset : h.entry a.lag + a.W ≤ s.time.expiry a.lag + a.E) (i : ℕ) (hi : i ∈ w.ids) :
    (h.voting s).time.entry i ≤ a.B ∧ a.B < (h.voting s).time.expiry i ∧
    (resumed w a states i).cursor.limit ≤ w.start ∧
    (resumed w a states i).locked = (states i).locked ∧
    (resumed w a states i).files = (states i).files := by
  refine ⟨(h.overlap.2.2 i hi).1, ?_, (h.fresh log i hi).2, ?_⟩
  · simp only [voting]
    split
    · subst i
      have := h.slack
      omega
    · exact h.before_alarm i hi
  · unfold resumed
    split <;> exact ⟨rfl, rfl⟩

/-- Cover every active lock, even when the laggard's clock has just
restarted. Neither voting service nor a final deadline is needed. -/
theorem ready (proposer : w.start % 4 ∈ w.ids)
    (early : l.G ≤ g + a.E) (gather : a.B + l.A + l.D + a.E ≤ l.G)
    (delivery : Timely (h.after log) (resumed w a states) x (elapsed l a.E g))
    (s : Inputs C height) :
    RoundProposal.Fresh (h.after log) ∧ RoundProposal.Covers (h.after log)
      (RoundEntry.inbox (h.after log) (resumed w a states) x (h.voting s) (elapsed l a.E g)) :=
  RoundEntry.ready _ _ _ _ _ (h.aligned log) proposer (h.entries s)
    (by simp only [elapsed]; omega) delivery

/-- From the first responsive reopen, first derive the actual laggard entry.
With timely evidence and service, all three verify both quorums and decide.
The scheduled proposer may be either leading responder or even the laggard. -/
theorem progress (proposer : w.start % 4 ∈ w.ids) (d : Drift l a.B a.E g)
    (delivery : Timely (h.after log) (resumed w a states) x (elapsed l a.E g))
    (kept : Retains w.observed s.observed)
    (service : Stages (h.after log) (resumed w a states) x (h.voting s) (elapsed l a.E g)) :
    CheckedBy (RoundEntry.run (h.after log) (resumed w a states) x
      (h.voting s) (elapsed l a.E g)) (a.B + l.G + a.E + 4 * l.P + 3 * l.D) := by
  have checked := d.progress (h.aligned log) proposer (h.entries s) delivery kept service
  rwa [Nat.zero_add] at checked

end Healing

/-! ## An optional further silent turn -/

/-- If the common turn belongs to the silent outsider, take the ordinary
timeout transition without votes or another jump. The leaders' original
alarms keep running. The laggard gets a new timer on entry. -/
structure Silent (h : Healing f a) where
  alarm : ℕ → ℕ
  advance : ℕ → ℕ
  unchanged : ∀ i ∈ w.ids, i ≠ a.lag → alarm i = a.alarm i
  clock : ∀ i ∈ w.ids, h.entry i + a.W ≤ alarm i + a.E ∧
    alarm i ≤ h.entry i + a.W + a.E
  bounded : ∀ i ∈ w.ids, advance i ≤ a.R

def Restart.nextSkew (a : Restart) := a.B + 2 * a.E + a.R

namespace Silent

variable {h : Healing f a} (quiet : Silent h)

def next (s : Inputs C height) : Inputs C height :=
  { s with time := { s.time with entry := fun i => quiet.alarm i + quiet.advance i } }

/-- The earliest expiry loses E ticks, while the latest may gain E more.
Only one advance overruns the latter by at most R. -/
theorem entries (s : Inputs C height) :
    RoundEntry.Entries w (quiet.next s) (a.W - a.E) a.nextSkew := by
  intro i hi
  have := (h.overlap.2.2 i hi).1
  have := quiet.clock i hi
  have := quiet.bounded i hi
  simp only [next, Restart.nextSkew]
  omega

theorem progress_after_outsider (log : Prior w a states) (missing : w.start % 4 ∉ w.ids)
    (room : w.start + 1 + 3 < 2^64) (d : Drift l a.nextSkew a.E g)
    (delivery : Timely (RoundEntry.successor (h.after log) _ (h.aligned log) room)
      (RoundEntry.closed (h.after log) (resumed w a states)) x (elapsed l a.E g))
    (kept : Retains w.observed s.observed)
    (service : Stages (RoundEntry.successor (h.after log) _ (h.aligned log) room)
      (RoundEntry.closed (h.after log) (resumed w a states)) x (quiet.next s) (elapsed l a.E g)) :
    let u := RoundEntry.successor (h.after log) _ (h.aligned log) room
    u.start = w.start + 1 ∧ u.start % 4 ∈ w.ids ∧
    CheckedBy (RoundEntry.run u (RoundEntry.closed (h.after log) (resumed w a states))
      x (quiet.next s) (elapsed l a.E g))
      (a.W - a.E + (a.nextSkew + l.G + a.E + 4 * l.P + 3 * l.D)) := by
  have proposer := RoundEntry.successor_proposer (h.after log) _ (h.aligned log) room missing
  exact ⟨rfl, proposer, d.progress
    (RoundEntry.successor_aligned (h.after log) _ (h.aligned log) room) proposer
    (quiet.entries s) delivery kept service⟩

end Silent

-- Example: S = 2, F = 2, Dc = 3 and R = 1 give B = 8. A configured
-- gather of 13 with one tick of error covers both actual waits 12 and 14.
-- Completion by 39 needs an effective expiry of at least 40.
example : Drift ⟨2, 3, 1, 13, 41⟩ 8 1 12 := by constructor <;> decide
example : Drift ⟨2, 3, 1, 13, 41⟩ 8 1 14 := by constructor <;> decide
example : ¬ Drift ⟨2, 3, 1, 12, 41⟩ 8 1 12 :=
  fun h => (by decide : ¬ 8 + 1 + 3 + 1 ≤ 12) h.gather
example : ¬ Drift ⟨2, 3, 1, 13, 40⟩ 8 1 14 :=
  fun h => (by decide : ¬ 8 + 13 + 1 + 4 * 2 + 3 * 3 + 1 < 40) h.expiry

end HomotopicalEncryption.Protocol.Consensus.RoundHeal
