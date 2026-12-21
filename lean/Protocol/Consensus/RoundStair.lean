module

public import Protocol.Consensus.RoundHeal

@[expose] public section

/-!
# Two successive jumps from three different restart rounds

Responders A, B and C reopen at b < m < r = m+1 respectively. A first
hears C at r, then B at m. While A is waiting to propose at m, B times
out, enters r and advertises r. A still has C's earlier high-water mark.
No second message from C is needed for the second jump.

The status feed is authenticated externally. The schedule specifies which
reports can interfere, bounds timers and presumes fresh slots without
reservations during the advances. Time starts at the first responsive
reopen. Final voting uses B's entry as its origin, with C already online.
No independent clock synchronization or eventual delivery follows here.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundStair

open RoundOpportunity (Window Inputs Retains)
open RoundJournal (State Reachable)
open RoundCatchup (Feed Report Second close close_preserves trigger)
open RoundHeal (PairAt Enabled single_sender Drift elapsed)
open RoundEntry (Aligned Exchange Limits Timely Stages CheckedBy)

variable {C : Committee ℕ} {height : ℕ} {w : Window C height}

/-- W is B's shorter timeout. V is the long timeout at A and C. H is
A's configured wait before proposing at m. E bounds each timer error.
F includes any wait for link healing after both endpoints are online. -/
structure Bounds where
  S : ℕ
  F : ℕ
  Dc : ℕ
  R : ℕ
  E : ℕ
  W : ℕ
  V : ℕ
  H : ℕ

namespace Bounds

def J (d : Bounds) := d.F + d.Dc + d.R
def I (d : Bounds) := d.S + d.J
def U (d : Bounds) := d.S + d.W + d.E + d.R

/-- The first jump must complete before B could time out. The second
must complete before A could propose at m. C's original alarm must
leave a full short timeout at B's latest possible entry. -/
def Fits (d : Bounds) : Prop :=
  d.I + d.E < d.W ∧ d.U + d.J + d.E < d.H ∧ d.H ≤ d.V ∧ d.U + d.W + d.E < d.V

end Bounds

/-- Actual boot times, local alarms, advance costs and three status
reports. The times in reports are common-clock emission and authenticated
receipt times. The two reports from B need not be consecutive on the wire. -/
structure Plan where
  d : Bounds
  A : ℕ
  B : ℕ
  C : ℕ
  b : ℕ
  m : ℕ
  boot : ℕ → ℕ
  alarm : ℕ → ℕ
  middleAlarm : ℕ
  proposeAt : ℕ
  reset : ℕ → ℕ
  firstWork : ℕ
  timeoutWork : ℕ
  lastWork : ℕ
  high : Report
  middle : Report
  next : Report

namespace Plan

def first (a : Plan) := a.middle.received + a.firstWork
def origin (a : Plan) := a.alarm a.B + a.timeoutWork
def last (a : Plan) := a.next.received + a.lastWork

def entry (a : Plan) (i : ℕ) :=
  if i = a.A then a.last else if i = a.B then a.origin else a.boot i

def expiry (a : Plan) (i : ℕ) := if i = a.C then a.alarm a.C else a.reset i

/-- The default proof charges B the latest possible reopen and reserves
the entire short interval. A separate calibration may use B's actual
reopen and a smaller common interval remaining on all three timers. -/
def ceiling (a : Plan) : Option ℕ → ℕ
  | none => a.d.U
  | some _ => a.boot a.B + a.d.W + a.d.E + a.d.R

def window (a : Plan) (reserve : Option ℕ) := reserve.getD a.d.W

structure Gates (a : Plan) (reserve : Option ℕ) : Prop where
  first : a.d.I + a.d.E < a.d.W
  order : a.d.W ≤ a.d.V
  offer : a.ceiling reserve + a.d.J + a.d.E < a.first + a.d.H
  within : a.d.H ≤ a.d.V
  retain : a.ceiling reserve + a.window reserve ≤ a.boot a.C + a.d.V
  localTimer : a.window reserve ≤ a.d.W
  join : a.d.J + a.d.E < a.window reserve

def allowed (a : Plan) : Option ℕ → Prop
  | none => a.d.Fits
  | some l => a.Gates (some l)

end Plan

structure Link (f : Feed w) (a : Plan) (id round start : ℕ) (m : Report) : Prop where
  accepted : f.accepted a.A m
  sender : m.sender = id
  value : m.round = round
  sent : max start (a.boot a.A) ≤ m.sent
  ready : m.sent ≤ max start (a.boot a.A) + a.d.F
  delivered : m.received ≤ m.sent + a.d.Dc

/-- Only the leading sender can be ahead of B while it waits. At A, the
first C report can be retried before B's middle report. That link then
falls silent until A's second jump. A late copy of B at m is harmless.
The new report from B is required only if the timeout is unobstructed. -/
structure Actions (f : Feed w) (a : Plan) : Prop where
  ids : w.ids.Perm [a.A, a.B, a.C]
  behind : a.b < a.m
  successor : w.start = a.m + 1
  oldLeader : a.b % 4 ≠ a.A
  intermediate : a.m % 4 = a.A
  proposer : w.start % 4 = a.B
  online : ∀ i ∈ w.ids, a.boot i ≤ a.d.S
  short : a.boot a.B + a.d.W ≤ a.alarm a.B + a.d.E ∧
    a.alarm a.B ≤ a.boot a.B + a.d.W + a.d.E
  long : ∀ i ∈ w.ids, i ≠ a.B → a.boot i + a.d.V ≤ a.alarm i + a.d.E
  middleTimer : a.first + a.d.V ≤ a.middleAlarm + a.d.E
  gather : a.first + a.d.H ≤ a.proposeAt + a.d.E
  renewed : a.last + a.d.V ≤ a.reset a.A + a.d.E ∧
    a.origin + a.d.W ≤ a.reset a.B + a.d.E
  work : a.firstWork ≤ a.d.R ∧ a.timeoutWork ≤ a.d.R ∧ a.lastWork ≤ a.d.R
  high : Link f a a.C w.start (a.boot a.C) a.high
  middle : Link f a a.B a.m (a.boot a.B) a.middle
  order : a.high.received < a.middle.received
  onlyC : ∀ m, f.accepted a.B m → m.received ≤ a.alarm a.B → a.m < m.round → m.sender = a.C
  reply : ¬ Enabled f a.B a.m (a.alarm a.B) → Link f a a.B w.start a.origin a.next
  toA : ∀ m, f.accepted a.A m → m.received ≤ a.next.received → a.b < m.round →
    (m.sender = a.C ∧ m.round = w.start ∧ m.received < a.middle.received) ∨
    (m.sender = a.B ∧ m.round = a.m ∧ a.middle.received ≤ m.received) ∨
    (m.sender = a.B ∧ m.round = w.start ∧ a.next.received ≤ m.received)

/-- With no explicit reserve this is the original two-timeout schedule. -/
structure Scenario (f : Feed w) (a : Plan) (reserve : Option ℕ := none) : Prop
    extends Actions f a where
  fits : a.allowed reserve
  frontier : ∀ i ∈ w.ids, ∀ m, f.accepted i m → m.received ≤ a.ceiling reserve + a.d.J →
    m.round ≤ w.start

variable {f : Feed w} {a : Plan} {reserve : Option ℕ}

/-- The actual first threshold crossing. The higher report may predate
the current round. The earliest tick and the second-highest destination
are determined by the accumulated reports rather than an assumed jump. -/
structure First (f : Feed w) (id old boot alarm : ℕ) (p q : Report) : Prop where
  pair : PairAt f id old q.received p q
  earlier : ∀ t < q.received, ¬ Enabled f id old t
  ranked : Second f id q.received p q
  tick : trigger boot p q = q.received
  timely : q.received < alarm

theorem First.unique {id old boot alarm : ℕ} {p q x y : Report}
    (h : First f id old boot alarm p q) (other : First f id old boot alarm x y) :
    q.received = y.received ∧ q.round = y.round := by
  have eq : q.received = y.received := by
    rcases lt_trichotomy q.received y.received with lt | eq | gt
    · exact (other.earlier _ lt ⟨p, q, h.pair⟩).elim
    · exact eq
    · exact (h.earlier _ gt ⟨x, y, other.pair⟩).elim
  exact ⟨eq, h.ranked.unique (eq.symm ▸ other.ranked)⟩

namespace Scenario

variable (h : Scenario f a reserve)
include h

theorem members : a.A ∈ w.ids ∧ a.B ∈ w.ids ∧ a.C ∈ w.ids := by
  simp [h.ids.mem_iff]

theorem distinct : a.A ≠ a.B ∧ a.A ≠ a.C ∧ a.B ≠ a.C := by
  have nd := w.sorted.nodup.perm h.ids
  simpa [List.nodup_cons, and_assoc] using nd

theorem timeout : ¬ Enabled f a.B a.m (a.alarm a.B) :=
  single_sender a.C h.onlyC

theorem next_link : Link f a a.B w.start a.origin a.next := h.reply h.timeout

theorem gates : a.Gates reserve := by
  cases reserve with
  | some t => exact h.fits
  | none =>
    have fits : a.d.Fits := h.fits
    unfold Bounds.Fits at fits
    unfold Bounds.I at fits
    constructor <;> (try simp only [Plan.ceiling, Plan.window, Option.getD_none, Bounds.I]) <;> omega

theorem origin_bound : a.origin ≤ a.ceiling reserve := by
  have := h.online _ h.members.2.1
  have := h.short.2
  have := h.work.2
  cases reserve <;> simp only [Plan.ceiling, Plan.origin, Bounds.U] <;> omega

theorem first_bounds :
    a.boot a.A ≤ a.high.received ∧ a.first ≤ a.d.I ∧
    a.first < a.alarm a.B ∧ a.first < a.alarm a.A := by
  have := h.high.sent
  have := (f.registered _ _ h.high.accepted).2.2
  have := h.middle.ready
  have := h.middle.delivered
  have := h.online _ h.members.1
  have := h.online _ h.members.2.1
  have := h.long _ h.members.1 h.distinct.1
  have := h.short.1
  have := h.work.1
  have fits := h.gates.first
  have := h.gates.order
  unfold Bounds.I Bounds.J at fits
  unfold Plan.first Bounds.I Bounds.J
  omega

theorem last_bounds :
    a.origin ≤ a.ceiling reserve ∧ a.origin ≤ a.next.received ∧ a.last ≤ a.origin + a.d.J ∧
    a.last < a.middleAlarm ∧ a.last < a.proposeAt := by
  have := h.next_link.sent
  have := h.next_link.ready
  have := h.next_link.delivered
  have := (f.registered _ _ h.next_link.accepted).2.2
  have := h.online _ h.members.2.1
  have := h.short.2
  have := h.work.2
  have := h.middleTimer
  have := h.gather
  have first := h.first_bounds
  have := h.order
  have := h.gates.offer
  have := h.gates.within
  have byU := h.origin_bound
  have prior : a.boot a.A ≤ a.origin := by unfold Plan.first Plan.origin at *; omega
  have advance : a.last ≤ a.origin + a.d.J := by unfold Plan.last Bounds.J; omega
  exact ⟨byU, by omega, advance, by omega, by omega⟩

theorem intermediate_before_final : a.first < a.origin ∧ a.middle.received < a.next.received := by
  have := h.first_bounds.2.2.1
  have := h.last_bounds.2.1
  unfold Plan.first Plan.origin at *
  omega

/-- The initial trigger hears C at r before B at m. Repeated C reports
cannot advance A on their own. -/
theorem first_jump :
    First f a.A a.b (a.boot a.A) (a.alarm a.A) a.high a.middle ∧
    a.middle.round = a.m := by
  have high := h.high.value
  have mid := h.middle.value
  have order := h.order
  have next := h.intermediate_before_final.2
  have distinct : a.high.sender ≠ a.middle.sender := by
    rw [h.high.sender, h.middle.sender]
    exact h.distinct.2.2.symm
  have behind := h.behind
  have succ := h.successor
  have span := h.first_bounds
  refine ⟨⟨⟨h.high.accepted, h.middle.accepted, distinct, by omega, order.le, le_rfl⟩, ?_,
    ⟨h.high.accepted, h.middle.accepted, distinct, ⟨order.le, le_rfl⟩, by omega, ?_⟩, ?_, ?_⟩, mid⟩
  · intro t lt
    apply single_sender a.C
    intro m ok seen future
    rcases h.toA m ok (by omega) future with left | old | fresh
    · exact left.1
    · omega
    · omega
  · intro m ok seen ne
    by_cases future : a.b < m.round
    · rcases h.toA m ok (by omega) future with left | old | fresh
      · exact (ne (left.1.trans h.high.sender.symm)).elim
      · omega
      · omega
    · omega
  · unfold trigger
    omega
  · unfold Plan.first at span
    omega

/-- A second copy of B at m is not a future status in m, however late
it arrives. Without C's retained report there is only one future sender. -/
theorem retained_required {p q : Report} (pair : PairAt f a.A a.m a.next.received p q) :
    p.received < a.first ∨ q.received < a.first := by
  have late : ∀ x, f.accepted a.A x → x.received ≤ a.next.received → a.m < x.round →
      a.first ≤ x.received → x.sender = a.B := by
    intro x ok seen future lower
    have := h.behind
    rcases h.toA x ok seen (by omega) with left | old | fresh
    · unfold Plan.first at lower
      omega
    · omega
    · exact fresh.1
  by_contra! none
  exact pair.distinct ((late _ pair.left pair.seen.1 pair.future.1 none.1).trans
    (late _ pair.right pair.seen.2 pair.future.2 none.2).symm)

theorem second_jump :
    First f a.A a.m a.first a.middleAlarm a.high a.next ∧ a.next.round = w.start := by
  have high := h.high.value
  have fresh := h.next_link.value
  have order := h.order
  have next := h.intermediate_before_final
  have succ := h.successor
  have behind := h.behind
  have span := h.last_bounds
  have distinct : a.high.sender ≠ a.next.sender := by
    rw [h.high.sender, h.next_link.sender]
    exact h.distinct.2.2.symm
  refine ⟨⟨⟨h.high.accepted, h.next_link.accepted, distinct, by omega, by omega, le_rfl⟩, ?_,
    ⟨h.high.accepted, h.next_link.accepted, distinct, ⟨by omega, le_rfl⟩, by omega, ?_⟩, ?_, ?_⟩,
    fresh⟩
  · intro t lt
    apply single_sender a.C
    intro m ok seen future
    rcases h.toA m ok (by omega) (by omega) with left | old | later
    · exact left.1
    · omega
    · omega
  · intro m ok seen _
    have bound : m.received ≤ a.ceiling reserve + a.d.J := by unfold Plan.last at span; omega
    exact (h.frontier _ h.members.1 _ ok bound).trans fresh.ge
  · unfold trigger
    omega
  · unfold Plan.last at span
    omega

/-- A never has a proposal step in b. While it is the scheduled proposer
in m, the second jump finishes before its earliest proposal or alarm. -/
theorem no_intermediate_offer :
    a.b % 4 ≠ a.A ∧ a.m % 4 = a.A ∧ a.first < a.last ∧
    a.last < a.proposeAt ∧ a.last < a.middleAlarm := by
  have := h.intermediate_before_final.1
  have := h.last_bounds.2.1
  exact ⟨h.oldLeader, h.intermediate, by unfold Plan.last; omega,
    h.last_bounds.2.2.2.2, h.last_bounds.2.2.2.1⟩

theorem after_reopens : a.d.S < a.origin := by
  have wait := h.short.1
  have fits := h.gates.first
  unfold Bounds.I at fits
  unfold Plan.origin
  omega

theorem entry_bound (i : ℕ) (hi : i ∈ w.ids) : a.entry i ≤ a.origin + a.d.J := by
  have := h.online i hi
  have := h.after_reopens
  have := h.last_bounds.2.2.1
  unfold Plan.entry
  split_ifs <;> omega

/-- The actual final timers give each peer the reserved interval, up
to drift, measured from the later of its own entry and B's. In particular
C's earlier entry does not grant it a new timer. -/
theorem residual (i : ℕ) (hi : i ∈ w.ids) :
    max a.origin (a.entry i) + a.window reserve ≤ a.expiry i + a.d.E := by
  obtain ⟨ab, ac, bc⟩ := h.distinct
  have cap := h.gates.retain
  have := h.gates.localTimer
  have := h.gates.order
  have upper := h.last_bounds.1
  have late := h.last_bounds.2.1
  have fresh := h.renewed
  have online := h.online i hi
  have first := h.after_reopens
  have cases : i = a.A ∨ i = a.B ∨ i = a.C := by simpa [h.ids.mem_iff] using hi
  rcases cases with rfl | rfl | rfl
  · simp [Plan.entry, Plan.expiry, ac]
    unfold Plan.last at *
    omega
  · simp [Plan.entry, Plan.expiry, ab.symm, bc]
    omega
  · have := h.long _ hi bc.symm
    simp [Plan.entry, Plan.expiry, ac.symm, bc.symm]
    omega

theorem overlap (i : ℕ) (hi : i ∈ w.ids) :
    a.entry i ≤ a.origin + a.d.J ∧ a.origin + a.d.J < a.expiry i ∧
    ¬ Enabled f i w.start (a.origin + a.d.J) := by
  have := h.residual i hi
  have early := h.gates.join
  refine ⟨h.entry_bound i hi, by omega, ?_⟩
  rintro ⟨p, _, pair⟩
  have := h.last_bounds.1
  have := pair.seen.1
  exact (Nat.not_lt_of_le (h.frontier i hi _ pair.left (by omega))) pair.future.1

end Scenario

/-! ## Checked cursor changes -/

/-- The three initial cursors are fresh at their own different rounds.
The common trace contains those actual journals and the historical votes. -/
structure Prior (w : Window C height) (a : Plan) (states : ℕ → State C height) : Prop where
  reached : ∀ i ∈ w.ids, Reachable w.observed (states i)
  journals : ∀ i ∈ w.ids, w.trace.journal i = (states i).journal
  fresh : ∀ i ∈ w.ids, (states i).cursor.limit ≤
    if i = a.A then a.b else if i = a.B then a.m else w.start

def resumed (w : Window C height) (a : Plan) (states : ℕ → State C height) (i : ℕ) :=
  if i = a.A then close (close (states i) a.m) w.start
  else if i = a.B then close (states i) w.start else states i

def journal (w : Window C height) (a : Plan) (states : ℕ → State C height) (i : ℕ) :=
  if i ∈ w.ids then (resumed w a states i).journal else w.trace.journal i

variable {states : ℕ → State C height}

namespace Scenario

variable (h : Scenario f a reserve) (log : Prior w a states)
include h log

theorem fresh (i : ℕ) (hi : i ∈ w.ids) :
    Reachable w.observed (resumed w a states i) ∧
    (resumed w a states i).cursor.limit ≤ w.start := by
  have prior := log.reached i hi
  have cursor := log.fresh i hi
  have later : a.m < w.start := by rw [h.successor]; omega
  have fits := lt_of_le_of_lt (Nat.le_add_right _ 3) w.room
  have last : ∀ s : State C height, Reachable w.observed s → s.cursor.limit ≤ a.m →
      Reachable w.observed (close s w.start) ∧ (close s w.start).cursor.limit ≤ w.start := by
    intro s ok free
    obtain ⟨legal, eq, _⟩ := close_preserves ok (Nat.le_succ_of_le free) later fits
    exact ⟨legal, eq.le⟩
  unfold resumed
  split
  · rename_i lag
    rw [ite_eq_left lag] at cursor
    obtain ⟨legal, eq, _⟩ := close_preserves prior (Nat.le_succ_of_le cursor)
      h.behind (later.trans fits)
    exact last _ legal eq.le
  · rename_i other
    rw [ite_eq_right other] at cursor
    split
    · rename_i middle
      rw [ite_eq_left middle] at cursor
      exact last _ prior cursor
    · rename_i high
      rw [ite_eq_right high] at cursor
      exact ⟨prior, cursor⟩

theorem reservations (i : ℕ) (p : RoundBallot.Phase) (k : ℕ) :
    RoundReplay.selected (journal w a states i) p k =
      RoundReplay.selected (w.trace.journal i) p k := by
  by_cases hi : i ∈ w.ids
  · rw [journal, ite_eq_left hi, log.journals i hi, (h.fresh log i hi).1.selected,
      (log.reached i hi).selected]
    unfold resumed
    split_ifs <;> rfl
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

/-- The two threshold crossings, intervening timeout, fresh common slots
and retained lock files follow from the initial schedule and signer states. -/
theorem convergence :
    (First f a.A a.b (a.boot a.A) (a.alarm a.A) a.high a.middle ∧ a.middle.round = a.m) ∧
    (¬ Enabled f a.B a.m (a.alarm a.B)) ∧
    (First f a.A a.m a.first a.middleAlarm a.high a.next ∧ a.next.round = w.start) ∧
    a.last < a.proposeAt ∧
    ∀ i ∈ w.ids, a.entry i ≤ a.origin + a.d.J ∧ a.origin + a.d.J < a.expiry i ∧
      (resumed w a states i).cursor.limit ≤ w.start ∧
      (resumed w a states i).locked = (states i).locked ∧
      (resumed w a states i).files = (states i).files := by
  refine ⟨h.first_jump, h.timeout, h.second_jump, h.last_bounds.2.2.2.2, ?_⟩
  intro i hi
  obtain ⟨low, high, _⟩ := h.overlap i hi
  refine ⟨low, high, (h.fresh log i hi).2, ?_⟩
  unfold resumed
  split_ifs <;> exact ⟨rfl, rfl⟩

end Scenario

/-! ## The final turn, with the middle responder as proposer -/

/-- B's entry is tick zero of this voting schedule. C can advertise
again at that point. Its previous entry is clipped to zero and its
remaining timer is reduced by all elapsed time, never reset. -/
def voting (a : Plan) (s : Inputs C height) : Inputs C height :=
  { s with time := { s.time with
      entry := fun i => a.entry i - a.origin
      expiry := fun i => a.expiry i - a.origin } }

/-- Only the phase service obligations remain. Unlike RoundEntry.Stages,
this interface has no timer premise. The timers follow from the schedule. -/
structure Phases (run : RoundProgress.Run C height) (l : Limits) : Prop where
  accepted : ∀ i ∈ run.ids, run.offerOK i = true
  authenticPV : run.Authentic .prevote run.prevote
  authenticPC : run.Authentic .precommit run.precommit
  proposal : run.time.propose ≤ l.P
  offer : ∀ i ∈ run.ids, run.time.offerDelay i ≤ l.D
  work : ∀ p i, i ∈ run.ids → run.time.work p i ≤ l.P
  delivery : ∀ p j, j ∈ run.ids → ∀ i ∈ run.ids, run.time.delay p j i ≤ l.D
  finish : ∀ i ∈ run.ids, run.time.finish i ≤ l.P

namespace Scenario

variable (h : Scenario f a reserve) {l : Limits} {g : ℕ} {x : Exchange C height}
  {s : Inputs C height}
include h

theorem entries (s : Inputs C height) : RoundEntry.Entries w (voting a s) 0 a.d.J := by
  intro i hi
  have := h.entry_bound i hi
  simp only [voting]
  omega

theorem timer (s : Inputs C height) (i : ℕ) (hi : i ∈ w.ids) :
    (voting a s).time.entry i + (a.window reserve - a.d.E) ≤ (voting a s).time.expiry i := by
  have := h.residual i hi
  have early := h.gates.join
  simp only [voting]
  omega

variable (log : Prior w a states)
include log

theorem ready (s : Inputs C height) (early : l.G ≤ g + a.d.E)
    (gather : a.d.J + l.A + l.D + a.d.E ≤ l.G)
    (delivery : Timely (h.after log) (resumed w a states) x (elapsed l a.d.E g)) :
    RoundProposal.Fresh (h.after log) ∧ RoundProposal.Covers (h.after log)
      (RoundEntry.inbox (h.after log) (resumed w a states) x (voting a s) (elapsed l a.d.E g)) :=
  RoundEntry.ready _ _ _ _ _ (h.aligned log) (show w.start % 4 ∈ w.ids by
    rw [h.proposer]; exact h.members.2.1) (h.entries s) (by simp only [elapsed]; omega) delivery

theorem stages (short : l.T = a.window reserve)
    (ok : Phases (RoundEntry.run (h.after log) (resumed w a states)
      x (voting a s) (elapsed l a.d.E g)) l) :
    Stages (h.after log) (resumed w a states) x (voting a s) (elapsed l a.d.E g) where
  accepted := ok.accepted
  authenticPV := ok.authenticPV
  authenticPC := ok.authenticPC
  proposal := ok.proposal
  offer := ok.offer
  localWork := ok.work
  channel := ok.delivery
  finish := ok.finish
  timer := by
    intro i hi
    change _ + (l.T - a.d.E) ≤ _
    rw [short]
    exact h.timer s i hi

/-- All three check the two quorums and decide by the relative bound.
Adding U gives the absolute deadline from the first responsive reopen. -/
theorem progress (short : l.T = a.window reserve) (d : Drift l a.d.J a.d.E g)
    (delivery : Timely (h.after log) (resumed w a states) x (elapsed l a.d.E g))
    (kept : Retains w.observed s.observed)
    (ok : Phases (RoundEntry.run (h.after log) (resumed w a states)
      x (voting a s) (elapsed l a.d.E g)) l) :
    let run := RoundEntry.run (h.after log) (resumed w a states) x (voting a s) (elapsed l a.d.E g)
    let bound := a.d.J + l.G + a.d.E + 4 * l.P + 3 * l.D
    CheckedBy run bound ∧ ∀ i ∈ w.ids, a.origin + run.finishAt i ≤ a.ceiling reserve + bound ∧
      a.origin + run.finishAt i < a.expiry i := by
  have leader : w.start % 4 ∈ w.ids := by rw [h.proposer]; exact h.members.2.1
  have checked := d.progress (h.aligned log) leader (h.entries s) delivery kept (h.stages log short ok)
  rw [Nat.zero_add] at checked
  refine ⟨checked, ?_⟩
  intro i hi
  obtain ⟨limit, before, _⟩ := checked i hi
  refine ⟨Nat.add_le_add h.last_bounds.1 limit, ?_⟩
  change _ < a.expiry i - a.origin at before
  omega

end Scenario

-- Illustrative millisecond allowances. A 9-second gather protects the
-- intermediate slot. B has a 6-second timer and C keeps its original
-- 15-second timer running.
private def sample : Bounds := ⟨250, 850, 150, 100, 2, 6000, 15000, 9000⟩

example : sample.Fits ∧ sample.I = 1350 ∧ sample.U = 6352 ∧ sample.J = 1100 := by
  unfold Bounds.Fits
  decide

example : Drift ⟨50, 200, 10, 2500, 6000⟩ sample.J sample.E 2498 := by
  constructor <;> decide

-- Equality at the earliest intermediate proposal or initial timeout is
-- insufficient. A late middle report cannot count as a future status.
example : ¬ Bounds.Fits { sample with H := 7454 } := by unfold Bounds.Fits; decide
example : ¬ Bounds.Fits { sample with W := 1352 } := by unfold Bounds.Fits; decide

theorem stale_copy {id m t : ℕ} {p q : Report} (stale : q.round = m) :
    ¬ PairAt f id m t p q := fun pair => (Nat.ne_of_lt pair.future.2) stale.symm

end HomotopicalEncryption.Protocol.Consensus.RoundStair
