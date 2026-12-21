module

public import Protocol.Consensus.RoundProposal

@[expose] public section

/-!
# Entry, summary delivery and one silent proposer

All ticks refer to one common clock. A responder advertises at most one
checked earlier certificate from its local pool. A summary arriving before
the proposer enters must be buffered. At equality with the gather cutoff
the verification completes before selection. The ordinary proposal work
starts after this wait, which is charged only once.

A silent outsider can cost one full local timeout W and bounded overrun.
The modeled transition closes that round directly, without votes, an early
jump or a change of lock. This is a sufficient two-turn schedule. It does
not force those events, independent clocks, timely delivery, authenticated
IO or repeated progress in an unbounded execution.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundEntry

open RoundBallot (check)
open RoundJournal (State Reachable)
open RoundOpportunity (Window Inputs Retains Service)
open RoundProposal (Inboxes Certificate Covers Fresh cache newest)
open RoundProgress (Run budget)
open Evidence.TransferCodec (encodeVoteTarget)

variable {C : Committee ℕ} {height : ℕ}

/-- Honest local states at the actual entry, before any vote in this round.
Each responder has retained its own evidence. Nothing is assumed delivered. -/
structure Aligned (w : Window C height) (states : ℕ → State C height) : Prop where
  reached : ∀ i ∈ w.ids, Reachable w.observed (states i)
  journals : ∀ i ∈ w.ids, w.trace.journal i = (states i).journal
  fresh : ∀ i ∈ w.ids, (states i).cursor.limit ≤ w.start

/-- Read only the files selected by the signer's current lock. All candidates
are checked again before the local maximum is taken. -/
def active (s : State C height) : List (Certificate C height) :=
  match s.locked with
  | none => []
  | some (l, x) =>
    s.files.filterMap fun (p, r, y, k, bs) =>
      if p = .precommit ∧ r = l ∧ k = l ∧ encodeVoteTarget y.val = encodeVoteTarget x.val
      then some ⟨l, x, bs⟩ else none

/-- The allowance A covers sender preparation and proposer-side verification.
The wire can drop a packet. A successful schedule bounds the required
deliveries explicitly, including local delivery to the proposer itself. -/
structure Exchange (C : Committee ℕ) (height : ℕ) where
  extra : Inboxes C height
  other : List (Certificate C height)
  prepare : ℕ → ℕ
  transit : ℕ → Option ℕ
  process : ℕ → ℕ

/-- P bounds each local voting stage, D a one-way delivery, A the combined
summary work, G the gather period and T the new local expiry interval. -/
structure Limits where
  P : ℕ
  D : ℕ
  A : ℕ
  G : ℕ
  T : ℕ

def Limits.Fits (l : Limits) (J : ℕ) : Prop :=
  J + l.A + l.D ≤ l.G ∧ J + l.G + 4 * l.P + 3 * l.D < l.T

variable (w : Window C height) (states : ℕ → State C height)
  (x : Exchange C height) (s : Inputs C height) (l : Limits)

def pools : Inboxes C height := fun i => active (states i) ++ x.extra i

/-- This union is only a proof witness. The active file is already in its
own signer's local pool, even if no precommit signature escaped a crash. -/
theorem local_coverage (h : Aligned w states) :
    Fresh w ∧ Covers w (fun _ => w.ids.flatMap (pools states x)) := by
  apply RoundProposal.Disseminated.ready (states := states)
  refine ⟨h.reached, h.journals, h.fresh, ?_⟩
  intro i hi k y votes lock file
  apply List.mem_flatMap.mpr
  refine ⟨i, hi, List.mem_append_left _ ?_⟩
  rw [active, lock]
  exact List.mem_filterMap.mpr ⟨_, file, by simp⟩

def summary (i : ℕ) : Option (Certificate C height) :=
  newest (cache w (fun _ => pools states x i))

/-- The entry clock here is the actual entry, including for the proposer.
A buffered early packet can be processed once that proposer arrives. -/
def received (i : ℕ) : Option (Certificate C height) := do
  let d ← x.transit i
  let proposer := s.time.entry (w.start % 4)
  let arrival := s.time.entry i + x.prepare i + d
  guard (max proposer arrival + x.process i ≤ proposer + l.G)
  summary w states x i

def inbox : Inboxes C height := fun i =>
  if i = w.start % 4 then w.ids.filterMap (received w states x s l) ++ x.other else []

/-- Only the proposer waits before starting the existing voting schedule.
Its expiry is still measured from its original entry. -/
def voting : Inputs C height :=
  { s with time := { s.time with
      entry := fun i => s.time.entry i + if i = w.start % 4 then l.G else 0 } }

def run : Run C height :=
  RoundProposal.run w (inbox w states x s l) (voting w s l)

/-- Bound transmissions only for responders with an eligible certificate.
A missing summary in an empty local pool imposes no channel assumption. -/
def Timely : Prop :=
  ∀ i ∈ w.ids, ∀ c, summary w states x i = some c →
    x.prepare i + x.process i ≤ l.A ∧ ∃ d, x.transit i = some d ∧ d ≤ l.D

/-- Absolute times in the interval [L,L+J] suffice. L need not be attained. -/
def Entries (L J : ℕ) : Prop :=
  ∀ i ∈ w.ids, L ≤ s.time.entry i ∧ s.time.entry i ≤ L + J

variable {L J : ℕ}

theorem gathered (proposer : w.start % 4 ∈ w.ids) (entries : Entries w s L J)
    (enough : J + l.A + l.D ≤ l.G) (delivery : Timely w states x l)
    (i : ℕ) (hi : i ∈ w.ids) (c : Certificate C height) (chosen : summary w states x i = some c) :
    received w states x s l i = some c := by
  obtain ⟨work, d, arrived, delay⟩ := delivery i hi c chosen
  have first := (entries _ proposer).1
  have last := (entries i hi).2
  have byCutoff : max (s.time.entry (w.start % 4)) (s.time.entry i + x.prepare i + d) +
      x.process i ≤ s.time.entry (w.start % 4) + l.G := by omega
  simp [received, arrived, byCutoff, chosen]

theorem ready (h : Aligned w states) (proposer : w.start % 4 ∈ w.ids)
    (entries : Entries w s L J) (enough : J + l.A + l.D ≤ l.G)
    (delivery : Timely w states x l) :
    Fresh w ∧ Covers w (inbox w states x s l) := by
  obtain ⟨fresh, localPools⟩ := local_coverage w states x h
  refine ⟨fresh, Covers.of_summaries w _ (pools states x) localPools ?_⟩
  intro i hi c chosen
  rw [inbox, ite_eq_left rfl]
  exact List.mem_append_left _ (List.mem_filterMap.mpr
    ⟨i, hi, gathered w states x s l proposer entries enough delivery i hi c chosen⟩)

/-- Stage-wise assumptions after gathering. In particular the local timers
are set from *actual* entry. Neither proposer coverage nor the final time
or success of a decision is an input. -/
structure Stages : Prop where
  accepted : ∀ i ∈ w.ids, s.offerOK i = true
  authenticPV : (run w states x s l).Authentic .prevote (run w states x s l).prevote
  authenticPC : (run w states x s l).Authentic .precommit (run w states x s l).precommit
  proposal : s.time.propose ≤ l.P
  offer : ∀ i ∈ w.ids, s.time.offerDelay i ≤ l.D
  localWork : ∀ p i, i ∈ w.ids → s.time.work p i ≤ l.P
  channel : ∀ p j, j ∈ w.ids → ∀ i ∈ w.ids, s.time.delay p j i ≤ l.D
  finish : ∀ i ∈ w.ids, s.time.finish i ≤ l.P
  timer : ∀ i ∈ w.ids, s.time.entry i + l.T ≤ s.time.expiry i

theorem service (entries : Entries w s L J) (fits : l.Fits J)
    (h : Stages w states x s l) : Service (run w states x s l) (L + J + l.G) l.P l.D where
  accepted := h.accepted
  authenticPV := h.authenticPV
  authenticPC := h.authenticPC
  entered := by
    intro i hi
    have top := (entries i hi).2
    change s.time.entry i + (if i = w.start % 4 then l.G else 0) ≤ _
    split <;> omega
  proposal := h.proposal
  received := h.offer
  processing := h.localWork
  delivery := h.channel
  finalCheck := h.finish
  expiry := by
    intro i hi
    have first := (entries i hi).1
    have timer := h.timer i hi
    have late := fits.2
    change budget (L + J + l.G) l.P l.D < s.time.expiry i
    unfold budget
    omega

def CheckedBy (a : Run C height) (deadline : ℕ) : Prop :=
  ∀ i ∈ a.ids, a.finishAt i ≤ deadline ∧ a.finishAt i < a.time.expiry i ∧
    check C height a.observed a.round .prevote a.block.val (a.prevotes i) = true ∧
    check C height a.observed a.round .precommit a.block.val (a.precommits i) = true ∧
    a.decision i = some a.block.val

/-- Fresh entry and one timely summary per nonempty pool suffice for the
actual checked decision. Gathering consumes G once, before proposal work. -/
theorem progress (h : Aligned w states) (proposer : w.start % 4 ∈ w.ids)
    (entries : Entries w s L J) (fits : l.Fits J) (delivery : Timely w states x l)
    (kept : Retains w.observed s.observed) (stages : Stages w states x s l) :
    CheckedBy (run w states x s l) (L + (J + l.G + 4 * l.P + 3 * l.D)) := by
  obtain ⟨fresh, cover⟩ := ready w states x s l h proposer entries fits.1 delivery
  rw [show L + (J + l.G + 4 * l.P + 3 * l.D) = budget (L + J + l.G) l.P l.D by
    unfold budget; omega]
  exact RoundProposal.progress w _ (voting w s l) proposer fresh cover kept
    (service w states x s l entries fits stages)

/-! ## One missed turn

The three signers close their fresh round directly. The previous proposer
is the fourth ID and does not supply a proposal. No other reservation,
certificate-induced jump or early local advance occurs in this schedule.
The trace below carries every earlier vote and every verified observation
forward, including those of keys outside the responsive triple.
-/

def closed (i : ℕ) : State C height :=
  if i ∈ w.ids then { states i with cursor := .closed w.start } else states i

theorem timeout_step (h : Aligned w states) (i : ℕ) (hi : i ∈ w.ids) :
    Reachable w.observed (closed w states i) := by
  rw [closed, ite_eq_left hi]
  exact Reachable.timeout (h.reached i hi) (Nat.le_succ_of_le (h.fresh i hi))
    (lt_of_le_of_lt (Nat.le_add_right _ 3) w.room)

def nextJournal (i : ℕ) : RoundReplay.Journal C height :=
  if i ∈ w.ids then (closed w states i).journal else w.trace.journal i

/-- The cursor consumes the unused round but nothing is reserved in it.
In particular all prior locked and unlocked choices remain unchanged. -/
theorem reservations (h : Aligned w states) (i : ℕ) (p : RoundBallot.Phase) (r : ℕ) :
    RoundReplay.selected (nextJournal w states i) p r =
      RoundReplay.selected (w.trace.journal i) p r := by
  by_cases hi : i ∈ w.ids
  · rw [nextJournal, ite_eq_left hi, h.journals i hi,
      (timeout_step w states h i hi).selected, (h.reached i hi).selected, closed, ite_eq_left hi]
  · simp only [nextJournal, ite_eq_right hi]

def successor (h : Aligned w states) (room : w.start + 1 + 3 < 2 ^ 64) : Window C height :=
  { w with
    start := w.start + 1
    room := room
    trace := { w.trace with
      journal := nextJournal w states
      checked := by
        intro i reg honest
        by_cases hi : i ∈ w.ids
        · rw [nextJournal, ite_eq_left hi]
          exact (timeout_step w states h i hi).replay
        · rw [nextJournal, ite_eq_right hi]
          exact w.trace.checked i reg honest
      origin := by
        intro i reg honest msg sig seen
        obtain ⟨r, p, y, reserved, bytes⟩ := w.trace.origin i reg honest msg sig seen
        exact ⟨r, p, y, (reservations w states h i p r).trans reserved, bytes⟩ } }

variable (h : Aligned w states) (room : w.start + 1 + 3 < 2 ^ 64)

theorem successor_aligned :
    Aligned (successor w states h room) (closed w states) where
  reached := timeout_step w states h
  journals := by
    intro i hi
    change nextJournal w states i = _
    exact ite_eq_left hi
  fresh := by
    intro i hi
    change i ∈ w.ids at hi
    rw [closed, ite_eq_left hi]
    exact le_rfl

theorem successor_proposer (missing : w.start % 4 ∉ w.ids) :
    (successor w states h room).start % 4 ∈ w.ids :=
  (RoundProposal.one_of_two w).resolve_left missing

/-- The first entries use the common origin 0. Each responder waits its
own W and finishes its local timeout processing within R additional ticks.
These bounds preclude skipping ahead early. R is independent of the voting
work allowance P, as is W of the successor's local timeout T. -/
structure Timeout (initial : ℕ → ℕ) (S W R : ℕ) : Prop where
  entered : ∀ i ∈ w.ids, initial i ≤ S
  waited : ∀ i ∈ w.ids, initial i + W ≤ s.time.entry i
  advanced : ∀ i ∈ w.ids, s.time.entry i ≤ initial i + W + R

variable {initial : ℕ → ℕ} {S W R : ℕ}

theorem timeout_entries (elapsed : Timeout w s initial S W R) : Entries w s W (S + R) := by
  intro i hi
  have := elapsed.entered i hi
  have := elapsed.waited i hi
  have := elapsed.advanced i hi
  omega

theorem timeout_skew (elapsed : Timeout w s initial S W R)
    (i : ℕ) (hi : i ∈ w.ids) (j : ℕ) (hj : j ∈ w.ids) :
    s.time.entry i ≤ s.time.entry j + (S + R) := by
  have entries := timeout_entries w s elapsed
  have := (entries i hi).2
  have := (entries j hj).1
  omega

/-- The evidence condition can be established even without phase timings
or an assumption on when the voting stage expires. -/
theorem ready_after_timeout (missing : w.start % 4 ∉ w.ids) (elapsed : Timeout w s initial S W R)
    (enough : S + R + l.A + l.D ≤ l.G)
    (delivery : Timely (successor w states h room) (closed w states) x l) :
    let u := successor w states h room
    u.start % 4 ∈ w.ids ∧ Fresh u ∧ Covers u (inbox u (closed w states) x s l) := by
  have proposer := successor_proposer w states h room missing
  exact ⟨proposer, ready _ _ x s l (successor_aligned w states h room) proposer
    (timeout_entries w s elapsed) enough delivery⟩

/-- From the first entry into the failed turn, allow W for its timeout,
S + R for successor entry skew, G to gather, then four local stages and
three deliveries. This concerns the immediate successor of that one turn. -/
theorem progress_after_timeout (missing : w.start % 4 ∉ w.ids) (elapsed : Timeout w s initial S W R)
    (fits : l.Fits (S + R))
    (delivery : Timely (successor w states h room) (closed w states) x l)
    (kept : Retains w.observed s.observed)
    (stages : Stages (successor w states h room) (closed w states) x s l) :
    let u := successor w states h room
    u.start = w.start + 1 ∧ u.start % 4 ∈ w.ids ∧
    CheckedBy (run u (closed w states) x s l) (W + (S + R + l.G + 4 * l.P + 3 * l.D)) := by
  have proposer := successor_proposer w states h room missing
  exact ⟨rfl, proposer, progress _ _ x s l (successor_aligned w states h room) proposer
    (timeout_entries w s elapsed) fits delivery kept stages⟩

-- J = 3, A = 2 and D = 5 allow gathering at 10. With P = 3, completion
-- by 40 requires a local expiry strictly later than 40.
example : Limits.Fits ⟨3, 5, 2, 10, 41⟩ 3 := by unfold Limits.Fits; decide
example : ¬ Limits.Fits ⟨3, 5, 2, 9, 41⟩ 3 := by unfold Limits.Fits; decide
example : ¬ Limits.Fits ⟨3, 5, 2, 10, 40⟩ 3 := by unfold Limits.Fits; decide

end HomotopicalEncryption.Protocol.Consensus.RoundEntry
