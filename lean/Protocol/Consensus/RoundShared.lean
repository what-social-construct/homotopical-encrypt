module

public import Protocol.Consensus.RoundStair

@[expose] public section

/-!
# Two jumps with a common timeout and gather interval

B reopens first at the intermediate round. A and C open later at a lower
round and at the next round respectively. The late start gives C enough
time on its original timer and prevents A's intermediate proposal from
preceding B's new status. The authenticated reports, staggered contacts,
absence of interfering votes and service assumptions are those of RoundStair.

The converse timing test concerns only the modeled three emitters. When
C's alarm precedes or coincides with B's first possible offer, C cannot
prevote in this run. No fourth vote, prior certificate for this round or
earlier proposal is supplied. A later round is a separate execution.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundShared

open RoundStair (Bounds Plan Actions Scenario Prior First Phases resumed voting)
open RoundEntry (Exchange Limits Timely CheckedBy)
open RoundOpportunity (Inputs Retains)
open RoundHeal (Drift elapsed)
open RoundProgress (Run)
open RoundCatchup (Feed)
open RoundJournal (State)
open RoundBallot (check)

variable {C : Committee ℕ} {height : ℕ} {w : RoundOpportunity.Window C height}
  {f : Feed w} {a : Plan} {d : Bounds} {l : Limits} {c m g : ℕ}

/-- B's actual reopen is tick zero. It spends at most W+E in its
intermediate round and R more advancing. -/
def upper (d : Bounds) := d.W + d.E + d.R

/-- Charge the early responder only for the interval it may already have
spent online at B's entry. This does not restart or extend its alarm. -/
def reserve (d : Bounds) (c : ℕ) := d.W - (upper d - c)

def effective (d : Bounds) (l : Limits) (c : ℕ) : Limits :=
  { l with T := reserve d c }

def budget (d : Bounds) (l : Limits) := d.J + l.G + d.E + 4 * l.P + 3 * l.D

/-- c lower-bounds C's reopen and m lower-bounds A's first entry into
the middle round. These are elapsed times from B's reopen. g is the actual
gather duration of B. The same configured G also applies to A at m. -/
structure Fits (d : Bounds) (l : Limits) (c m g : ℕ) : Prop where
  common : d.V = d.W ∧ d.H = l.G ∧ l.T = d.W
  early : l.G ≤ g + d.E
  late : g ≤ l.G + d.E
  first : d.I + d.E < d.W
  quiet : upper d + d.J + d.E < m + l.G
  gather : d.J + l.A + l.D + d.E ≤ l.G
  expiry : budget d l + d.E < d.W
  original : upper d + budget d l + d.E < c + d.W

theorem Fits.remaining (fit : Fits d l c m g) : budget d l + d.E < reserve d c := by
  have := fit.expiry
  have := fit.original
  unfold reserve
  omega

theorem Fits.drift (fit : Fits d l c m g) : Drift (effective d l c) d.J d.E g :=
  ⟨fit.early, fit.late, fit.gather, fit.remaining⟩

/-- In particular, lower bounds on the two late boots can suffice.
The measured first jump may supply a stronger lower bound for m. -/
theorem first_after_boot (steps : Actions f a) :
    max (a.boot a.A) (a.boot a.C) ≤ a.first := by
  have := steps.high.sent
  have := (f.registered _ _ steps.high.accepted).2.2
  have := steps.order
  unfold Plan.first
  omega

structure Window (f : Feed w) (a : Plan) (l : Limits) (c m g : ℕ) : Prop where
  actions : Actions f a
  zero : a.boot a.B = 0
  high : c ≤ a.boot a.C
  middle : m ≤ a.first
  fits : Fits a.d l c m g
  frontier : ∀ i ∈ w.ids, ∀ status, f.accepted i status →
    status.received ≤ upper a.d + a.d.J → status.round ≤ w.start

namespace Window

variable (h : Window f a l c m g)
include h

theorem ceiling : a.ceiling (some (reserve a.d c)) = upper a.d := by
  simp [Plan.ceiling, upper, h.zero]

theorem gates : a.Gates (some (reserve a.d c)) := by
  have common := h.fits.common
  have expiry := h.fits.expiry
  have remaining := h.fits.remaining
  have later := h.fits.original
  have := h.high
  have := h.middle
  have := h.fits.quiet
  unfold budget at expiry remaining later
  refine ⟨h.fits.first, common.1.ge, ?_, by omega, ?_, ?_, ?_⟩
  · rw [h.ceiling]
    omega
  · rw [h.ceiling]
    change upper a.d + reserve a.d c ≤ _
    unfold reserve
    omega
  · exact Nat.sub_le _ _
  · change _ < reserve a.d c
    omega

/-- Reuse the same first-trigger rules and signer transitions. Only the
amount of time that must remain after convergence has changed. -/
theorem stair : Scenario f a (some (reserve a.d c)) where
  toActions := h.actions
  fits := h.gates
  frontier := by
    rw [h.ceiling]
    exact h.frontier

variable {states : ℕ → State C height} (log : Prior w a states)
  {x : Exchange C height} {s : Inputs C height}
include log

theorem convergence :
    (First f a.A a.b (a.boot a.A) (a.alarm a.A) a.high a.middle ∧ a.middle.round = a.m) ∧
    (¬ RoundHeal.Enabled f a.B a.m (a.alarm a.B)) ∧
    (First f a.A a.m a.first a.middleAlarm a.high a.next ∧ a.next.round = w.start) ∧
    a.last < a.proposeAt ∧ a.origin ≤ upper a.d ∧
    ∀ i ∈ w.ids, a.entry i ≤ a.origin + a.d.J ∧ a.origin + a.d.J < a.expiry i ∧
      (resumed w a states i).cursor.limit ≤ w.start ∧
      (resumed w a states i).locked = (states i).locked ∧
      (resumed w a states i).files = (states i).files := by
  obtain ⟨first, wait, second, quiet, all⟩ := h.stair.convergence log
  exact ⟨first, wait, second, quiet, h.stair.origin_bound.trans h.ceiling.le, all⟩

/-- The actual run uses the original alarm for C and freshly armed alarms
for A and B. The effective interval is used only to prove sufficient slack.
Every responder verifies the prevote and precommit quorums and decides. -/
theorem progress
    (delivery : Timely (h.stair.after log) (resumed w a states) x (elapsed (effective a.d l c) a.d.E g))
    (kept : Retains w.observed s.observed)
    (ok : Phases (RoundEntry.run (h.stair.after log) (resumed w a states)
      x (voting a s) (elapsed (effective a.d l c) a.d.E g)) (effective a.d l c)) :
    let run := RoundEntry.run (h.stair.after log) (resumed w a states) x (voting a s)
      (elapsed (effective a.d l c) a.d.E g)
    CheckedBy run (budget a.d l) ∧
    ∀ i ∈ w.ids, a.origin + run.finishAt i ≤ upper a.d + budget a.d l ∧
      a.origin + run.finishAt i < a.expiry i := by
  obtain ⟨checked, all⟩ := h.stair.progress log rfl h.fits.drift delivery kept ok
  rw [h.ceiling] at all
  exact ⟨checked, all⟩

end Window

/-! ## The early responder can lose its vote -/

/-- Use any clock origin. C may expire E late. B's timeout and its
subsequent gather may each fire E early. At equality C has already lost
the strict deadline. This is a sufficient failure condition. The negation
of the positive timing test alone implies no such failure. -/
theorem expired_before_offer
    (late : a.alarm a.C ≤ a.boot a.C + a.d.W + a.d.E)
    (early : a.boot a.B + a.d.W ≤ a.alarm a.B + a.d.E)
    (wait : a.d.H ≤ g + a.d.E)
    (order : a.boot a.C + a.d.W + 3 * a.d.E ≤ a.boot a.B + a.d.W + a.d.H) :
    a.alarm a.C ≤ a.origin + g := by
  unfold Plan.origin
  omega

/-- An operator can also observe timeout completion, which may include
extra work beyond alarm expiry. No late-alarm estimate is needed then. -/
theorem expired_of_completion {done : ℕ} (completed : a.alarm a.C ≤ done)
    (wait : a.d.H ≤ g + a.d.E) (early : done + a.d.E ≤ a.origin + a.d.H) :
    a.alarm a.C ≤ a.origin + g := by omega

/-- Holding the other guards fixed, the local deadline test is strict.
One tick of slack at the actual prevote suffices for this test alone. -/
theorem prevote_iff (run : Run C height) (i : ℕ)
    (openProposer : run.offered < run.time.expiry run.proposer)
    (accepted : run.offerOK i = true) (fresh : (run.prior i).length ≤ run.round)
    (compatible : run.permitted i = true) :
    run.prevote i = some (run.share .prevote i) ↔ run.prevoteAt i < run.time.expiry i := by
  simp [Run.prevote, openProposer, accepted, fresh, compatible]

private theorem short_quorum (w : RoundOpportunity.Window C height) (run : Run C height)
    (i : ℕ) (few : (run.prevotes i).length < 3) :
    check C height run.observed run.round .prevote run.block.val (run.prevotes i) = false := by
  have weight (s : Finset ℕ) (sub : s ⊆ C.members) : C.supportWeight s = s.card := by
    unfold Committee.supportWeight
    calc
      _ = ∑ _i ∈ s, (1 : ℕ) := Finset.sum_congr rfl fun j hj => w.unit j (sub hj)
      _ = s.card := by simp
  have insufficient : ValidatorRegistry.checkSupport C run.block.val (run.prevotes i) = false := by
    by_contra! possible
    have accepted := Bool.eq_true_of_not_eq_false possible
    unfold ValidatorRegistry.checkSupport at accepted
    dsimp only at accepted
    obtain ⟨_, _, _, sub, threshold⟩ := of_decide_eq_true accepted
    change 2 * C.supportWeight C.members < _ at threshold
    rw [weight _ Finset.Subset.rfl, weight _ sub] at threshold
    have four : C.members.card = 4 := by rw [w.roster, Finset.card_range]
    have card := ((run.prevotes i).map Prod.fst).toFinset_card_le
    rw [List.length_map] at card
    omega
  unfold check
  split <;> simp [insufficient]

/-- These are consequences of the actual collection and quorum guards.
No delivery or authentication assumption can make two unit votes suffice. -/
structure Miss (run : Run C height) (id : ℕ) : Prop where
  expired : run.time.expiry id ≤ run.offered
  absent : run.prevote id = none
  failed : ∀ i, check C height run.observed run.round .prevote run.block.val
    (run.prevotes i) = false
  no_precommit : ∀ i, run.precommit i = none
  no_decision : ∀ i, run.decision i = none

theorem no_decision (w : RoundOpportunity.Window C height) (run : Run C height)
    (ids : run.ids = w.ids) (id : ℕ) (present : id ∈ w.ids)
    (expired : run.time.expiry id ≤ run.offered) : Miss run id := by
  have late : ¬ run.prevoteAt id < run.time.expiry id := by
    unfold Run.prevoteAt
    omega
  have absent : run.prevote id = none := by simp [Run.prevote, late]
  have failed : ∀ i, check C height run.observed run.round .prevote run.block.val
      (run.prevotes i) = false := by
    intro i
    apply short_quorum w
    have lt : (run.prevotes i).length < run.ids.length := by
      unfold Run.prevotes Run.collect
      apply List.length_filterMap_lt_length_iff_exists.mpr
      exact ⟨id, ids.symm ▸ present, by simp [absent]⟩
    rwa [ids, w.three] at lt
  exact ⟨expired, absent, failed, fun i => by simp [Run.precommit, failed i],
    fun i => by simp [Run.decision, failed i]⟩

/-- The same B-relative schedule as on the positive branch. The offer
can only be later than the gather cutoff. If C is already expired at B's
entry, truncating its residual time to zero still rules out its vote. -/
theorem missed_turn (w : RoundOpportunity.Window C height) (states : ℕ → State C height)
    (x : Exchange C height) (s : Inputs C height) (l : Limits) (present : a.C ∈ w.ids)
    (deadline : a.alarm a.C ≤ a.origin + g) :
    Miss (RoundEntry.run w states x (voting a s) (elapsed l a.d.E g)) a.C := by
  apply no_decision w _ rfl _ present
  change a.expiry a.C - a.origin ≤
    a.entry (w.start % 4) - a.origin + (if w.start % 4 = w.start % 4 then g else 0) +
      s.time.propose
  simp [Plan.expiry]
  omega

/-- If the expired signer takes its ordinary timeout, its next fresh
reservation must be in a later turn. The proof does not force a process
to wake up, or a later proposer to succeed. -/
theorem after_timeout {v : RoundBallot.Verified} {state : State C height} {r : ℕ}
    (reached : RoundJournal.Reachable v state) (free : state.cursor.limit ≤ r)
    (wire : r < 2^64) :
    let next := RoundCatchup.close state (r + 1)
    RoundJournal.Reachable v next ∧ next.locked = state.locked ∧
      ∀ k, next.cursor.limit ≤ k → r < k :=
  ⟨.timeout reached (Nat.le_succ_of_le free) wire, rfl, fun _ hk => hk⟩

/-! ## Illustrative millisecond settings -/

private def sample : Bounds := ⟨6500, 500, 150, 100, 2, 9000, 9000, 3500⟩
private def stages : Limits := ⟨50, 200, 10, 3500, 9000⟩

-- C reopens at or after 6.3s. A's middle entry is at or after 6.9s.
example : Fits sample stages 6300 6900 3498 := by constructor <;> decide
example : Fits sample stages 6300 6900 3502 := by constructor <;> decide
example : upper sample = 9102 ∧ sample.J = 750 ∧ budget sample stages = 5052 ∧
    reserve sample 6300 = 6198 := by decide

-- With B at zero and E = 2, a C boot at 3494 hits the sufficient
-- failure boundary exactly. One tick later defeats this particular test,
-- without establishing any positive deadline.
example : 3494 + 9000 + 3 * 2 = 0 + 9000 + 3500 ∧
    ¬ 3495 + 9000 + 3 * 2 ≤ 0 + 9000 + 3500 := by decide

end HomotopicalEncryption.Protocol.Consensus.RoundShared
