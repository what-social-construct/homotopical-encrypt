module

public import Protocol.Consensus.HeightIsolation

@[expose] public section

/-!
# Restart after admission and before the first vote

Station 3 reopens its committed height-two snapshot without a vote.
During the receive prefix it has no local timeout, decision or other
signer action. The incoming packets can repeat and can include old
height-one traffic. Current sender 2 reports at least round one. A
round-zero heartbeat from any key, including 1, cannot advance the
station. The first round-one report from 1 completes the pair.

The peer gate uses the actual scope and size checks. Correct parsing,
signature verification and faithful recovery from the same committed
image and guard are inputs. The result concerns one observed sequence,
not eventual delivery, physical storage or a bound on process startup.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundRejoin

open Evidence.TransferCodec (Bytes)
open RoundOpportunity (Window offer)
open RoundCatchup (Feed Report Second close)
open RoundJournal (State Cursor Reachable reserve)
open RoundBallot (Verified)
open RoundLock (AcceptedBlock)
open RoundHeal (Enabled)
open HeightIsolation (Candidates scope receive)

variable {C : Committee ℕ} {w : Window C 2}

/-- The report carries the observed timing metadata. The authenticated
parser must match the reported sender and round to the wire bytes. -/
structure Packet where
  wire : Bytes
  m : Report

structure Link (w : Window C 2) where
  roster : Bytes
  previous : Candidates
  current : Candidates
  source : Feed w
  verify : Bytes → Report → Bool

namespace Link

variable (l : Link w)

def expected := scope C l.roster 2 l.current

/-- The outer scope is checked before using anything from the parser. -/
def accepts (p : Packet) : Bool :=
  receive l.expected p.wire false (fun _ bytes => l.verify bytes p.m)

/-- Restrict the authenticated source to reports actually presented to
the new process. No pre-restart sender maxima are imported. -/
def feed (packets : List Packet) : Feed w where
  accepted i m := i = 3 ∧ l.source.accepted i m ∧
    ∃ p ∈ packets, l.accepts p = true ∧ p.m = m
  present := l.source.present
  registered i m ok := l.source.registered i m ok.2.1
  accurate i m ok := l.source.accurate i m ok.2.1

/-- Current reports supply bytes in scope and a successful independent
parser and signature check. No rank or transition appears in this input. -/
structure Current (p : Packet) : Prop where
  header : ∃ tail, p.wire = l.expected ++ tail
  size : l.expected.length + 9 + 64 ≤ p.wire.length ∧ p.wire.length ≤ 1536
  verified : l.verify p.wire p.m = true
  source : l.source.accepted 3 p.m

theorem Current.seen {l : Link w} {p : Packet} (ok : l.Current p)
    {packets : List Packet} (mem : p ∈ packets) :
    (l.feed packets).accepted 3 p.m := by
  refine ⟨rfl, ok.source, p, mem, ?_, rfl⟩
  have headerEq : p.wire.take l.expected.length = l.expected := by
    obtain ⟨tail, eq⟩ := ok.header
    rw [eq, List.take_left]
  rw [accepts, receive, ite_eq_left ⟨headerEq, ok.size⟩]
  exact ok.verified

/-- Arbitrary prior-height packets, current round-zero heartbeats and
any number of reports from the one currently advanced key. -/
def Earlier (p : Packet) : Prop :=
  (∃ tail, p.wire = scope C l.roster 1 l.previous ++ tail) ∨
  p.m.round = 0 ∨ p.m.sender = 2

theorem Earlier.only {l : Link w} {p : Packet} (h : l.Earlier p)
    (seen : l.accepts p = true) (future : 0 < p.m.round) : p.m.sender = 2 := by
  rcases h with ⟨tail, wire⟩ | zero | sender
  · have different : p.wire.take l.expected.length ≠ l.expected := by
      rw [wire]
      exact HeightIsolation.stale_frame (by decide) (by decide) (by decide) tail
    simp [accepts, receive, different] at seen
  · omega
  · exact sender

end Link

/-- Each prefix is inspected before any independent timeout. The second
report arrives strictly before the initial alarm. Times are relative to
the new process entering zero. The order within a tick is the list order. -/
structure Sequence (l : Link w) (xs : List Packet) (p q : Packet) (alarm : ℕ) : Prop where
  inputs : ∀ k ∈ xs, l.Earlier k
  witnessed : p ∈ xs
  first : l.Current p
  second : l.Current q
  high : p.m.sender = 2 ∧ 1 ≤ p.m.round
  next : q.m.sender = 1 ∧ q.m.round = 1
  order : ∀ k ∈ xs, k.m.received ≤ q.m.received
  openClock : q.m.received < alarm

variable {l : Link w} {xs : List Packet} {p q : Packet} {alarm : ℕ}

/-- A receive-only step fixes the signer when the rule is disabled.
When enabled, any correctly ranked pair closes through the predecessor
of the second-highest round. -/
def Advance (f : Feed w) (t : ℕ) (s out : State C 2) : Prop :=
  (¬ Enabled f 3 0 t ∧ out = s) ∨
    ∃ a b, Second f 3 t a b ∧ 0 < b.round ∧ out = close s b.round

/-- This negative result does not depend on any later report arriving. -/
theorem no_pair (inputs : ∀ k ∈ xs, l.Earlier k) {ys : List Packet} (part : ys <+: xs)
    (t : ℕ) : ¬ Enabled (l.feed ys) 3 0 t := by
  apply RoundHeal.single_sender 2
  rintro m ⟨_, _, k, mem, accepted, rfl⟩ _ future
  exact (inputs k (part.subset mem)).only accepted future

theorem unchanged (inputs : ∀ k ∈ xs, l.Earlier k) {ys : List Packet} (part : ys <+: xs)
    (t : ℕ) (s out : State C 2) : Advance (l.feed ys) t s out ↔ out = s := by
  have disabled := no_pair inputs part t
  constructor
  · rintro (⟨_, eq⟩ | ⟨a, b, rank, pos, _⟩)
    · exact eq
    · exact (disabled ⟨a, b, rank.first, rank.second, rank.distinct,
        ⟨pos.trans_le rank.order, pos⟩, rank.seen⟩).elim
  · exact fun eq => .inl ⟨disabled, eq⟩

/-- The one current sender may report arbitrarily far ahead. Its latest
round cannot force a skip over the second sender's actual round. -/
theorem first_pair (h : Sequence l xs p q alarm) :
    RoundStair.First (l.feed (xs ++ [q])) 3 0 0 alarm p.m q.m ∧ q.m.round = 1 := by
  have left := h.first.seen (packets := xs ++ [q]) (List.mem_append_left _ h.witnessed)
  have right := h.second.seen (packets := xs ++ [q]) (by simp)
  have early := h.order _ h.witnessed
  obtain ⟨sender, high⟩ := h.high
  obtain ⟨other, next⟩ := h.next
  have different : p.m.sender ≠ q.m.sender := by omega
  have alternatives (m : Report) (seen : (l.feed (xs ++ [q])).accepted 3 m)
      (future : 0 < m.round) : m.sender = 2 ∨ m = q.m := by
    obtain ⟨_, _, k, member, accepted, rfl⟩ := seen
    rcases List.mem_append.mp member with before | last
    · exact .inl ((h.inputs _ before).only accepted future)
    · exact .inr (congrArg Packet.m (List.mem_singleton.mp last))
  refine ⟨⟨⟨left, right, different, by omega, early, le_rfl⟩, ?_,
    ⟨left, right, different, ⟨early, le_rfl⟩, by omega, ?_⟩, ?_, h.openClock⟩, next⟩
  · intro t lt
    apply RoundHeal.single_sender 2
    intro m seen arrived future
    rcases alternatives m seen future with one | same
    · exact one
    · subst m
      omega
  · intro m seen _ distinct
    by_cases future : 0 < m.round
    · rcases alternatives m seen future with one | same
      · exact (distinct (one.trans sender.symm)).elim
      · exact same ▸ le_rfl
    · omega
  · unfold RoundCatchup.trigger
    omega

theorem jump_one (h : Sequence l xs p q alarm) (s out : State C 2) :
    Advance (l.feed (xs ++ [q])) q.m.received s out ↔ out = close s 1 := by
  obtain ⟨first, target⟩ := first_pair h
  constructor
  · rintro (⟨disabled, _⟩ | ⟨a, b, rank, _, eq⟩)
    · exact (disabled ⟨p.m, q.m, first.pair⟩).elim
    · rw [eq, rank.unique first.ranked, target]
  · intro eq
    exact .inr ⟨p.m, q.m, first.ranked, by omega, by rw [target, eq]⟩

/-! ## Reopening the original committed signer -/

/-- This is the committed branch of series-status. The fixed decoder
authenticates the image at the original guard path, signer, roster,
parent and admitted height-two targets. It returns the image token and
cursor. A pending prepare record requires separate recovery. -/
structure Snapshot (C : Committee ℕ) where
  image : Bytes
  guard : Bytes
  decode : Bytes → Option (Bytes × Cursor C 2)

def Snapshot.load (g : Snapshot C) : Option (Cursor C 2) := do
  let (token, cursor) ← g.decode g.image
  if g.guard.length = 64 ∧ token = g.guard then some cursor else none

theorem mismatch {g : Snapshot C} {token : Bytes} {cursor : Cursor C 2}
    (parsed : g.decode g.image = some (token, cursor)) (different : token ≠ g.guard) :
    g.load = none := by simp [Snapshot.load, parsed, different]

/-- Only the compact cursor is read here. The reservation table and
release history are proof witnesses and are not presumed byte-identical. -/
structure Reopen (v : Verified) (g : Snapshot C) (before after : State C 2) : Prop where
  original : Reachable v before
  recovered : Reachable v after
  idle : before.cursor = .idle
  admitted : g.load = some before.cursor
  reopened : g.load = some after.cursor

variable {g : Snapshot C} {before after : State C 2} {v : Verified}

theorem Reopen.idle_again (h : Reopen v g before after) : after.cursor = .idle :=
  (Option.some.inj (h.reopened.symm.trans h.admitted)).trans h.idle

private theorem empty_rows {s : State C 2} (ok : Reachable v s) (idle : s.cursor = .idle) :
    s.table = fun _ => {} := by
  funext k
  exact ok.consistent.empty k (by rw [idle]; exact Nat.zero_le k)

private theorem ready {s : State C 2} (ok : Reachable v s) (idle : s.cursor = .idle) :
    Reachable v (close s 1) ∧ (close s 1).cursor.limit = 1 ∧
    (close s 1).journal = [{}] ∧ (close s 1).locked = none ∧
    (close s 1).files = s.files := by
  have blank := empty_rows ok idle
  have limit : s.cursor.limit ≤ 0 + 1 := by rw [idle]; exact Nat.zero_le _
  obtain ⟨reach, atOne, _, files, _⟩ := RoundCatchup.close_preserves ok limit
    (show 0 < 1 by decide) (by decide)
  have unlocked : s.locked = none := by
    rw [← ok.lock_eq 0 (by rw [idle]; exact le_rfl)]
    rfl
  refine ⟨reach, atOne, ?_, unlocked, files⟩
  rw [State.journal, atOne]
  simp [blank, close]

/-- The first actual transition after the restart closes only the silent
round-zero row. The journal agrees with an uninterrupted close from the
same admission. The fallback is available without switch evidence. -/
theorem rejoin (h : Sequence l xs p q alarm) (same : Reopen v g before after)
    (out : State C 2) (x : AcceptedBlock C 2) :
    Advance (l.feed (xs ++ [q])) q.m.received after out ↔
    out = close after 1 ∧ Reachable v out ∧ out.journal = (close before 1).journal ∧
      RoundReplay.replay v out.journal = true ∧ out.cursor.limit = 1 ∧
      out.files = after.files ∧ offer out.journal 1 x = (x, none) := by
  rw [jump_one h]
  constructor
  · intro eq
    subst out
    obtain ⟨ok, limit, journal, lock, files⟩ := ready same.recovered same.idle_again
    have initial := (ready same.original same.idle).2.2.1
    refine ⟨rfl, ok, journal.trans initial.symm, ok.replay, limit, files, ?_⟩
    have saved := ok.lock_eq 1 ((close after 1).cursor.bounds.1.trans limit.le)
    rw [offer, saved, lock]
  · exact fun joined => joined.1

/-- Model one common admitted offer after either path. Each signer can
reserve it once, with the same replay row. The next wholly fresh slot is
then two. A precommit in one still needs its own checked quorum. -/
theorem same_prevote (h : Sequence l xs p q alarm) (same : Reopen v g before after)
    {out : State C 2} (advanced : Advance (l.feed (xs ++ [q])) q.m.received after out)
    (x : AcceptedBlock C 2) :
    let a := reserve (close before 1) 1 x none
    let b := reserve out 1 x none
    Reachable v a ∧ Reachable v b ∧ a.journal = b.journal ∧
      RoundReplay.replay v b.journal = true ∧ b.cursor.limit = 2 ∧
      RoundReplay.selected b.journal .prevote 1 = some x ∧
      RoundReplay.selected b.journal .precommit 1 = none := by
  rw [jump_one h] at advanced
  subst out
  have legal {s : State C 2} (ok : Reachable v s) (idle : s.cursor = .idle) :
      Reachable v (reserve (close s 1) 1 x none) := by
    obtain ⟨closed, limit, _, lock, _⟩ := ready ok idle
    exact .prevote closed limit.le (by decide) (.same (by simp [lock]))
  have a := legal same.original same.idle
  have b := legal same.recovered same.idle_again
  refine ⟨a, b, ?_, b.replay, rfl, ?_, ?_⟩
  · simp only [State.journal, reserve, close, empty_rows same.original same.idle,
      empty_rows same.recovered same.idle_again]
  · rw [b.selected]
    simp [RoundJournal.pick, reserve]
  · rw [b.selected]
    simp [RoundJournal.pick, reserve]

end HomotopicalEncryption.Protocol.Consensus.RoundRejoin
