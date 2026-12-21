module

public import Protocol.Consensus.RoundOpportunity

@[expose] public section

/-!
# Rotation across a bounded number of precommit rounds

Use a single checked trace at one height. A precommit by any responder
can spoil the choice of a highest lock holder. Only the first three rounds
of each four-turn rotation can intervene before that holder proposes.
Scan disjoint triples and recompute the holder at the first clear triple.
A bound of B distinct occupied rounds suffices for a turn at offset ≤ 3B + 3.

The scan is a witness in the analysis. It requires no exchange of journals.
The cut immediately before the selected round is a possible starting state
for a new one-round run. It does not erase a live reservation or assert that
the observed suffix followed that run. Retained evidence, timely service
from the cut, and the cost of reaching it are separate obligations.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Consensus.RoundChange

open RoundBallot (Verified Phase check message? digits domain)
open RoundReplay (Journal Trace row selected saved prevoteOK precommitOK replay)
open RoundOpportunity (Window Inputs Retains Service)
open RoundProgress (budget)
open Evidence.TransferCodec (Bytes)
open ValidatorRegistry (Ballot)

variable {C : Committee ℕ} {height : ℕ} {v : Verified} {n r : ℕ}

/-! ## Cutting a checked trace

The original observation table can contain *later* honest signatures.
Keeping them when trimming their reservations would break provenance.
Restrict the table by the round field of each signed message.
-/

def readDigits (bs : Bytes) : ℕ :=
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private theorem read_digits (width r : ℕ) (fits : r < 256 ^ width) :
    readDigits (digits width r) = r := by
  induction width generalizing r with
  | zero => simpa [digits, readDigits] using (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)).symm
  | succ width ih =>
    have smaller : r / 256 < 256 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using fits
    rw [digits]
    change (UInt8.ofNat r).toNat + 256 * readDigits (digits width (r / 256)) = r
    rw [ih _ smaller, UInt8.toNat_ofNat']
    exact Nat.mod_add_div r 256

/-- Only used for restricting the observation table. This is not a message validator. -/
def roundField (msg : Bytes) : ℕ :=
  readDigits (((msg.drop domain.length).take 8).reverse)

private theorem field_of_message {p : Phase} {x : VoteTarget} {msg : Bytes}
    (encoded : message? r p x = some msg) : roundField msg = r := by
  unfold message? at encoded
  split at encoded <;> [skip; contradiction]
  rename_i fits
  cases Option.some.inj encoded
  rw [roundField, List.drop_left, List.take_left' (by simp [RoundBallot.digits_length]),
    List.reverse_reverse]
  exact read_digits 8 r fits

def earlier (v : Verified) (n : ℕ) : Verified :=
  fun i msg sig => v i msg sig && decide (roundField msg < n)

theorem earlier_retained (v : Verified) (n : ℕ) : Retains (earlier v n) v :=
  fun _ _ _ seen => (Bool.and_eq_true_iff.mp seen).1

/-- Both phases and all signatures on an earlier well-formed ballot are preserved. -/
theorem check_earlier (v : Verified) (lt : r < n) (p : Phase) (x : VoteTarget)
    (shares : List Ballot) :
    check C height (earlier v n) r p x shares = check C height v r p x shares := by
  unfold check
  split
  · rfl
  · rename_i msg encoded
    simp [earlier, field_of_message encoded, lt]

private theorem row_take (j : Journal C height) (lt : r < n) :
    row (j.take n) r = row j r := by
  simp only [row, List.getElem?_take_of_lt lt]

private theorem selected_take (j : Journal C height) (lt : r < n) (p : Phase) :
    selected (j.take n) p r = selected j p r := by
  cases p <;> simp only [selected, row_take j lt]

theorem saved_take (j : Journal C height) (le : r ≤ n) :
    saved (j.take n) r = saved j r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold saved at *
    simp only [RoundLock.lock, selected_take j (show r < n from le),
      ih (Nat.le_of_succ_le le)]

private theorem prevote_earlier (lt : r < n) (entry : RoundReplay.Row C height)
    (old : Option (ℕ × RoundLock.AcceptedBlock C height))
    (ok : prevoteOK v r old entry = true) :
    prevoteOK (earlier v n) r old entry = true := by
  unfold prevoteOK at ok ⊢
  split at ok <;> try rfl
  rcases Bool.or_eq_true_iff.mp ok with same | changed
  · exact Bool.or_eq_true_iff.mpr (.inl same)
  obtain ⟨⟨k, shares⟩, stored, valid⟩ := (Option.any_eq_true ..).mp changed
  obtain ⟨between, signed⟩ := Bool.and_eq_true_iff.mp valid
  have prior : k < n := lt_trans (of_decide_eq_true between).2 lt
  refine Bool.or_eq_true_iff.mpr (.inr ((Option.any_eq_true ..).mpr
    ⟨(k, shares), stored, Bool.and_eq_true_iff.mpr ⟨between, ?_⟩⟩))
  exact (check_earlier v prior _ _ _).trans signed

theorem replay_take {j : Journal C height} (ok : replay v j = true) (n : ℕ) :
    replay (earlier v n) (j.take n) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((List.length_take_le' n j).trans
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)), List.all_eq_true.mpr ?_⟩
  intro r mem
  have lt := lt_of_lt_of_le (List.mem_range.mp mem) (List.length_take_le n j)
  rw [row_take j lt, saved_take j lt.le]
  obtain ⟨pv, pc⟩ := RoundReplay.checked_row ok r
  refine Bool.and_eq_true_iff.mpr ⟨prevote_earlier lt _ _ pv, ?_⟩
  unfold precommitOK at pc ⊢
  split at pc <;> [rfl; exact (check_earlier v lt _ _ _).trans pc]

def cut (t : Trace C height v) (n : ℕ) : Trace C height (earlier v n) where
  faulty := t.faulty
  registered := t.registered
  below := t.below
  journal i := (t.journal i).take n
  checked i reg good := replay_take (t.checked i reg good) n
  origin := by
    intro i reg good msg sig seen
    obtain ⟨recorded, field⟩ := Bool.and_eq_true_iff.mp seen
    obtain ⟨r, p, x, choice, encoded⟩ := t.origin i reg good msg sig recorded
    have lt : r < n := (field_of_message encoded) ▸ (of_decide_eq_true field :
      roundField msg < n)
    exact ⟨r, p, x, (selected_take (t.journal i) lt p).trans choice, encoded⟩

/-! ## A finite scan, with one charge per skipped triple -/

/-- Check the first three positions of a rotation. Discard an occupied
triple and start the next rotation at its fourth position. -/
def scan (first : ℕ) (busy : Finset ℕ) : ℕ → ℕ
  | 0 => first
  | fuel + 1 =>
    if ∃ k ∈ busy, first ≤ k ∧ k < first + 3 then
      scan (first + 3) (busy.filter (first + 3 ≤ ·)) fuel
    else first

theorem scan_spec (first : ℕ) (busy : Finset ℕ) (B : ℕ) (count : busy.card ≤ B) :
    first ≤ scan first busy B ∧ scan first busy B ≤ first + 3 * B ∧
    ∀ k, scan first busy B ≤ k → k < scan first busy B + 3 → k ∉ busy := by
  induction B generalizing first busy with
  | zero =>
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero count)
    simp [scan, empty]
  | succ b ih =>
    rw [scan]
    split
    · rename_i hit
      obtain ⟨k, mem, _, lt⟩ := hit
      have smaller : (busy.filter (first + 3 ≤ ·)).card < busy.card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro all
        exact (Nat.not_le_of_gt lt) (Finset.mem_filter.mp (all mem)).2
      obtain ⟨low, high, clear⟩ := ih (first + 3) (busy.filter (first + 3 ≤ ·)) (by omega)
      refine ⟨by omega, by omega, ?_⟩
      intro i lower upper member
      exact clear i lower upper (Finset.mem_filter.mpr ⟨member, low.trans lower⟩)
    · rename_i clear
      exact ⟨le_rfl, by omega, fun k lo hi mem => clear ⟨k, mem, lo, hi⟩⟩

example : scan 5 {7, 9} 2 = 11 := by decide
example : scan 5 {8, 9} 2 = 5 := by decide

/-! ## Returning the selected journal prefix -/

variable (w : Window C height)

/-- Multiple reservations in the same round are charged once. A reservation
counts even when no one observed the signature or when its target is unchanged.
The latest possible turn itself is outside this half-open interval. -/
def occupied (B : ℕ) : Finset ℕ :=
  ((Finset.range (3 * B + 3)).image (w.start + ·)).filter fun k =>
    w.ids.any fun i => (selected (w.trace.journal i) .precommit k).isSome

def shift (b : ℕ) (room : b + 3 < 2 ^ 64) : Window C height :=
  { w with start := b, room := room }

/-- The proposer is selected before the cut, with its rank computed strictly
from reservations preceding the start of this rotation. -/
def freshCut : Window C height :=
  { w with observed := earlier w.observed w.turn, trace := cut w.trace w.turn }

theorem cut_leader : (freshCut w).leader = w.leader := by
  have same : (freshCut w).rank = w.rank := by
    funext i
    simp only [Window.rank, freshCut, cut, saved_take (w.trace.journal i) w.rotation.1]
  unfold Window.leader
  rw [same]
  rfl

theorem cut_turn : (freshCut w).turn = w.turn := by
  simp only [Window.turn, cut_leader, show (freshCut w).start = w.start from rfl]

theorem cut_quiet
    (clear : ∀ i ∈ w.ids, ∀ k, w.start ≤ k → k < w.turn →
      selected (w.trace.journal i) .precommit k = none) : (freshCut w).Quiet where
  fresh i _ := by
    rw [cut_turn]
    exact List.length_take_le _ _
  silent := by
    intro i hi k lo lt
    rw [cut_turn] at lt
    exact (selected_take (w.trace.journal i) lt .precommit).trans (clear i hi k lo lt)

/-- An intervening reservation need not spoil a turn. If the same proposer
is still selected when ranks are recomputed just before its turn, use its
*current* lock and evidence. This needs room for the re-based window, but
neither a change bound nor equality of the old and new locks. -/
theorem compatible_with_changes (s : Inputs C height) (room : w.turn + 3 < 2 ^ 64)
    (still : (shift w w.turn room).leader = w.leader)
    (kept : Retains (earlier w.observed w.turn) s.observed) :
    ∀ i ∈ w.ids, ((freshCut w).run s).permitted i = true := by
  let u := shift w w.turn room
  have leader : u.leader = w.leader := still
  have start : u.start = w.turn := rfl
  have turn : u.turn = w.turn := by
    rw [Window.turn, start, leader, w.rotation.2.2]
    omega
  have quiet : (freshCut u).Quiet := cut_quiet u (by
    intro _ _ _ lo lt
    omega)
  have same : (freshCut u).trace.journal = (freshCut w).trace.journal := by
    funext i
    change (w.trace.journal i).take u.turn = (w.trace.journal i).take w.turn
    rw [turn]
  have sameRun : (freshCut u).run s = (freshCut w).run s := by
    simp only [Window.run, Window.nomination, cut_turn, cut_leader, leader, turn, same]
    rfl
  rw [← sameRun]
  apply (freshCut u).compatible s quiet
  change Retains (earlier w.observed u.turn) s.observed
  rw [turn]
  exact kept

variable (B : ℕ)

/-- Recompute the maximizing holder after skipping occupied triples. The chosen
window uses the same committee, height, responders and underlying journals. -/
def rotation (count : (occupied w B).card ≤ B) (room : w.start + 3 * B + 3 < 2 ^ 64) :
    Window C height :=
  shift w (scan w.start (occupied w B) B) (by
    have upper := (scan_spec w.start _ B count).2.1
    exact lt_of_le_of_lt (Nat.add_le_add_right upper 3) room)

/-- The only journals passed to the new run are the original histories
strictly before the selected turn. -/
def opportunity (count : (occupied w B).card ≤ B) (room : w.start + 3 * B + 3 < 2 ^ 64) :
    Window C height :=
  freshCut (rotation w B count room)

variable (count : (occupied w B).card ≤ B) (room : w.start + 3 * B + 3 < 2 ^ 64)

include count room

theorem rotation_bounds :
    w.start ≤ (rotation w B count room).start ∧
    (rotation w B count room).start ≤ w.start + 3 * B := by
  have bounds := scan_spec w.start _ B count
  exact ⟨bounds.1, bounds.2.1⟩

theorem clear_before_turn (i : ℕ) (hi : i ∈ w.ids) (k : ℕ)
    (lo : (rotation w B count room).start ≤ k) (lt : k < (rotation w B count room).turn) :
    selected (w.trace.journal i) .precommit k = none := by
  obtain ⟨lower, upper⟩ := rotation_bounds w B count room
  have stop := (rotation w B count room).rotation.2.1
  have absent := (scan_spec w.start _ B count).2.2 k lo (lt_of_lt_of_le lt stop)
  cases stored : selected (w.trace.journal i) .precommit k with
  | none => rfl
  | some x =>
    exfalso
    apply absent
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨k - w.start, Finset.mem_range.mpr (by omega), Nat.add_sub_of_le (lower.trans lo)⟩,
        List.any_eq_true.mpr ⟨i, hi, ?_⟩⟩
    simp [stored]

theorem opportunity_quiet : (opportunity w B count room).Quiet :=
  cut_quiet (rotation w B count room) (clear_before_turn w B count room)

theorem opportunity_spec :
    let a := opportunity w B count room
    w.start ≤ a.turn ∧ a.turn ≤ w.start + 3 * B + 3 ∧
    a.turn % 4 = a.leader ∧ a.leader ∈ w.ids ∧
    (∀ i, a.trace.journal i = (w.trace.journal i).take a.turn) ∧
    a.observed = earlier w.observed a.turn ∧ a.Quiet := by
  let a := opportunity w B count room
  have bounds : w.start ≤ a.start ∧ a.start ≤ w.start + 3 * B :=
    rotation_bounds w B count room
  have same : a.turn = (rotation w B count room).turn := cut_turn _
  refine ⟨bounds.1.trans a.rotation.1, a.rotation.2.1.trans (Nat.add_le_add_right bounds.2 3),
    a.rotation.2.2, a.leader_mem, ?_, ?_, opportunity_quiet w B count room⟩
  · intro i
    rw [same]
    rfl
  · rw [same]
    rfl

theorem compatible (s : Inputs C height)
    (kept : Retains (opportunity w B count room).observed s.observed) :
    ∀ i ∈ w.ids, ((opportunity w B count room).run s).permitted i = true :=
  (opportunity w B count room).compatible s (opportunity_quiet w B count room) kept

/-- Time is measured from entry into the selected round. The trace alone
does not assert timely arrival at this cut or force any run to extend it. -/
theorem progress (s : Inputs C height) {S P D : ℕ}
    (kept : Retains (opportunity w B count room).observed s.observed)
    (service : Service ((opportunity w B count room).run s) S P D) :
    let a := opportunity w B count room
    w.start ≤ a.turn ∧ a.turn ≤ w.start + 3 * B + 3 ∧
    ∀ i ∈ w.ids, (a.run s).finishAt i ≤ budget S P D ∧
      (a.run s).finishAt i < s.time.expiry i ∧
      check C height s.observed a.turn .prevote (a.run s).block.val ((a.run s).prevotes i) = true ∧
      check C height s.observed a.turn .precommit (a.run s).block.val
        ((a.run s).precommits i) = true ∧
      (a.run s).decision i = some (a.run s).block.val := by
  have h := opportunity_spec w B count room
  exact ⟨h.1, h.2.1, ((opportunity w B count room).progress s
    (opportunity_quiet w B count room) kept service).2.2⟩

end HomotopicalEncryption.Protocol.Consensus.RoundChange
