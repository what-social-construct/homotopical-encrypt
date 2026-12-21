module

public import Protocol.Consensus.ValidatorRegistry

@[expose] public section

/-!
# Agreement within one validator voting slot

Each validator durably reserves the exact canonical vote bytes before signing.
An execution interleaves these local reservations. A restart can keep the
same journal, and a retry can recover an existing reservation. The model
assumes a single persistent history for each honest key, with no rollback or
fork. Binding observed honest signatures to that history is a runtime premise.

The conclusion concerns one committee, epoch, height, round and phase.
Changing round or phase permits a new reservation. No lock or cross-round
finality rule is assumed or proved here.
-/

namespace HomotopicalEncryption.Protocol.Consensus.VoteJournal

open Evidence.TransferCodec (Bytes encodeVoteTarget encodeVoteTarget_injective)
open ValidatorRegistry (Ballot checkSupport certificate_of_checked)

/-- These are the coordinates of the local vote filename. The validator ID
    selects the journal directory, separately from this slot. -/
structure Slot where
  committee : TCB.Hash32
  epoch : ℕ
  height : ℕ
  round : ℕ
  phase : ℕ
  deriving DecidableEq

def slot (t : VoteTarget) : Slot :=
  let p := t.proposal
  ⟨p.committeeDigest, p.epoch, p.height, p.round, p.phase⟩

abbrev Journal := ℕ × Slot → Option Bytes

/-- Publish a new reservation atomically, retry identical bytes, or reject. -/
def reserve (j : Journal) (id : ℕ) (target : VoteTarget) : Option Journal :=
  match j (id, slot target) with
  | none => some (Function.update j (id, slot target) (some (encodeVoteTarget target)))
  | some old => if old = encodeVoteTarget target then some j else none

theorem retry {j : Journal} {id : ℕ} {t : VoteTarget}
    (saved : j (id, slot t) = some (encodeVoteTarget t)) :
    reserve j id t = some j := by
  simp [reserve, saved]

theorem reject_conflict {j : Journal} {id : ℕ} {t u : VoteTarget}
    (saved : j (id, slot t) = some (encodeVoteTarget t))
    (same : slot t = slot u) (different : t ≠ u) :
    reserve j id u = none := by
  rw [same] at saved
  simp [reserve, saved, encodeVoteTarget_injective.eq_iff, different]

theorem reserve_written {j j' : Journal} {id : ℕ} {t : VoteTarget}
    (ok : reserve j id t = some j') :
    j' (id, slot t) = some (encodeVoteTarget t) := by
  unfold reserve at ok
  split at ok
  · cases ok
    exact Function.update_self _ _ _
  · rename_i old saved
    split at ok
    · rename_i same
      cases ok
      exact saved.trans (congrArg some same)
    · contradiction

theorem reserve_preserves {j j' : Journal} {id : ℕ} {t : VoteTarget}
    {key : ℕ × Slot} {bytes : Bytes}
    (ok : reserve j id t = some j') (saved : j key = some bytes) :
    j' key = some bytes := by
  unfold reserve at ok
  split at ok
  · rename_i vacant
    cases ok
    have ne : key ≠ (id, slot t) := by
      rintro rfl
      simp [vacant] at saved
    rw [Function.update_of_ne ne]
    exact saved
  · split at ok
    · cases ok
      exact saved
    · contradiction

/-- An idle step includes a restart from the last persisted journal. A
    reservation may survive even if the process fails before it can sign. -/
structure Execution where
  state : ℕ → Journal
  initial : state 0 = fun _ => none
  step : ∀ n, state (n + 1) = state n ∨
    ∃ id t, reserve (state n) id t = some (state (n + 1))

namespace Execution

def Reserved (run : Execution) (id : ℕ) (t : VoteTarget) : Prop :=
  ∃ n, reserve (run.state n) id t = some (run.state (n + 1))

theorem persists (run : Execution) {m n : ℕ} {key : ℕ × Slot} {bytes : Bytes}
    (later : m ≤ n) (saved : run.state m key = some bytes) :
    run.state n key = some bytes := by
  induction later with
  | refl => exact saved
  | @step k _ ih =>
    rcases run.step k with idle | ⟨_, _, ok⟩
    · rw [idle]
      exact ih
    · exact reserve_preserves ok ih

/-- Compare the two reservations at a common later point, then use the
    injective vote codec to recover every target field, including judgment. -/
theorem target_eq (run : Execution) {id : ℕ} {t u : VoteTarget}
    (left : run.Reserved id t) (right : run.Reserved id u)
    (same : slot t = slot u) : t = u := by
  obtain ⟨m, hm⟩ := left
  obtain ⟨n, hn⟩ := right
  have ht := run.persists (Nat.le_max_left (m + 1) (n + 1)) (reserve_written hm)
  have hu := run.persists (Nat.le_max_right (m + 1) (n + 1)) (reserve_written hn)
  rw [same] at ht
  exact encodeVoteTarget_injective (Option.some.inj (ht.symm.trans hu))

/-- External signatures are verified on the exact encoded target. For honest
    signers we additionally require provenance in this execution. Faulty
    signers can sign without a reservation. -/
def Authenticated (run : Execution) (faulty : Finset ℕ)
    (verify : ℕ → Bytes → Bytes → Prop) (target : VoteTarget) (votes : List Ballot) : Prop :=
  ∀ b ∈ votes, verify b.1 (encodeVoteTarget target) b.2 ∧
    (b.1 ∉ faulty → run.Reserved b.1 target)

/-- Two checked weighted certificates from the same voting slot agree on
    the entire target, even if they carry different subsets of signatures. -/
theorem same_slot_agreement (run : Execution) (committee : Committee ℕ)
    (verify : ℕ → Bytes → Bytes → Prop) (faulty : Finset ℕ)
    (registered : faulty ⊆ committee.members)
    (bound : 3 * committee.supportWeight faulty < committee.totalWeight)
    {t u : VoteTarget} {left right : List Ballot}
    (same : slot t = slot u)
    (ql : checkSupport committee t left = true)
    (qr : checkSupport committee u right = true)
    (hl : run.Authenticated faulty verify t left)
    (hr : run.Authenticated faulty verify u right) :
    t = u := by
  obtain ⟨L, _, sl⟩ := certificate_of_checked committee t left verify ql
    (fun b hb => (hl b hb).1)
  obtain ⟨R, _, sr⟩ := certificate_of_checked committee u right verify qr
    (fun b hb => (hr b hb).1)
  obtain ⟨id, _, inL, inR, honest⟩ :=
    L.certificates_intersect_nonfaulty R faulty registered bound
  rw [sl, List.mem_toFinset] at inL
  rw [sr, List.mem_toFinset] at inR
  obtain ⟨a, ha, aid⟩ := List.mem_map.mp inL
  obtain ⟨b, hb, bid⟩ := List.mem_map.mp inR
  have storedL := (hl a ha).2
  have storedR := (hr b hb).2
  rw [aid] at storedL
  rw [bid] at storedR
  exact run.target_eq (storedL honest) (storedR honest) same

end Execution
end HomotopicalEncryption.Protocol.Consensus.VoteJournal
