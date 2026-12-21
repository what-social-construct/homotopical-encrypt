module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Protocol.Storage.PublicStack.Recovery

@[expose] public section

/-!
# A checked suffix retrieved in bounded pieces

The list orders the pieces of a file. The set contains the exact bytes
actually verified in a private cache. Reopening does not trust file names.
Successful downloads enter the set once. If a previously verified copy is
lost, charge its length again only when the reader replaces it. Framing,
metadata, failed responses and interrupted writes are outside this count.
The ordered history and the active pointer have separate checks below.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.Pieces

open CoupledCodec (Bytes)

abbrev Cache := Finset Bytes

def size (held : Cache) : ℕ := ∑ bytes ∈ held, bytes.length

/-- Reassemble in inventory order, including repeated occurrences. -/
def assemble (held : Cache) : List Bytes → Option Bytes
  | [] => some []
  | p :: ps => if p ∈ held then (assemble held ps).map (p ++ ·) else none

theorem assemble_spec (held : Cache) (ps : List Bytes) :
    assemble held ps = if ps.toFinset ⊆ held then some ps.flatten else none := by
  induction ps with
  | nil => simp [assemble]
  | cons p ps ih =>
    by_cases mem : p ∈ held <;> simp [assemble, ih, Finset.insert_subset_iff, mem]

/-- The need set is fixed by the requested files. Every successful payload
is a bounded member. A restart without loss costs nothing, however much
of the inventory the next process rechecks. -/
inductive Fetch (need : Cache) (cap : ℕ) : Cache → ℕ → ℕ → Prop
  | start : Fetch need cap ∅ 0 0
  | restart {held received lost} (run : Fetch need cap held received lost) :
      Fetch need cap held received lost
  | obtain {held received lost p} (run : Fetch need cap held received lost)
      (required : p ∈ need) (fresh : p ∉ held) (bounded : 0 < p.length ∧ p.length ≤ cap) :
      Fetch need cap (insert p held) (received + p.length) lost
  | discard {held received lost p} (run : Fetch need cap held received lost)
      (present : p ∈ held) :
      Fetch need cap (held.erase p) received (lost + p.length)

variable {need held : Cache} {cap received lost : ℕ}

theorem Fetch.account (run : Fetch need cap held received lost) :
    held ⊆ need ∧ received = size held + lost := by
  induction run with
  | start => simp [size]
  | restart _ ih => exact ih
  | obtain _ required fresh _ ih =>
    refine ⟨Finset.insert_subset_iff.mpr ⟨required, ih.1⟩, ?_⟩
    rw [ih.2, size, size, Finset.sum_insert fresh]
    omega
  | @discard held received lost p _ present ih =>
    refine ⟨(Finset.erase_subset ..).trans ih.1, ?_⟩
    have h : size (held.erase p) + p.length = size held :=
      Finset.sum_erase_add _ (fun b : Bytes => b.length) present
    omega

/-- A completed transfer with an initially empty cache costs exactly one
copy of each distinct piece plus every copy lost before completion. -/
theorem Fetch.complete {ps : List Bytes} {bytes : Bytes}
    (run : Fetch ps.toFinset cap held received lost)
    (done : assemble held ps = some bytes) :
    bytes = ps.flatten ∧ received = size ps.toFinset + lost := by
  rw [assemble_spec] at done
  split at done
  next ready =>
    have same := Finset.Subset.antisymm run.account.1 ready
    exact ⟨(Option.some.inj done).symm, same ▸ run.account.2⟩
  next => contradiction

/-- After a restart, every surviving verified piece saves its full length.
Both counters include any earlier losses. No further loss occurs here. -/
theorem Fetch.remaining {ps : List Bytes} {final : Cache} {extra : ℕ} {bytes : Bytes}
    (paused : Fetch ps.toFinset cap held received lost)
    (resumed : Fetch ps.toFinset cap final (received + extra) lost)
    (done : assemble final ps = some bytes) :
    extra + size held = size ps.toFinset := by
  have before := paused.account.2
  have after := (resumed.complete done).2
  omega

/-- A two-part historical extension checks exactly the same ordered roots
as a single extension. The cut need not be published. -/
theorem join {prior middle target first second : HistoryIndex.Roots}
    (left : HistoryIndex.continuation prior middle = some first)
    (right : HistoryIndex.continuation middle target = some second) :
    HistoryIndex.continuation prior target = some (first ++ second) := by
  simp only [HistoryIndex.continuation_eq_some_iff] at *
  rw [right, left, List.append_assoc]

/-- A fixed request only exposes its two endpoints, even when its checked
suffix contains several heights and the response is lost. -/
theorem never_intermediate {prior target active intermediate : String} {writes replies : ℕ}
    (run : Recovery.Attempts prior target active writes replies)
    (earlier : intermediate ≠ prior) (later : intermediate ≠ target) :
    active ≠ intermediate := by
  rcases run.invariant with old | new
  · exact old.1 ▸ Ne.symm earlier
  · exact new.1 ▸ Ne.symm later

end HomotopicalEncryption.Protocol.Storage.PublicStack.Pieces
