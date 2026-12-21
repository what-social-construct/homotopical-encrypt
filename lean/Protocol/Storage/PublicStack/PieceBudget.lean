module

public import Protocol.Storage.PublicStack.Pieces

@[expose] public section

/-!
# A fixed delivery allowance across reader restarts

Fix one canonical inventory and the independently pinned request. The reader
charges the inventory once and reserves the exact missing length before a
mirror lookup. One lookup may try several mirrors but installs at most one
verified copy. A reservation that never installs a copy is forfeited.
The local counter and inventory must survive restart without rollback.

The cache starts empty here. The model counts application bytes, excluding
framing, invalid replies and TLS. It assumes the inventory describes the
exact verified pieces. The ledger independently checks the reassembled files.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Storage.PublicStack.PieceBudget

open CoupledCodec (Bytes)
open Pieces (Cache size Fetch)

structure Request where
  inventory : Bytes
  parts : List Bytes
  cap : ℕ
  limit : ℕ

def Request.need (q : Request) := q.parts.toFinset

/-- Indices are the surviving cache, total charges, lost verified bytes and
forfeited reservations. A failed lookup and an exit after reservation but
before installation have the same effect at the next recovery boundary. -/
inductive Run (q : Request) : Cache → ℕ → ℕ → ℕ → Prop
  | start (fits : q.inventory.length ≤ q.limit) : Run q ∅ q.inventory.length 0 0
  | restart {h s l f} (prior : Run q h s l f) : Run q h s l f
  | obtain {h s l f p} (prior : Run q h s l f) (required : p ∈ q.need)
      (miss : p ∉ h) (bound : 0 < p.length ∧ p.length ≤ q.cap)
      (reserve : s + p.length ≤ q.limit) :
      Run q (insert p h) (s + p.length) l f
  | forfeit {h s l f p} (prior : Run q h s l f) (required : p ∈ q.need)
      (miss : p ∉ h) (bound : 0 < p.length ∧ p.length ≤ q.cap)
      (reserve : s + p.length ≤ q.limit) :
      Run q h (s + p.length) l (f + p.length)
  | discard {h s l f p} (prior : Run q h s l f) (present : p ∈ h) :
      Run q (h.erase p) s (l + p.length) f

variable {q : Request} {h k : Cache} {s t l f : ℕ}

theorem Run.project (r : Run q h s l f) :
    s ≤ q.limit ∧ ∃ n, Fetch q.need q.cap h n l ∧ s = q.inventory.length + n + f := by
  induction r with
  | start fits => exact ⟨fits, 0, .start, by omega⟩
  | restart _ ih => exact ih
  | obtain _ required miss bound reserve ih =>
    obtain ⟨_, n, run, paid⟩ := ih
    exact ⟨reserve, _, run.obtain required miss bound, by omega⟩
  | forfeit _ _ _ _ reserve ih =>
    obtain ⟨_, n, run, paid⟩ := ih
    exact ⟨reserve, n, run, by omega⟩
  | discard _ present ih =>
    obtain ⟨fits, n, run, paid⟩ := ih
    exact ⟨fits, n, run.discard present, paid⟩

theorem Run.account (r : Run q h s l f) :
    h ⊆ q.need ∧ s = q.inventory.length + size h + l + f ∧ s ≤ q.limit := by
  obtain ⟨fits, n, run, paid⟩ := r.project
  exact ⟨run.account.1, by have := run.account.2; omega, fits⟩

theorem Run.complete (r : Run q h s l f) {data : Bytes}
    (done : Pieces.assemble h q.parts = some data) :
    data = q.parts.flatten ∧ s = q.inventory.length + size q.need + l + f ∧ s ≤ q.limit := by
  obtain ⟨fits, n, run, paid⟩ := r.project
  obtain ⟨contents, total⟩ := run.complete done
  exact ⟨contents, by rw [paid, total, ← Nat.add_assoc]; rfl, fits⟩

/-- No later loss or failed attempt can make an insufficient allowance adequate. -/
theorem Run.insufficient (r : Run q h s l f)
    (short : q.limit + size h < s + size q.need)
    {l' f' : ℕ} (more : l ≤ l') (failures : f ≤ f') (later : Run q k t l' f') :
    Pieces.assemble k q.parts = none := by
  have paid := r.account.2.1
  cases eq : Pieces.assemble k q.parts with
  | none => rfl
  | some data =>
    obtain ⟨_, total, fits⟩ := later.complete eq
    omega

/-- A continuation in which every new reservation installs the requested
piece and no additional copies are lost. It cannot reset the counter. -/
inductive Finish (q : Request) : Cache → ℕ → Cache → ℕ → Prop
  | done {h : Cache} {s : ℕ} : Finish q h s h s
  | step {h k : Cache} {s t : ℕ} {p : Bytes} (required : p ∈ q.need) (miss : p ∉ h)
      (bound : 0 < p.length ∧ p.length ≤ q.cap) (reserve : s + p.length ≤ q.limit)
      (rest : Finish q (insert p h) (s + p.length) k t) : Finish q h s k t

theorem Finish.resume (next : Finish q h s k t) (r : Run q h s l f) : Run q k t l f := by
  induction next with
  | done => exact r
  | step required miss bound reserve _ ih => exact ih (r.obtain required miss bound reserve)

private theorem fill (r : Run q h s l f)
    (valid : ∀ p ∈ q.need, 0 < p.length ∧ p.length ≤ q.cap)
    (funded : q.inventory.length + size q.need + l + f ≤ q.limit)
    (todo : List Bytes) (required : todo.toFinset ⊆ q.need) (covers : q.need ⊆ h ∪ todo.toFinset) :
    ∃ t, Finish q h s q.need t := by
  induction todo generalizing h s with
  | nil =>
    have same := Finset.Subset.antisymm r.account.1 (by simpa using covers)
    rw [← same]
    exact ⟨_, .done⟩
  | cons p ps ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at required
    rw [List.toFinset_cons] at covers
    have rest : q.need ⊆ insert p h ∪ ps.toFinset := by
      intro x hx
      simpa only [Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm, or_comm] using covers hx
    by_cases hit : p ∈ h
    · rw [Finset.insert_eq_of_mem hit] at rest
      exact ih r required.2 rest
    have small : size (insert p h) ≤ size q.need :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨required.1, r.account.1⟩)
    unfold size at small
    rw [Finset.sum_insert hit] at small
    have paid := r.account.2.1
    unfold size at paid funded
    have fits : s + p.length ≤ q.limit := by omega
    have bound := valid p required.1
    obtain ⟨t, next⟩ := ih (r.obtain required.1 hit bound fits) required.2 rest
    exact ⟨t, .step required.1 hit bound fits next⟩

/-- This is an existence criterion for an ideal continuation, with no
assumption that any mirror is actually available. -/
theorem Run.can_finish (r : Run q h s l f)
    (valid : ∀ p ∈ q.need, 0 < p.length ∧ p.length ≤ q.cap) :
    (∃ t, Finish q h s q.need t) ↔ q.inventory.length + size q.need + l + f ≤ q.limit := by
  constructor
  · rintro ⟨t, next⟩
    obtain ⟨_, total, fits⟩ := (next.resume r).account
    omega
  · intro funded
    exact fill r valid funded q.parts (by exact Finset.Subset.refl _) Finset.subset_union_right

/-- Exit at the first provider call, after the charge is durable but
before installation. Reopening preserves the debt and the empty cache. -/
theorem Run.interrupted {p : Bytes} (required : p ∈ q.need)
    (bound : 0 < p.length ∧ p.length ≤ q.cap)
    (fits : q.inventory.length + p.length ≤ q.limit) :
    Run q ∅ (q.inventory.length + p.length) 0 p.length := by
  have initial : Run q ∅ q.inventory.length 0 0 := .start (by omega)
  simpa using (initial.forfeit required (by simp) bound fits).restart

/-- At the exact limit, a loss-free continuation uses the last byte.
This counts the failed reservation even when its content occurs again. -/
theorem Run.exact_after_exit {p : Bytes} (required : p ∈ q.need)
    (valid : ∀ x ∈ q.need, 0 < x.length ∧ x.length ≤ q.cap)
    (limit : q.limit = q.inventory.length + size q.need + p.length) :
    Run q ∅ (q.inventory.length + p.length) 0 p.length ∧
    q.limit - (q.inventory.length + p.length) = size q.need ∧
    Finish q ∅ (q.inventory.length + p.length) q.need q.limit ∧
    Pieces.assemble q.need q.parts = some q.parts.flatten := by
  have r := Run.interrupted required (valid p required) (by omega)
  obtain ⟨t, next⟩ := (r.can_finish valid).mpr (by omega)
  have paid := (next.resume r).account.2.1
  have eq : t = q.limit := by omega
  exact ⟨r, by omega, eq ▸ next, by simp [Pieces.assemble_spec, Request.need]⟩

/-- One byte less still allows the first reservation. Every later run
retaining at least that forfeiture is unable to assemble the request. -/
theorem Run.short_after_exit {p : Bytes} (required : p ∈ q.need)
    (bound : 0 < p.length ∧ p.length ≤ q.cap)
    (limit : q.limit + 1 = q.inventory.length + size q.need + p.length) :
    Run q ∅ (q.inventory.length + p.length) 0 p.length ∧
    q.limit - (q.inventory.length + p.length) + 1 = size q.need ∧
    ∀ {k t l f}, p.length ≤ f → Run q k t l f → Pieces.assemble k q.parts = none := by
  have positive : p.length ≤ size q.need := by
    have sub : ({p} : Cache) ⊆ q.need := Finset.singleton_subset_iff.mpr required
    have le : size {p} ≤ size q.need := Finset.sum_le_sum_of_subset sub
    simpa [size] using le
  have r := Run.interrupted required bound (by omega)
  refine ⟨r, by omega, ?_⟩
  intro k t l f more later
  exact r.insufficient (by simp only [size, Finset.sum_empty] at *; omega)
    (Nat.zero_le l) more later

/-- At the final miss the reader must refuse before starting a lookup.
The last missing piece need not be the first one reserved. -/
theorem Run.refuse_last (r : Run q h s l f) {x : Bytes}
    (miss : x ∉ h) (last : insert x h = q.need)
    (short : q.limit < q.inventory.length + size q.need + l + f) :
    ¬ s + x.length ≤ q.limit := by
  have paid := r.account.2.1
  rw [← last, size, Finset.sum_insert miss] at short
  unfold size at paid
  omega

end HomotopicalEncryption.Protocol.Storage.PublicStack.PieceBudget
