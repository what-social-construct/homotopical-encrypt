module

public import Protocol.Transfer.Owned.Executable

@[expose] public section

/-!
# The resource firing computed by an owned transfer

Each public resource ID is one place. A transition consumes one token at
the input place, creates one at the output place, and records the consumed
ID in the spent set. The projection forgets block headers, evidence and
signatures. It describes the resource effect of a checked successor, with
no converse from resource checks to authorization or settlement.
-/

namespace HomotopicalEncryption.Protocol.Ledger.OwnedFiring

open OwnedResource (Catalog Checks values)
open Transfer.Owned (ResourceTransfer CheckedTransfer Config)
open Transfer.Owned.Executable (Bytes resourceCheck checkedPacket successor run)
open Sheaf CellularSheaf

variable {Owner Asset : Type}

/-- A firing is guarded by the catalog, availability and freshness checks.
    Its two output coordinates are determined by the original marking and IDs. -/
structure Fires (catalog : Catalog Owner Asset) (move : ResourceTransfer Owner)
    (before after : State ℕ ℕ) : Prop where
  checks : Checks catalog move before
  marking : after.marking = move.flow.apply before.marking
  spent : after.spent = insert move.input before.spent

namespace Fires

variable {catalog : Catalog Owner Asset} {move : ResourceTransfer Owner}
  {before after : State ℕ ℕ}

theorem enabled (f : Fires catalog move before after) : move.flow.Enabled before.marking :=
  f.checks.enabled

theorem coordinates (f : Fires catalog move before after) :
    after.marking move.input = 0 ∧ after.marking move.output = 1 ∧
    ∀ id, id ≠ move.input → id ≠ move.output → after.marking id = before.marking id := by
  rw [f.marking]
  exact ⟨f.checks.flow_input, f.checks.flow_output, f.checks.flow_other⟩

theorem aggregate_eq [DecidableEq Asset] (f : Fires catalog move before after) :
    (values catalog).value after.marking = (values catalog).value before.marking := by
  rw [f.marking]
  exact move.flow.value_apply _ _ f.enabled f.checks.conserves

/-- Even a change of signer or output cannot make the spent input eligible. -/
theorem no_reuse (f : Fires catalog move before after) (next : ResourceTransfer Owner)
    (same : next.input = move.input) : ¬ Checks catalog next after := by
  intro h
  apply h.input_fresh
  rw [same, f.spent]
  exact Finset.mem_insert_self _ _

end Fires

section Executable

variable {Vertex Edge Face Receipt : Type} [Fintype Vertex] [Fintype Edge] [Fintype Face]
  {X : OrientedTwoComplex Vertex Edge Face} {F : CellularSheaf X} [DecidableEq Asset]
  {cfg : Config F Bytes Asset Receipt} {move : ResourceTransfer Bytes} {bytes : Bytes}

/-- This is the packet/successor interface used to evaluate a proposed vote.
    A tentative successor alone does not publish a ledger update. -/
theorem of_checkedPacket {packet : Evidence.TransferTranscript.ProofPacket Bytes}
    (ok : checkedPacket cfg move bytes = some packet) :
    Fires cfg.catalog move cfg.before (successor cfg move packet) := by
  have accepted := (Transfer.Owned.Executable.checkedPacket_isSome_eq_check cfg move bytes).symm.trans
    (congrArg Option.isSome ok)
  refine ⟨(CheckedTransfer.ofCheck accepted).prechecks.resources,
    Transfer.Owned.Executable.markingAfter_eq move cfg.before.marking, ?_⟩
  change Nullifiers.consume cfg.before.spent [move.input] = _
  ext id
  simp [Nullifiers.consume]

/-- A successful run has exactly this enabled firing and spent-set update. -/
theorem of_run {after : State ℕ ℕ} (ok : run cfg move bytes = some after) :
    Fires cfg.catalog move cfg.before after := by
  obtain ⟨packet, checked, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact of_checkedPacket checked

/-- Even freshly constructed packet bytes cannot spend the same ID again. -/
theorem run_replay_rejected {after : State ℕ ℕ} (ok : run cfg move bytes = some after)
    (nextCfg : Config F Bytes Asset Receipt) (source : nextCfg.before = after)
    (next : ResourceTransfer Bytes) (same : next.input = move.input) (newBytes : Bytes) :
    run nextCfg next newBytes = none := by
  cases h : run nextCfg next newBytes with
  | none => rfl
  | some _ =>
    have fresh := (of_run h).checks.input_fresh
    rw [source, same, (of_run ok).spent] at fresh
    exact (fresh (Finset.mem_insert_self _ _)).elim

end Executable

namespace TwoSevens

/-- ID 0 belongs to Alice, while Bob owns ID 2 and the new outputs.
    All IDs represent seven units of the same asset. -/
def catalog : Catalog Bytes Unit where
  owner id := if id = 0 then [1] else [2]
  asset := OwnedResource.Fixture.catalog.asset
  amount := OwnedResource.Fixture.catalog.amount
  positive := OwnedResource.Fixture.catalog.positive

def payment : ResourceTransfer Bytes := ⟨0, 1, [1]⟩

/-- Only the projected inventory is material here. -/
noncomputable def before (header : State ℕ ℕ) : State ℕ ℕ :=
  { header with marking := Finsupp.single 0 1 + Finsupp.single 2 1, spent := ∅ }

noncomputable def after (header : State ℕ ℕ) : State ℕ ℕ :=
  { header with marking := Finsupp.single 2 1 + Finsupp.single 1 1, spent := {0} }

theorem payment_fires (header : State ℕ ℕ) :
    Fires catalog payment (before header) (after header) := by
  constructor
  · constructor <;> simp [catalog, payment, before, OwnedResource.Fixture.catalog]
  · change Finsupp.single 2 1 + Finsupp.single 1 1 =
      (Finsupp.single 0 1 + Finsupp.single 2 1 - Finsupp.single 0 1 : Marking ℕ) +
        Finsupp.single 1 1
    rw [add_tsub_cancel_left]
  · simp [after, before, payment]

/-- The aggregate stays at fourteen. Alice's 0-to-3 request was eligible
    before the firing and fails after it, despite the other live seven.
    Substituting ID 2 also fails until Bob supplies his own owner label.
    These are the executable resource checks, before signature verification. -/
theorem equal_value_not_interchangeable (header : State ℕ ℕ) :
    (values catalog).value (before header).marking () = 14 ∧
    (values catalog).value (after header).marking () = 14 ∧
    (after header).marking 2 = 1 ∧ (after header).spent = {0} ∧
    resourceCheck catalog ⟨0, 3, [1]⟩ (before header) = true ∧
    resourceCheck catalog ⟨0, 3, [1]⟩ (after header) = false ∧
    resourceCheck catalog ⟨2, 3, [1]⟩ (after header) = false ∧
    resourceCheck catalog ⟨2, 3, [2]⟩ (after header) = true := by
  rw [(payment_fires header).aggregate_eq]
  have total : (values catalog).value (before header).marking () = 14 := by
    simp [before, map_add, OwnedResource.value_single, catalog, OwnedResource.Fixture.catalog]
  refine ⟨total, total, ?_⟩
  simp [resourceCheck, catalog, OwnedResource.Fixture.catalog, before, after]

end TwoSevens
end HomotopicalEncryption.Protocol.Ledger.OwnedFiring
