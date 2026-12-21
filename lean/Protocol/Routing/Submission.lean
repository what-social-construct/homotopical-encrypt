module

public import Std

@[expose] public section

/-!
# Signed payment references on either submission path

Fix one issuer key, committee, epoch, height, parent, ordered pair of relay
endpoints and recipient. The external verifier authenticates this scope and
the decoded envelope. The two attempt logs and the station inbox are
serialized independently. A reservation can be lost before transmission.
Delivery can be delayed or repeated, even after a later reservation.

The lists below are newest first. Only their lengths and the latest inbox
entry are consulted to authorize new writes. The rest records the trace
for the proof. This assumes intact storage and does not prove delivery,
receipt of an acknowledgment, or authority to spend.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Routing.Submission

structure References where
  cell : List UInt8
  observation : List UInt8
  firstProof : List UInt8
  secondProof : List UInt8
  deriving DecidableEq

structure Envelope where
  refs : References
  issued : Nat
  expires : Nat
  signature : List UInt8
  deriving DecidableEq

def limit : Nat := 4

def Live (verify : Envelope → Bool) (now : Nat) (e : Envelope) : Prop :=
  verify e = true ∧ e.issued ≤ now ∧ now < e.expires ∧ e.expires - e.issued ≤ 3600

/-- Exact retry or non-overlapping renewal of precisely the same four digests. -/
def follows (old next : Envelope) : Bool :=
  decide (old = next ∨ (old.expires ≤ next.issued ∧ old.refs = next.refs))

def accepts (stored : Option Envelope) (next : Envelope) : Bool :=
  match stored with
  | none => true
  | some old => follows old next

variable {verify : Envelope → Bool} {a b inbox : List Envelope}

/-- A relay reserves before connecting. All attempts, including failed
connections and retries after a lost ACK, spend the same allowance. -/
inductive Trace (verify : Envelope → Bool) :
    List Envelope → List Envelope → List Envelope → Prop
  | start : Trace verify [] [] []
  | primary {a b q e t} (prior : Trace verify a b q) (ok : Live verify t e)
      (space : a.length < limit) : Trace verify (e :: a) b q
  | backup {a b q e t} (prior : Trace verify a b q) (ok : Live verify t e)
      (space : b.length < limit) : Trace verify a (e :: b) q
  | receive {a b q e t} (prior : Trace verify a b q) (sent : e ∈ a ∨ e ∈ b)
      (ok : Live verify t e) (allowed : accepts q.head? e = true) :
      Trace verify a b (e :: q)

theorem Trace.bounded (tr : Trace verify a b inbox) :
    a.length ≤ limit ∧ b.length ≤ limit ∧ a.length + b.length ≤ 8 := by
  induction tr with
  | start => decide
  | primary _ _ space ih | backup _ _ space ih =>
    simp only [List.length_cons]
    unfold limit at *
    omega
  | receive _ _ _ _ ih => exact ih

private theorem follows_trans {x y z : Envelope} {t : Nat}
    (xy : follows x y = true) (yz : follows y z = true) (live : Live verify t y) :
    follows x z = true := by
  simp only [follows, decide_eq_true_eq] at *
  rcases xy with rfl | ⟨early, first⟩
  · exact yz
  rcases yz with rfl | ⟨late, second⟩
  · exact .inr ⟨early, first⟩
  exact .inr ⟨Nat.le_trans early (Nat.le_trans live.2.1
    (Nat.le_trans (Nat.le_of_lt live.2.2.1) late)), first.trans second⟩

/-- Although the station only tests the latest entry, every accepted
renewal follows *all* older entries, even across a change of relay. -/
theorem Trace.ordered (tr : Trace verify a b inbox) :
    inbox.Pairwise (fun newer older => follows older newer = true) ∧
    ∀ e ∈ inbox, ∃ t, Live verify t e := by
  induction tr with
  | start => simp
  | primary _ _ _ ih | backup _ _ _ ih => exact ih
  | @receive a b q e t _ _ live allowed ih =>
    refine ⟨List.pairwise_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · cases q with
      | nil => simp
      | cons prev rest =>
        have next : follows prev e = true := allowed
        obtain ⟨_, prevLive⟩ := ih.2 prev List.mem_cons_self
        intro x hx
        rcases List.mem_cons.mp hx with rfl | member
        · exact next
        exact follows_trans ((List.pairwise_cons.mp ih.1).1 x member) next prevLive
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | member
      · exact ⟨t, live⟩
      exact ih.2 x member

theorem Trace.same_references (tr : Trace verify a b inbox)
    {x y : Envelope} (left : x ∈ inbox) (right : y ∈ inbox) : x.refs = y.refs := by
  obtain ⟨sorted, _⟩ := tr.ordered
  cases inbox with
  | nil => contradiction
  | cons current rest =>
    have kept : ∀ e ∈ current :: rest, e.refs = current.refs := by
      intro e mem
      rcases List.mem_cons.mp mem with rfl | older
      · rfl
      have relation := (List.pairwise_cons.mp sorted).1 e older
      simp only [follows, decide_eq_true_eq] at relation
      exact relation.elim (congrArg Envelope.refs) And.right
    exact (kept x left).trans (kept y right).symm

end HomotopicalEncryption.Protocol.Routing.Submission
