module

public import Protocol.Consensus.RoundPrecommit
public import Protocol.Transfer.Owned.CertifiedVotes

@[expose] public section

/-!
# Certifying the checked transfer after a locked precommit retry

At height two, round one, peer 3 reopens a guarded reservation. The first
copy reached 1 alone. After the retry, the other two signers supply the
remaining four directed deliveries. Every active view can then check both
ordered certificates and certify the same computed owner transition.

The tables represent verified observations under the same pinned roster.
Delivery of these shares, authentic recovery, the original checked packet,
the observation and the runtime contract are inputs. This result does not
model storage operations, progress, or when a late reader learns the tip.
-/

set_option autoImplicit false

namespace HomotopicalEncryption.Protocol.Transfer.Owned.Precommit

open Sheaf CellularSheaf
open Evidence.TransferCodec (Bytes encodeVoteTarget)
open Consensus
open ValidatorRegistry (Ballot checkSupport authentication)
open RoundBallot (Verified votes message? message_injective)
open HeightIsolation (Event)
open RoundLock (AcceptedBlock)
open RoundResend (Signer)
open RoundPrecommit (body encoded deliveries)

variable {C : Committee ℕ} {x : AcceptedBlock C 2} {k : Signer}
  {v early late : Verified} {s t : RoundJournal.State C 2} {g : RoundRejoin.Snapshot C}
  {bs : List Ballot} {a b : Bytes}

/-- Check the captured peer precommit under the same registered verifier.
The argument `dst` already contains the verified backing prevotes. -/
def deliver (k : Signer) (x : AcceptedBlock C 2) (id : ℕ) (sig : Bytes)
    (dst : Verified) : Verified :=
  if sig.length = 64 ∧ k.verify id (body x) sig = true then
    Event.insert ⟨id, 1, .precommit, x.val, body x, sig, encoded x⟩ dst
  else dst

theorem prevotes_preserved (k : Signer) (x : AcceptedBlock C 2) (id : ℕ) (sig : Bytes)
    (dst : Verified) (bs : List Ballot) :
    RoundBallot.check C 2 (deliver k x id sig dst) 1 .prevote x.val bs =
      RoundBallot.check C 2 dst 1 .prevote x.val bs := by
  unfold deliver
  split
  · unfold RoundBallot.check
    split
    · rfl
    · rename_i msg enc
      have different : msg ≠ body x := by
        intro eq
        have phase := (message_injective (enc.trans (congrArg some eq)) (encoded x)).2.1
        contradiction
      simp [Event.insert, different]
  · rfl

/-- Shares 1 and 2 are locally observed and independently verifiable.
Receiver 1 has the original share from 3, while 2 lacks it. Both have
checked the carried list of prevotes for this target. -/
structure Exchange (k : Signer) (x : AcceptedBlock C 2) (bs : List Ballot)
    (early late : Verified) (a b : Bytes) : Prop where
  first : early 3 (body x) (k.sign (body x)) = true
  missing : ¬ votes late .precommit 3 1 x
  left : RoundBallot.check C 2 early 1 .prevote x.val bs = true
  right : RoundBallot.check C 2 late 1 .prevote x.val bs = true
  ownOne : early 1 (body x) a = true
  ownTwo : late 2 (body x) b = true
  one : a.length = 64 ∧ k.verify 1 (body x) a = true
  two : b.length = 64 ∧ k.verify 2 (body x) b = true
  enough : C.IsQuorum {1, 2, 3}

def ballots (k : Signer) (x : AcceptedBlock C 2) (a b : Bytes) : List Ballot :=
  [(1, a), (2, b), (3, k.sign (body x))]

/-- The final tables in validator order 1, 2, 3. First record 3's own
reissued precommit locally and deliver it to both peers. The four further
messages supply 1 and 2 to 3, 1 to 2 and 2 to 1. Operations at distinct
receivers do not share a table. -/
def views (k : Signer) (x : AcceptedBlock C 2) (bs : List Ballot)
    (early late v : Verified) (a b : Bytes) : List Verified :=
  [deliver k x 2 b (deliveries k x bs early 1),
   deliver k x 1 a (deliveries k x bs late 1),
   deliver k x 2 b (deliver k x 1 a (deliveries k x bs v 1))]

def Checked (x : AcceptedBlock C 2) (prevotes precommits : List Ballot) (dst : Verified) : Prop :=
  RoundBallot.check C 2 dst 1 .prevote x.val prevotes = true ∧
  RoundBallot.check C 2 dst 1 .precommit x.val precommits = true

private theorem precommits (signed : RoundPrecommit.Signed k x)
    (ex : Exchange k x bs early late a b) (dst : Verified)
    (one : dst 1 (body x) a = true) (two : dst 2 (body x) b = true)
    (three : dst 3 (body x) (k.sign (body x)) = true) :
    RoundBallot.check C 2 dst 1 .precommit x.val (ballots k x a b) = true := by
  have bound : checkSupport C x.val (ballots k x a b) = true := by
    simpa [checkSupport, ballots, x.property.1.1, x.property.1.2, Committee.IsQuorum]
      using ex.enough
  have sorted : ((ballots k x a b).map Prod.fst).Pairwise (· < ·) := by
    change List.Pairwise (· < ·) [1, 2, 3]
    decide
  have valid : x.val.judgment = .Valid := x.property.2.2
  simp only [RoundBallot.check, encoded x, bound, x.property.2.1, valid, sorted,
    Bool.and_eq_true, decide_eq_true_eq]
  simp [ballots, ex.one.1, ex.two.1, signed.1, one, two, three]

/-- Faithful recovery identifies the proof file used at all three peers.
The first retry is redundant at 1 and new at 2. Only after the remaining
deliveries do we conclude success of both ordered checks at every view. -/
theorem checked_exchange (recovery : RoundPrecommit.Recovery v g s t x)
    (signed : RoundPrecommit.Signed k x) (file : (.precommit, 1, x, 1, bs) ∈ s.files)
    (ex : Exchange k x bs early late a b) :
    RoundPrecommit.Retried v k s t x bs ∧
    deliveries k x bs early 1 = early ∧ deliveries k x bs late 1 ≠ late ∧
    ∀ dst ∈ views k x bs early late v a b, Checked x bs (ballots k x a b) dst := by
  obtain ⟨proof, retry⟩ := RoundPrecommit.exact_retry recovery signed
  have same := RoundPrecommit.unique_file recovery.original x proof bs retry.before.file file
  subst proof
  obtain ⟨_, _, kept, gained, _⟩ :=
    RoundPrecommit.partial_delivery retry ex.first ex.missing ex.right 0 1 0
  refine ⟨retry, kept, gained, ?_⟩
  intro dst member
  simp only [views, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine ⟨by rw [prevotes_preserved, kept]; exact ex.left, ?_⟩
    rw [kept]
    apply precommits signed ex <;> simp [deliver, ex.two, Event.insert, ex.ownOne, ex.first]
  · refine ⟨by rw [prevotes_preserved, RoundPrecommit.prevote_check_unchanged]; exact ex.right, ?_⟩
    rw [RoundPrecommit.received signed ex.right 0]
    apply precommits signed ex <;>
      simp [deliver, ex.one, Event.insert, RoundPrecommit.event, ex.ownTwo]
  · refine ⟨?_, ?_⟩
    · rw [prevotes_preserved, prevotes_preserved, RoundPrecommit.prevote_check_unchanged]
      exact retry.before.checked
    · rw [RoundPrecommit.received signed retry.before.checked 0]
      apply precommits signed ex <;>
        simp [deliver, ex.one, ex.two, Event.insert, RoundPrecommit.event]

/-! ## From outer signatures to the checked owner transition -/

/-- The authentication interface supplies the canonical inner target bytes.
Restore the outer domain, unsigned round and phase before consulting the
table. No signature on a bare inner message is required. -/
def outer (dst : Verified) (id : ℕ) (inner sig : Bytes) : Prop :=
  dst id (RoundBallot.domain ++ ((RoundBallot.digits 8 1).reverse ++
    RoundBallot.Phase.precommit.byte :: inner)) sig = true

theorem outer_iff (dst : Verified) (id : ℕ) (x : AcceptedBlock C 2) (sig : Bytes) :
    outer dst id (encodeVoteTarget x.val) sig ↔ dst id (body x) sig = true := by
  simp [outer, body, message?]

variable {Vertex Edge Face Asset Receipt : Type}
  [Fintype Vertex] [Fintype Edge] [Fintype Face] [DecidableEq Asset]
  {X : OrientedTwoComplex Vertex Edge Face} {F : CellularSheaf X}
  {cfg : Config F Bytes Asset Receipt} {move : ResourceTransfer Bytes} {bytes : Bytes}
  {packet : Evidence.TransferTranscript.ProofPacket Bytes} {runtime : TCB.RuntimeBoundary}

/-- The certifying quorum uses the same supporter IDs and the same
computed successor, with a signature contract local to this receiver. -/
def CertifiedAt (cfg : Config F Bytes Asset Receipt) (move : ResourceTransfer Bytes)
    (bytes : Bytes) (packet : Evidence.TransferTranscript.ProofPacket Bytes)
    (runtime : TCB.RuntimeBoundary) (x : AcceptedBlock C 2) (dst : Verified)
    (pc : List Ballot) : Prop :=
  ∃ checked : CheckedTransfer cfg move bytes,
    Executable.successor cfg move packet = checked.candidate.after ∧
    ∃ cert : Ledger.CertifiedTransition runtime cfg.policy (cfg.bindings checked.proof.packet)
        checked.candidate C (authentication (outer dst)),
      cert.quorum.target = x.val ∧ cert.quorum.supporters = (pc.map Prod.fst).toFinset

/-- Transport the outer check through the exact proposal and judgment
chosen by the packet evaluator. -/
theorem certified_of_precommits (parsed : Executable.checkedPacket cfg move bytes = some packet)
    (wf : runtime.WellFormed) (ticks : ℕ)
    (target : x.val = ⟨cfg.hashes.proposal packet, Axioms.SpectralV1.judgment ticks⟩)
    {dst : Verified} {pc : List Ballot}
    (ok : RoundBallot.check C 2 dst 1 .precommit x.val pc = true) :
    CertifiedAt cfg move bytes packet runtime x dst pc := by
  have valid : Axioms.SpectralV1.judgment ticks = .Valid :=
    (congrArg VoteTarget.judgment target).symm.trans x.property.2.2
  simp only [RoundBallot.check, encoded x, Bool.and_eq_true, List.all_eq_true] at ok
  have support := ok.1.1
  rw [target] at support
  have auth : ∀ z ∈ pc, outer dst z.1 (encodeVoteTarget x.val) z.2 :=
    fun z hz => (outer_iff dst z.1 x z.2).mpr (ok.2 z hz).2
  rw [target] at auth
  obtain ⟨checked, after, _, cert, ids⟩ := certified_of_votes cfg move bytes packet parsed runtime wf
    C pc (outer dst) ticks valid support auth
  have same : packet = checked.proof.packet := Option.some.inj
    ((Executable.checkedPacket_decode cfg move bytes packet parsed).symm.trans checked.proof.decoded)
  have proposal : cert.quorum.target.proposal = x.val.proposal := by
    rw [cert.proposalMatches, target, same]
    rfl
  have judgment : cert.quorum.target.judgment = .Valid := cert.accepts
  have accepted : x.val.judgment = .Valid := x.property.2.2
  exact ⟨checked, after, cert, congrArg₂ VoteTarget.mk proposal (judgment.trans accepted.symm), ids⟩

/-- The three verified views certify one computed transition at the
supplied parent. Its input is spent, even if a subsequent transfer names
another output. The result is conditional on the specified deliveries. -/
theorem certified_exchange (recovery : RoundPrecommit.Recovery v g s t x)
    (signed : RoundPrecommit.Signed k x) (file : (.precommit, 1, x, 1, bs) ∈ s.files)
    (ex : Exchange k x bs early late a b)
    (parsed : Executable.checkedPacket cfg move bytes = some packet)
    (wf : runtime.WellFormed) (ticks : ℕ)
    (target : x.val = ⟨cfg.hashes.proposal packet, Axioms.SpectralV1.judgment ticks⟩) :
    Ledger.OwnedFiring.Fires cfg.catalog move cfg.before (Executable.successor cfg move packet) ∧
    ∀ dst ∈ views k x bs early late v a b,
      Checked x bs (ballots k x a b) dst ∧
      CertifiedAt cfg move bytes packet runtime x dst (ballots k x a b) := by
  have checked := (checked_exchange recovery signed file ex).2.2.2
  refine ⟨Ledger.OwnedFiring.of_checkedPacket parsed, ?_⟩
  intro dst hd
  exact ⟨checked dst hd, certified_of_precommits parsed wf ticks target (checked dst hd).2⟩

/-- Attach any one of the completed views to its previously checked first
height. The parent tip and state root are supplied by the caller's trusted
checkpoint. Derive the two links from the certified second transition.
The prefix contains complete targets, without an equality of archive bytes. -/
theorem extends_parent {dst prior : Verified} {pc priorPC : List Ballot} {r : ℕ}
    {parent : VoteTarget}
    (first : RoundBallot.check C 1 prior r .precommit parent priorPC = true)
    (tip : cfg.before.tipHash = parent.proposal.blockDigest)
    (root : parent.proposal.afterStateRoot =
      cfg.hashes.state (Evidence.TransferTranscript.StateContent.ofState cfg.before))
    (completed : Checked x bs pc dst ∧ CertifiedAt cfg move bytes packet runtime x dst pc) :
    x.val.proposal.parentDigest = parent.proposal.blockDigest ∧
    x.val.proposal.beforeStateRoot = parent.proposal.afterStateRoot ∧
    x.val.proposal.afterStateRoot = cfg.hashes.state
      (Evidence.TransferTranscript.StateContent.ofState (Executable.successor cfg move packet)) ∧
    CertifiedPrefix.Certified C (fun h => if h = 1 then prior else dst) 0 [parent, x.val] := by
  obtain ⟨second, checked, after, cert, same, _⟩ := completed
  have proposal := (congrArg VoteTarget.proposal same).symm.trans cert.proposalMatches
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [proposal]
    exact cert.valid.parentMatches.trans tip
  · rw [proposal, root]
    exact checked.before_root_bound
  · rw [proposal, after]
    exact checked.after_root_bound
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have positions : i = 0 ∨ i = 1 := by omega
    rcases positions with rfl | rfl
    · exact ⟨r, priorPC, first⟩
    · exact ⟨1, pc, second.2⟩

end HomotopicalEncryption.Protocol.Transfer.Owned.Precommit
