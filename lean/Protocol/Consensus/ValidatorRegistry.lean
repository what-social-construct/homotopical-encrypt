module

public import Protocol.Consensus.Quorum
public import Protocol.Evidence.TransferCodec
public import Protocol.Storage.Sha256

@[expose] public section

/-!
# From a pinned validator registry to the weighted quorum kernel

A validator ID is the index in the ordered registry. Only active keys appear.
The external verifier checks possession over the entire snapshot and the ID.
A roster digest authenticates nothing until compared with an independent pin.
-/

namespace HomotopicalEncryption.Protocol.Consensus.ValidatorRegistry

open Storage.CoupledCodec (encodeNat frame)
open Evidence.TransferCodec (Bytes encodeVoteTarget)

structure Entry where
  key : Bytes
  weight : ℕ

structure Snapshot where
  epoch : ℕ
  /-- Names the chain, funding state, spending rules and approved owner verifier. -/
  profile : TCB.Hash32
  entries : List Entry

def Snapshot.encode (s : Snapshot) : Bytes :=
  "VERTRA_VALIDATORS_V1".toUTF8.data.toList ++ encodeNat s.epoch
    (Ephemeral.ScopeCodec.encodeFixed s.profile (encodeNat s.entries.length
      (s.entries.flatMap fun e => frame e.key (encodeNat e.weight []))))

def Snapshot.digestBytes (s : Snapshot) : Storage.Sha256.DigestBytes :=
  Storage.Sha256.digestBytes s.encode

def Snapshot.possession (s : Snapshot) (id : ℕ) : Bytes :=
  "VERTRA_VALIDATOR_POSSESSION_V1".toUTF8.data.toList ++ encodeNat id s.encode

def Snapshot.weight (s : Snapshot) (id : ℕ) : ℕ :=
  (s.entries[id]?.map Entry.weight).getD 0

/-- Reject duplicate keys even at different IDs. Unregistered indices have zero weight. -/
def Snapshot.committee? (s : Snapshot) : Option (Committee ℕ) :=
  let members := Finset.range s.entries.length
  if h : members.Nonempty ∧ (s.entries.map Entry.key).Nodup ∧
      (∀ e ∈ s.entries, e.key.length = 32) ∧ (∀ i ∈ members, 0 < s.weight i) then
    some ⟨Storage.Sha256.toHash32 s.digestBytes, s.epoch, members, s.weight, h.1, h.2.2.2⟩
  else none

abbrev Ballot := ℕ × Bytes

/-- The same list that was authenticated supplies the IDs used in the threshold.
Reject duplicates, even when the remaining distinct signers already form a quorum. -/
def checkSupport (committee : Committee ℕ) (target : VoteTarget) (votes : List Ballot) : Bool :=
  let ids := votes.map Prod.fst
  decide (ids.Nodup ∧ target.proposal.committeeDigest = committee.digest ∧
    target.proposal.epoch = committee.epoch ∧ ids.toFinset ⊆ committee.members ∧
    2 * committee.totalWeight < 3 * committee.supportWeight ids.toFinset)

/-- The signature interface receives the entire canonical vote, including judgment. -/
def authentication (verify : ℕ → Bytes → Bytes → Prop) : VoteAuthentication ℕ Bytes :=
  ⟨fun id target signature => verify id (encodeVoteTarget target) signature⟩

/-- Reflection into the existing certificate type. Cryptographic verification is
an explicit premise on each exact signature, with no assumed signer uniqueness. -/
theorem certificate_of_checked (committee : Committee ℕ) (target : VoteTarget)
    (votes : List Ballot) (verify : ℕ → Bytes → Bytes → Prop)
    (support : checkSupport committee target votes = true)
    (authenticated : ∀ b ∈ votes, verify b.1 (encodeVoteTarget target) b.2) :
    ∃ cert : QuorumCertificate committee (authentication verify),
      cert.target = target ∧ cert.supporters = (votes.map Prod.fst).toFinset := by
  unfold checkSupport at support
  dsimp only at support
  obtain ⟨_, digest, epoch, registered, threshold⟩ := of_decide_eq_true support
  have signed : ∀ v : ↥(votes.map Prod.fst).toFinset,
      ∃ sig, verify v.val (encodeVoteTarget target) sig := by
    intro v
    obtain ⟨b, inVotes, same⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
    exact ⟨b.2, same ▸ authenticated b inVotes⟩
  choose signature good using signed
  exact ⟨⟨target, ⟨digest, epoch⟩, _, ⟨registered, threshold⟩,
    fun v => ⟨signature v, good v⟩⟩, rfl, rfl⟩

end HomotopicalEncryption.Protocol.Consensus.ValidatorRegistry
