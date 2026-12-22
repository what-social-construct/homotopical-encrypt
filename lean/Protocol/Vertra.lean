module

public import Protocol.Transfer.Signing.StableValue
public import Protocol.Ledger.OwnedFiring
public import Axioms.OracleModality
public import Protocol.Oracle.SpectralSupport
public import Protocol.Transfer.Owned.CertifiedVotes
public import Protocol.Transfer.Owned.Precommit
public import Protocol.Consensus.VoteJournal
public import Protocol.Consensus.RoundLock
public import Protocol.Consensus.RoundLockExample
public import Protocol.Consensus.RoundReplay
public import Protocol.Consensus.CertifiedPrefix
public import Protocol.Consensus.RoundProgress
public import Protocol.Consensus.RoundOpportunity
public import Protocol.Consensus.RoundJournal
public import Protocol.Consensus.RoundChange
public import Protocol.Consensus.RoundProposal
public import Protocol.Consensus.RoundEntry
public import Protocol.Consensus.RoundCatchup
public import Protocol.Consensus.RoundHeal
public import Protocol.Consensus.RoundStair
public import Protocol.Consensus.RoundShared
public import Protocol.Consensus.RoundBuffered
public import Protocol.Consensus.HeightIsolation
public import Protocol.Consensus.RoundRejoin
public import Protocol.Consensus.RoundResend
public import Protocol.Consensus.RoundHandoff
public import Protocol.Consensus.RoundPrecommit
public import Protocol.Storage.PublicStack.Recovery
public import Protocol.Storage.PublicStack.Pieces
public import Protocol.Storage.PublicStack.PieceBudget
public import Protocol.Routing.BucketPath
public import Protocol.Routing.Submission

/-!
# Vertra transfer and delivery proofs

Focused review entry for Paper 2, sections 3–7. Start with the anchored
owner message, the individual resource firing, and the supplied spectral
observation. The checked candidate and the exact list of authenticated votes
give the certified transition. VoteJournal covers the single-phase profile.
For the two-phase profile, RoundReplay derives the RoundLock rules from
checked reservations and the origin of the observed signed ballots.
CertifiedPrefix applies agreement at every shared height of two histories.
RoundProgress proves a decision deadline for a favorable buffered round.
RoundOpportunity finds a compatible proposer within four turns when
the three honest participants retain their evidence and locks.
RoundChange allows a bounded number of precommit rounds and recomputes
the proposer from the updated locks. RoundJournal derives checked histories
from the compact signer transitions and retained quorum certificates.
RoundProposal proves that a sufficiently informed proposer can instead
use the current journals without bounding earlier changes.
RoundEntry accounts for one missed proposer, timeout processing, retained
evidence and the time needed to gather it before the next choice.
RoundCatchup allows different paths to a common turn. RoundHeal
derives that turn when two responders reopen ahead of the third.
RoundStair derives both jumps and a decision bound for three distinct
restart rounds under the stated delivery and timer assumptions.
RoundShared accounts for a common timer setting and the original expiry
of an early responder whose vote the triple needs.
RoundBuffered derives the later decision after a lone prevote, with
the next offer buffered and both proposers' vote timers renewed.
HeightIsolation keeps an earlier ballot and peer report out of the next
height's quorum and catch-up checks under the same roster.
RoundRejoin identifies the first pair of current reports after a restart
and compares the first reservation with the uninterrupted signer.
RoundResend covers interruption after that reservation and before broadcast.
Under faithful recovery, an exact retry releases the same signed share.
RoundHandoff treats a first delivery before interruption. A retry preserves
one receiver's table and supplies exactly the missing vote to the other.
RoundPrecommit recovers the lock and its checked prevote certificate.
Retry of the precommit leaves all prior prevote checks unchanged.
Owned.Precommit checks the remaining exchange at all three active peers,
certifies their common computed successor and links it to the supplied
first-height checkpoint and certificate.
PublicStack.Recovery separates publication and acknowledgment for
a single pinned extension under atomic pointer replacement.
PublicStack.Pieces accounts for verified payload bytes across restarts
and composes two checked history extensions into a single ordered suffix.
PieceBudget adds a fixed inventory charge, lost reservations and a
criterion for completing the remaining downloads within the allowance.

Submission proves the attempt bound and stability of the four references
at a station despite retries and renewal on either path. BucketPath
proves unchanged delivery under the signed handoff rule. The
executable adapters are separate targets under Protocol. See
Storage.PublicStack.CertifiedChain, Storage.PublicStack.RoundChain,
Storage.PublicStack.ValidatorChain,
Storage.PublicStack.LocalChain and Routing.LocalRelay.
-/
