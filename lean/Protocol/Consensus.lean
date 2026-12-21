module

public import Consensus
public import Axioms.Consensus
public import Protocol.Evidence
public import Protocol.Oracle
public import Protocol.Consensus.Committee
public import Protocol.Consensus.Vote
public import Protocol.Consensus.Quorum
public import Protocol.Consensus.ValidatorRegistry
public import Protocol.Consensus.VoteJournal
public import Protocol.Consensus.RoundLock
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

@[expose] public section

/-!
  Agreement and finality layer.

  Existing `Consensus` modules provide geometric and scoring lemmas. This
  layer now owns pinned validator registries, fully bound authenticated
  votes, weighted certificates and journal-backed same-slot agreement.
  Replay of two-phase ballots gives cross-round agreement under the
  fault and signature-origin premises. Certified lists agree through
  their shared heights when the premises hold at each of those heights.
  RoundProgress gives a sufficient timing bound for one buffered round
  with a common acceptable proposal and a responsive quorum. RoundOpportunity
  derives lock compatibility at a highest lock holder's turn, conditional
  on a quiet interval for three honest validators. RoundChange finds a
  suitable prefix when the number of precommit rounds is bounded.
  RoundProposal uses the scheduled proposer's checked evidence directly
  when it covers all active locks, even after arbitrary earlier changes.
  RoundEntry derives coverage and a deadline for the immediate successor
  of a silent turn from local timeout and certificate delivery bounds.
  RoundCatchup bounds finite paths to a common turn. RoundHeal derives
  common entry after two responders reopen together. RoundStair covers
  three different restart rounds, two authenticated jumps and one timeout.
  RoundShared uses one configured timeout and gather interval for all three.
  RoundBuffered follows a lone prevote through a timeout, an authenticated
  jump and a decision under the residual deadlines after timer renewal.
  HeightIsolation shows why that earlier vote and a delayed peer frame
  cannot supply support or a second catch-up sender at the next height.
  RoundRejoin derives the first jump and the same first prevote journal
  after reopening an idle signer under its original committed guard.
  RoundJournal derives replay and evidence retention from the compact
  signer model, including reservations interrupted before release. Heyting gate
  evaluation and proof-of-value admissibility do not constitute a quorum.
-/
