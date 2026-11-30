# Homotopical Encryption

This Paper 1 entry selects 16 theorems across the four numbered manuscript
sections. The private projection, the ciphertext-only counting experiment and
the committed byte-oracle experiment each have a different input. The
[Challenge](Challenge.lean) defines those inputs independently using Mathlib.
The [Solution](Solution.lean) connects the coordinate models and encodings to
the canonical development. [Manuscript](../../../../papers/paper1/main.pdf)

## Section crosswalk

| Manuscript section | Compared theorems | What the reviewer can check |
|---|---|---|
| §1. Primitives | `uniqueHodgeDecomposition` | For real finite matrices with consecutive differentials composing to zero, every cochain has a unique pairwise orthogonal harmonic, exact and coexact decomposition. [Hodge decomposition](../../../Hardness.lean) |
| §2. The Harmonic Cochain Problem, with the construction in §3 | `samePublicHomotopyClass`, `publicObservationHasDistinctOperativeTargets` | At fixed dimensions the explicit coupled cochain complexes are isomorphic and have the same set of degrees with nonzero cohomology. A rank-one example gives two genuine encryptions of coefficients +1 and −1 with the same public class and observed cochain. Their operative harmonic projections differ. [Public class and operative projection](../../../HCP/CoupledSemantics.lean) |
| §3. Private recovery | `privateProjectionRecoversMessage` | For every integral coupling B and every opening, the projection for B sends the native ciphertext (a, z−Bᵀu, Bz+u) to the harmonic graph point (0, z, Bz). Its information coordinates recover the original z. [Coupled geometry](../../../HCP/CoupledGeometry.lean) |
| §§3–4. Fresh-sign ciphertexts | `ciphertext_fiber`, `key_message_ciphertext_partition`, `compatible_lattices_card` | At fixed public parameters, $2^n$ keys × $2^n$ messages give $2^n$ distinct emitted byte strings × $2^n$ pairs per string. In each fiber every key determines exactly one message and a distinct embedded lattice. [Native ciphertext fibers](../../../HCP/CoupledRecoverySeparation.lean) |
| §4. Private and public CVP recovery | `one_cvp_query_recovers`, `exact_recovery_comparison`, `sharp_disclosure_probability` | One answer on the generating basis recovers every sign. At the same ciphertext, even the complete table of answers for all candidate bases leaves optimal public recovery at $2^{-n}$. For a deterministic key disclosure with M realized values, the optimal coefficient-recovery probability is exactly $M/2^n$. Both optima include a bound for every decoder and an attaining decoder. [Finite recovery](../../../HCP/FiniteRecovery/Native.lean) |
| §4. Squared distances | `squaredCost_eq_residual_add_error`, `cost_gap`, `cost_gap_attained` | All compatible lattices have minimum squared distance $a^2+d(d+1)n$. Changing the minimizing integer coefficients increases the cost by at least $d+1$. With at least one column the next cost is attained. [Original residual proofs](../../../HCP/CoupledSignResidual.lean) |
| §4. Unrestricted parity targets | `subsetSum_iff_parityTarget` | The weight row followed by identity rows converts a subset-sum instance into a graph-lattice squared-distance decision with threshold n. The manuscript's class-level Lean result additionally assumes source hardness and polynomial-time machines for its bit-string reduction and verifier. [Reduction](../../../HCP/CoupledCVPDecision.lean) and [class-level theorem](../../../HCP/CoupledCVPComplexity.lean) |
| §3. One-use committed experiment and §4 recovery comparison | `shared_table_recovery_le`, `canonical_recovery_le` | The decoder sees the V2 instance and the actual ciphertext bytes. With independent uniform key, message and private 32-byte nonce, a bounded adaptive decoder recovers the full message with probability at most $2^{-n}+(Q+2)/256^{32}$. The two additional queries hash the credential and the full ciphertext. [Native oracle program](../../../Protocol/Transfer/PathSignature/NativeCommittedRandomOracle.lean) |

The fresh-sign counting and recovery comparisons fix the public matrix with
$A^\mathsf{T}A=dI$, positive scale $d$ and the opening coordinate $a$.
The uniform prior on key–message pairs leaves all keys equally likely at
each ciphertext. The public class is common to the family. The CVP solver
in the comparison is fixed and the public answer table contains one answer
per labeled candidate basis. The generating index is supplied only to the
private decoder.

The committed experiment samples an independent digest at each possible
opening and each address the honest constructor or bounded adaptive byte-query
tree can reach. Repeated queries to an address read that same table entry.
The theorem holds for every fixed strategy, including one chosen using an
independently fixed CVP solver. The canonical VCVio development expresses
the game with an initially empty shared oracle cache and internal random
draws. Its recovery comparison yields a lower bound of
$(1-2^{-n})2^{256}-2$ on the byte-query budget for certain recovery.
The Solution builds this companion corollary alongside the sixteen compared
statements. [Native certainty bound](NativeOracle.lean)

## Reproduce the comparison

From `lean/` using the repository's pinned toolchain, run

```sh
lake build Palomar.PaperOne.Mechanism.Challenge Palomar.PaperOne.Mechanism.Solution
lake comparator --config Palomar/PaperOne/Mechanism/comparator.json
```

The [configuration](comparator.json) selects the sixteen named theorem
statements. The [metadata](formalization.yaml) identifies the ten main results,
their source revision and their formal scope. For the protected Linux
preflight, select `mechanism` in the Paper 1 Palomar workflow.
