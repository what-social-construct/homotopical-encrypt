# Homotopical Encryption

*Homotopical Encryption: Hidden Hodge Operators and the Harmonic Cochain
Problem* develops the encryption mechanism and the mathematical problem it
creates. Read the [PDF](main.pdf) or [TeX source](main.tex).

The main body has four parts:

1. Cellular, semantic and Hodge primitives.
2. The Harmonic Cochain Problem and its public homotopy classes.
3. The coupled encryption construction, including the actual operators, entire
   intrinsic lattice, finite encoding and recovery, a prime-field representation
   of the bounded ciphertext equations, the fresh-sign encryption and
   decryption algorithms, exact reuse consequences, transport diagrams,
   private operator commitments and one-use random-oracle privacy.
4. CVP comparison, ending with a strict recovery separation on the
   fresh-sign family.

Each coupled presentation has a canonical private matrix and an integer
chart for its full intrinsic harmonic lattice. Direct byte recovery uses the
operative matrix. Transport between presentations preserves the real message
and opening coordinates of every cochain. The manuscript walks through both runnable byte
round trips, including recovery of the original Boolean message in the
fresh-sign profile. [Lean demo](../../lean/Protocol/Storage/CoupledRecovery/Demo.lean)

The checked fresh-sign decoder accepts exactly the canonical ciphertexts
generated at its declared public parameters. The ciphertext reveals the
one-time mask and provides no authentication. Every sign key decrypts a
valid ciphertext to its own compatible message. Two ciphertexts under
the same key reveal their plaintext XOR, and one known plaintext recovers
that key and the other plaintext. [Checked decoder](../../lean/Protocol/Transfer/PathSignature/NativeSignSampler/CheckedRecovery.lean) · [Reuse theorems](../../lean/Protocol/Transfer/PathSignature/NativeSignSampler/Reuse.lean)

For the bounded mechanism, the rank-one arithmetic equations and binary range
gates give an explicit field assignment for every valid integer sample. Over
a prime field satisfying the modulus bounds, a satisfying field assignment has
a unique bounded integer lift of its native arithmetic wires that obeys the
original ciphertext equations. Paper 2 builds on this refinement in its proof
relation.
[Lean range refinement](../../lean/Protocol/Transfer/PathSignature/NativeCircuitRanges.lean)

The one-use experiment releases the versioned instance and the ciphertext.
Full recovery of a uniform message has probability at most
`2^-n+(Q+2)/256^32`. At positive scale the same bound applies to an extractor
that may report failure and succeeds when it returns all original coefficients.
The shared byte oracle starts with an empty cache and allows `Q` adaptive
postrelease decoder queries. For every fixed pair of
messages in the same experiment, the challenge-bit success bound is
`1/2+(Q+2)/256^32`. [Chosen-message theorem](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle/Indistinguishability.lean)

For each fixed ciphertext mask there are exactly `2^n` compatible messages
and lattices in the positive-scale fresh-sign family. An ideal CVP solver
returns the closest point in whichever lattice is queried. For `n > 0`,
the full list of answers still admits different harmonic targets for the
same ciphertext and public class. Given the generating basis, a decoder
reads the message bits from the information-coordinate signs of its
candidate. In the one-use experiment the public decoder can call the same
solver, fixed before the byte oracle and the challenge are sampled. Only
byte-oracle queries count toward its recovery bound.
[Lean comparison](../../lean/HCP/CoupledRecoverySeparation.lean)

The basis-span lift preserves all closest vectors for arbitrary CVP targets.
The coupled lift gives a one-query reduction to nearest-point search on
the specified harmonic lattice for full-column-rank rational CVP inputs.
Deciding the squared-distance threshold for an integer parity target is
NP-complete when the integer coupling is part of the input.
Lean checks denominator clearing, the sufficient scale, the direct binary
SUBSET SUM instance equivalence and the fixed-width signed certificate.
The paper invokes classical SUBSET SUM hardness for NP-completeness. The
class-level Lean theorem names the remaining single-tape machine premises
for the binary reduction and the parsed verifier.
[Rational search and bit bounds](../../lean/HCP/CoupledCVPRationalWork.lean) · [Integer query encoder](../../lean/HCP/CoupledCVPWireLift.lean) · [Decision reduction](../../lean/HCP/CoupledCVPDecision.lean) · [Class-level theorem](../../lean/HCP/CoupledCVPComplexity.lean)

To check the complexity results with the pinned toolchain, run these targets from `lean/`.

```sh
lake build HCP.CoupledCVPRationalWork HCP.CoupledCVPWireLift HCP.CoupledCVPSubsetWork \
  HCP.CoupledCVPBitArithmetic HCP.CoupledCVPComplexity
```

The coupled CVP objective splits into the squared Hodge residual and the
graph Gram quadratic form in the coefficient error. For one fresh-sign
ciphertext, every compatible key gives the same minimum squared cost, and
the next larger cost is exactly `d+1` higher when `n>0`.
[Residual split](../../lean/HCP/CoupledCVPResidual.lean) · [Fresh-sign gap](../../lean/HCP/CoupledSignResidual.lean)

For a uniform finite family at one public observation, guessing a most frequent
operative target attains the optimal recovery rate even among decoders with
independent randomness. On the actual
fresh-sign ciphertext, disclosing `r` distinct sign bits raises it to
`2^r/2^n`. Appending the common minimum CVP cost leaves it unchanged.
[Typed bound](../../lean/HCP/FiniteRecovery/Typed.lean) · [Randomized optimum](../../lean/HCP/FiniteRecovery/Randomized.lean) · [Native disclosure](../../lean/HCP/FiniteRecovery/Native.lean)

In the nonce-bearing random-oracle experiment, a deterministic sign-key
disclosure with `m` possible values gives the upper bound
`m/2^n + (Q+2)/256^32`, including adaptive decoder queries.
[Oracle disclosure bound](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle/Disclosure.lean)

The different operative planes in that one public class form a graph chart
family. Their squared chordal distances are an explicit multiple of key
Hamming distance. [Projector geometry](../../lean/HCP/CoupledProjectorMetric.lean)

The appendix's current correspondence table maps these results to canonical
Lean declarations in this repository. Its historical Palomar section
preserves the six-group Hodge/CVP crosswalk from the submission. The source
pin and verification record describe that earlier 36-declaration selection.
[Historical Palomar entry](../../lean/Palomar/PaperOne/README.md)

[Paper 2](../paper2/README.md) consumes this construction in payload, storage,
certificate and transaction interfaces. [Paper 3](../paper3/README.md) owns
coding and proximity results. Mathematical proofs have one canonical home
here; protocol joins remain in their own manuscript. Lean module paths retain
their historical locations without duplicating definitions.

The [shared parity register](../../SEMANTIC-PARITY.md) records precise
ownership and remaining work. The [source ledger](../../docs/SOURCE_LEDGER.md)
indexes the literature and its corresponding bibliographies.

Build the manuscript from this directory with
`latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`.
Check the closing theorem from `lean/` with `lake build HCP.CoupledRecoverySeparation`.
Check the residual and gap with `lake build HCP.CoupledSignResidual`.
Check the disclosure results with `lake build HCP.FiniteRecovery.Typed HCP.FiniteRecovery.Randomized HCP.FiniteRecovery.Native`.
Check the sampled-oracle extension with
`lake build Protocol.Transfer.PathSignature.NativeCommittedRandomOracle.Disclosure`.
