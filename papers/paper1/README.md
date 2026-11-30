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
one-time mask and provides no authentication. Two ciphertexts under
the same key reveal their plaintext XOR, and one known plaintext recovers
that key and the other plaintext. [Checked decoder](../../lean/Protocol/Transfer/PathSignature/NativeSignSampler/CheckedRecovery.lean) · [Reuse theorems](../../lean/Protocol/Transfer/PathSignature/NativeSignSampler/Reuse.lean)

For the bounded mechanism, the rank-one arithmetic equations and binary range
gates give an explicit field assignment for every valid integer sample. Over
a prime field satisfying the modulus bounds, a satisfying field assignment has
a unique bounded integer lift of its native arithmetic wires that obeys the
original ciphertext equations. Paper 2 builds on this refinement in its proof
relation.
[Lean range refinement](../../lean/Protocol/Transfer/PathSignature/NativeCircuitRanges.lean)

In the positive-scale fresh-sign family, an ideal solver for the closest
vector problem (CVP), given the generating lattice basis and ciphertext,
returns the encoded harmonic cochain as the unique closest point. Reading
the signs of its information coordinates recovers every message bit.

Fix the public parameters. The $2^n$ keys and $2^n$ messages give $2^n$
ciphertexts with $2^n$ pairs each, one ciphertext for each sign mask $\tau$. For a given
ciphertext, each of the $2^n$ sign keys $k$ determines one compatible
message $s=k\odot\tau$ by coordinatewise multiplication. Each of the
$2^n$ compatible lattices has one closest point. These points are distinct
and equidistant from the ciphertext. Under independent uniform keys and
messages, they are equally likely given the ciphertext and public class.
Even given the full list of closest points, the best public decoder succeeds with
probability $2^{-n}$. Supplying the generating basis raises this to $1$,
an exact $2^n$-fold gain in recovery success.
[Ciphertext recovery probability](../../lean/Protocol/Transfer/PathSignature/NativeSignPrivacy.lean) · [CVP comparison](../../lean/HCP/CoupledRecoverySeparation.lean)

The one-use experiment also releases the versioned instance containing the
operator commitment. Its uniform 256-bit nonce stays private. The public
decoder can call the same CVP solver, fixed independently of the challenge
and the shared byte random oracle. The oracle starts with an empty cache.
With at most $Q$ adaptive byte-oracle queries after release, the decoder's
probability of recovering the uniform message is at most $2^{-n}+(Q+2)2^{-256}$.
At positive scale the same bound applies to an extractor that may report
failure and succeeds when it returns all original coefficients. For a pair
of messages fixed in advance, the probability of guessing which was encrypted
is at most $1/2+(Q+2)2^{-256}$.
[One-use recovery theorem](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle.lean) · [Chosen-message theorem](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRandomOracle/Indistinguishability.lean)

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

The current Palomar configuration selects results from all four numbered
sections, including the public homotopy class, private projection,
ciphertext fibers and closest-vector comparison. The crosswalk specifies
which recovery experiments each statement covers.
[Paper 1 mechanism entry](../../lean/Palomar/PaperOne/Mechanism/README.md)

Proposition 4.11 also has a focused three-theorem configuration for its
squared-distance identity, coefficient gap and attainment.
[Fresh-sign residual entry](../../lean/Palomar/PaperOne/Residual/README.md)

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
