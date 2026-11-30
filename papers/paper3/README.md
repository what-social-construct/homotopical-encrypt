# Paper 3: Capacity-Radius Proximity

*Capacity-Radius Proximity for Smooth-Domain Reed–Solomon Codes* has its
manuscript in [main.pdf](main.pdf) and source in [main.tex](main.tex).

Sections 3–7 follow one committed cochain through the projection, a
polynomial agreement certificate, its decoding list, and a scalar MCA
test. In the canonical example both columns evaluate the same monomial.
The certificate gives exactly 3,072 errors among 4,096 sites. At that
radius the list contains one codeword pair per 1,024-site subset, while
only the scalar challenge −1 is bad.

The universal coding results give the exact interleaved RS worst-list size
`choose(n,k)` at count radius `n-k`, the next-shell lower bound and fractional
phase split, and a uniform same-set pair-MCA certificate bound. The explicit
smooth family constructs its field and subgroup domain for every parameter.
The boundary prime `2^128+192513` has exact 128-bit transitions for both
problems. The list count goes from safe at `1536` to unsafe at `1537` at
every positive interleaving width, with real safe interval `[0,1537/4096)`.
The MCA count goes from safe at `0` to unsafe at `1`, with real safe interval
`[0,1/4096)`. [Boundary list proof](../../lean/Proximity/Capacity/BoundaryList.lean)

Agreement packing pins the list transitions on Jo's four length-64 codes.
The same-domain list/MCA table appears in Section 5. A length-128 code over
`F_(641^26)` has list counts `62,63` and pair-MCA counts `61,62`, using a
subfield prefix class and a separating pole for the first unsafe counts.
Lean proves both sides of the length-128 MCA crossing and its real safe
interval `[0,62/128)`.
[Agreement packing](../../lean/Proximity/Capacity/AgreementPacking.lean) ·
[Jo's domains and list thresholds](../../lean/Proximity/Capacity/JoThresholds.lean) ·
[Subfield MCA crossing](../../lean/Proximity/MCA/SubfieldThreshold.lean)

The small-radius overlap theorem gives `B_C(r)=r+1` when `3r≤n−k`
for a proper RS code. It bounds the count using two scalar witnesses with
sufficient common agreement. A coordinate-cancellation line attains the
bound. [Sparse pencil](../../lean/Proximity/MCA/SparsePencil.lean)

At `3r=n-k+1`, four or more disjoint size-`r` supports meet one syndrome
pencil exactly when their monic locators are collinear. For the length-16
half-rate subgroup, the worst count at radius three is five in
characteristic `17` and four over extensions of `F_3617`. Lean proves
the `2^-128` crossing `(3,4)` over `F_(3617^11)`, including the passage
from arbitrary witness supports to the normalized coefficient census.
Section 6 gives the two-way locator criterion.
[Exact length-16 threshold](../../lean/Proximity/MCA/Syndrome/Sixteen/ExactThreshold.lean)

On the shell `3r=n−k+2` with `r≥3`, write `R=n−k` and `q=|F|`. Lean
proves an MCA error bound at radius `r/n` of `U(n,R)/q`, where
`U(n,R)=max((R+5)/3, floor(6n/(2R+1)))`. If
`18n<(2R+1)(R+8)` and `2^128(r+1)≤q<2^128(r+2)`, the grid crossing
is `(r,r+1)` and the real safe interval is `[0,(r+1)/n)`.
Among the four benchmark rates at power-of-two lengths, the shell
applies at half rate for `n=2^u` with odd `u≥5`, and at eighth rate
with odd `u≥3`. Both satisfy the packing inequality.
[Triple-union threshold](../../lean/Proximity/MCA/TripleUnionThreshold.lean)

Lean certifies crossings `(3,4)` for the length-8 eighth-rate code over
`F_(3617^11)` and `(6,7)` for the length-32 half-rate code over
`F_(8737^10)`.
[Length 8](../../lean/Proximity/MCA/LengthEight.lean), [length 32](../../lean/Proximity/MCA/LengthThirtyTwo.lean)

For every prescribed eight-site, dimension-one RS code, the worst number of
bad challenges is four at count radius three and six at count radius four.
At radius five a received line has at least seven bad challenges over every
admissible field and at least nine when the field has at least 15 elements.
At the 128-bit target this gives the grid crossing `(3,4)` for integer
budgets four or five and `(4,5)` for budgets six through eight. The
order-eight subgroups over `F_(641^14)` and `F_(17^32)` realize budgets
five and six, with respective real safe intervals `[0,1/2)` and `[0,5/8)`.
[Eight-site thresholds](../../lean/Proximity/MCA/EightPointThresholds.lean)

With residual $d=3r-(n-k)-1$, the weighted locator test compares two
triple relations modulo the private-site locator. Full column rank
rejects a prescribed support quadruple. The manuscript derives the
generic range $n-k+1\le3r,\ 5r\le2(n-k)$. The affine support charts
give an exact unit-ideal criterion over the challenge field after
adjoining the field equations.
[Weighted locator rank](../../lean/Proximity/MCA/WeightedLocatorRank.lean) ·
[Rational chart](../../lean/Proximity/MCA/RationalSupportChart.lean)

On the length-16 half-rate code over $\mathbb F_{17}$, two overlapping
support patterns share the same pair and triple union counts. A
quadratic field-equation certificate excludes one, and an affine line
witnesses all four hits for the other.
[Length-16 overlap example](../../lean/Proximity/MCA/LengthSixteenOverlap.lean)

The first pattern occurs over $\mathbb F_{17^m}$ exactly when $m$ is
even. For a finite witness chart with a supplied residue-field
decomposition, the number of points over an extension is the sum of
the residue degrees dividing the extension degree.
[Overlap tower](../../lean/Proximity/MCA/LengthSixteenOverlapTower.lean) ·
[Finite chart residues](../../lean/Proximity/MCA/FiniteChartResidues.lean)

The three-anchor cover reduces the budget test to four-support charts.
Over a fixed anchor plane, compatible degree-zero Čech sections
count the distinct additional hits across the overlapping patches.
Lean proves the affine budget criterion and bounds this dimension by the
number of fourth supports surviving the weighted locator rank tests.
[Anchored hit cover](../../lean/Proximity/MCA/AnchoredHitCover.lean) ·
[Domain rank bound](../../lean/Proximity/MCA/AnchoredHitPacking.lean)

The polynomial with one root per distinct residual challenge has degree
equal to the Čech dimension. A common polynomial of degree at most
`T−3` vanishing on every residual chart of the fixed line and three
anchors certifies the line's budget `T`, provided the polynomial is
nonzero. For a reduced fiber whose rational points parametrize exactly
these marks, a residue factor of degree `e` over the base contributes
`e/d` marks over the chosen degree-`d` anchor when `e` divides the
challenge extension degree. Section 6 gives the hypotheses for both tests.
[Image polynomial](../../lean/Proximity/MCA/AnchoredEliminant.lean) ·
[Relative residue count](../../lean/Proximity/MCA/AnchoredResidualDegrees.lean)

For the half-rate `[16,8]` code on the order-sixteen subgroup over
`F_(17^32)`, the 128-bit list threshold crosses from safe at five errors
to unsafe at six errors at every positive interleaving width. The pair-MCA
threshold crosses from three to four. The respective safe relative radii
are `[0,3/8)` and `[0,1/4)`. For lists, Section 6 excludes seven codewords
at five errors by counting pairwise agreements and constructs seven at six
errors by pulling back a scalar list. For pair MCA, squaring the sites pulls a
received line back from the `[8,4]` code. On this line the seven bad
challenges are exactly 0, 1, 2, 6, 11, 14, and 16. Fixing the first
three leaves a degree-four polynomial, exceeding the budget-six limit
of degree three. The pullback theorem applies to polynomial maps with
equally sized fibers and proportionally scaled degree bounds.
[Polynomial pullback](../../lean/Proximity/MCA/PolynomialPullback.lean) ·
[Exact residual polynomial](../../lean/Proximity/MCA/SevenHitEliminant.lean) ·
[Threshold](../../lean/Proximity/MCA/SixteenHalfBoundary.lean)

The residual packing bound also certifies the $2^{-128}$ crossings
$(5,6)$ for $[16,4]$ over $\mathbb F_{17^{32}}$ and $(6,7)$ for
$[16,1]$ over $\mathbb F_{8737^{10}}$.
[Residual thresholds](../../lean/Proximity/MCA/ResidualThresholds.lean)

The support-rank test determines the exact 128-bit list threshold for
each prescribed domain of length below `2^127`, at every positive width.
Lean proves the support criterion and budget specialization. The manuscript
proves a shortened rank enumeration and the half-rate subgroup crossing
at budget two. [Support ranks](../../lean/Proximity/Capacity/SupportRank.lean)

Section 6 also expresses bad challenges as distinct projective incidences
in syndrome space. Lean checks the syndrome and projective incidence
criteria and the exact four-point maximum over `F_5`. The manuscript
describes a finite-field Gröbner feasibility test and a point-counting
question for the family of lines with marked hits.
[Syndrome projectivization](../../lean/Proximity/MCA/Syndrome/Projective.lean) ·
[Four-point maximum](../../lean/Proximity/MCA/Syndrome/Five.lean)

For the eight-site, dimension-four code, a specified four-support matching is realized
exactly over the even-degree extensions of `F_17`. The 105-matchings
census gives reduced finite algebra `F_17^108 × F_(17^2)^28` and five smooth
conics. The manuscript computes
the full worst pair-MCA count `1, 2, 7, min(q,56), …` across the same tower.
Section 5 expresses worst extension-field list sizes using a subspace
lattice over the domain field.
[Base-field exclusion](../../lean/Proximity/MCA/Syndrome/Seventeen.lean) ·
[Extension hits](../../lean/Proximity/MCA/Syndrome/Seventeen/Descent.lean) ·
[Matching census](../../lean/Proximity/MCA/Syndrome/Seventeen/MatchingCensus.lean) ·
[List descent](../../lean/Proximity/Capacity/SubfieldListDescent.lean)

Section 4 constructs polynomial agreement certificates for the received pair
before the scalar challenge. Coefficient elimination finds the first feasible
response degree. If the true error count is `e` and `d_min = n-k+1`, the
worst-case certified count on nonzero evaluation domains is exactly
`min(e, d_min-e)`. The count is exact through half the minimum distance,
including equality. Lean checks degree feasibility, affine solution fibers,
completeness and sharpness. Section 8 gives the Zariski closure
construction and the conditional tensor-price bound as mathematical arguments.
[Polynomial agreement modules](../../lean/Proximity/Core/PolynomialAgreement.lean) ·
[Certificate notes](../../lean/Proximity/README.md#polynomial-agreement-certificates-and-tensor-prices)

Section 3 extracts a two-coordinate plane from the existing cochain payload.
Section 7 compares the distances on that payload and its extracted pair. In the declared systematic cellular profile,
modular validity is an integral coboundary plus coordinatewise modulus carry.
The independently defined native distances satisfy
`d_C≤d_P=D_RS≤2*d_C`; the canonical original payload has all three distances
`3/4`. Accepted real-exact anchors have zero native distance under the stated
interpretation and decoder equality. Paper 2 owns the cochain construction,
codec/layout, visibility and storage contracts; this paper proves the coding
and quantitative metric comparisons for that source.

The restricted Hodge comparison uses a native coupling matrix whose
harmonic graph reduces to the original systematic RS code. Two full
ciphertext columns with zero exact components and structured integer errors
have a unique nearest pair codeword when reduction preserves their error
support and the support count is below half the minimum distance. A
per-site squared error bound `M^2` then gives
`rho_H^2 ≤ M^2 n D_2` for the squared full residual. Applying MCA requires
its separate threshold inequality and the field and challenge assumptions
of Section 6.

Canonical proofs and selections:

- [ProximityCoding.lean](../../lean/ProximityCoding.lean) and the
  [generic coding modules](../../lean/Proximity/README.md) own the universal
  list, family, MCA, distance and calibration results.
- [CanonicalThreeLevel.lean](../../lean/Protocol/Storage/CanonicalThreeLevel.lean)
  and [CanonicalCalibration.lean](../../lean/Protocol/Storage/CanonicalCalibration.lean)
  connect the original payload and native metrics to the existing application
  interfaces.
- [HodgeRSCalibration.lean](../../lean/Protocol/Storage/HodgeRSCalibration.lean)
  contains the restricted native Hodge construction.
- The [Lean coding configuration](../../lean/Palomar/PaperThree/README.md) selects
  **56 targets (38 main, 18 support)**; the
  [Lean application configuration](../../lean/Palomar/PaperThree/Application/README.md)
  selects **22 targets (10 main, 12 support)**. Both verify parts of this
  paper.

The canonical cochain application uses `q=12289`, which has no unrestricted
128-bit pair-MCA budget. Its modular
metric bridge does not imply a capacity-scale Euclidean or full-HCP radius,
and arbitrary fixed nonzero scalar mixes can cancel a capacity-far pair.

The exact-component residual obstruction in §7.3 uses the canonical
[ObservationQuotient](../../lean/Sheaf/ObservationQuotient.lean) proof. It
requires an unrestricted Hodge-noise carrier, a nonzero coexact direction
and an extraction factoring through the exact component whose zero image
has target distance zero. The canonical systematic sheaf has `δ₁=0`, so
that nonzero-coexact premise is unavailable in this profile.

The Hodge comparison, exact-component obstruction, and full-frame projective
results are auxiliary to the **56/22** selections. Genuine exact-real frames
recover their subspaces and projectors. The shared chordal distance separates
their full shadows, whose equality agrees with the corresponding Mathlib
projective points. Finite-byte recovery and digest inversion require separate
constructions. The projection chain composes near-side maps, and source-far
transfer uses the separately proved calibration.

The [semantic parity register](SEMANTIC_PARITY.md) gives the complete object
dictionary, theorem correspondences and remaining mathematical extensions.
The [source ledger](../../docs/SOURCE_LEDGER.md) records the cited statements
and comparison boundaries, including the distinction between this
exponential-list large-field endpoint and small-list/full-length RS results.

## Before the first ePrint version

For the author’s close reading, start with the finite rank test in §5 and
the paired thresholds in Corollary 6.13. The rank test requires evaluating
intersections for the supplied code. In the corollary, Lean checks the
pair-MCA crossing. The list crossing uses the manuscript’s seven-word
argument. Then compare the abstract’s full Hodge residual bound with
Proposition 7.4, especially the zero exact components, support preservation,
error count and sitewise norm bound. [Theorem-by-theorem proof record](SEMANTIC_PARITY.md)

Run the Palomar preflight on the public proof commit while completing the
close reading. At ePrint submission, cite the registered entry if it is
public, or link the exact proof commit and describe the checks completed
there. A later revision can add the registry link. Palomar makes the review
public upon registration. ePrint screens submissions and retains earlier
versions. The Proximity Prize separately requires acceptance at a reputable
field-appropriate conference or journal. [Palomar review](https://palomar-registry.org/about) · [ePrint policy](https://eprint.iacr.org/operations.html) · [Prize guidelines](https://proximityprize.org/)
