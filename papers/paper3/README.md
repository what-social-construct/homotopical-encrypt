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

For any eight-site repetition code over a field of order at least 155,
the worst numbers of bad challenges from zero through eight errors are
**1, 2, 3, 4, 6, 10, 28, 28, 28**. At five errors the bound of ten
is attained already for field order at least 13. Three bad anchors
therefore leave at most seven additional challenges on any line, with
equality on an explicit line. Comparing the sequence with the 128-bit
integer budget decides every radius over every field admitting the eight
sites. Fields smaller than 155 have budget zero.
[Eight-site spectrum](../../lean/Proximity/MCA/EightPointSpectrum.lean)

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

On a fixed line, interpolation on each support complement gives at most
one candidate bad challenge. Removing the three anchors and counting
distinct surviving values gives the degree-zero Čech dimension. Extending
the field preserves the marks of that fixed line.
[Interpolation pivots and field extension](../../lean/Proximity/MCA/PivotHitCover.lean)

For the worst count across **all** lines, intersect the linear conditions
on the two syndromes contributed by marked supports. A scalar survives
on an intersection when one allowed support contains every folded syndrome
there and excludes at least one direction. One received pair realizes
all surviving scalars simultaneously. Taking the maximum gives the exact
count over the challenge field. At radius $r$ and syndrome dimension $R>0$
at most $\min(2R-1,2r+1)$ conditions per intersection suffice. At four
errors on a $[16,8]$ code this gives nine conditions, or six when three
chosen anchors span the syndrome space. The enumeration can be exponential.
[Uniform rank test](../../lean/Proximity/MCA/SupportFlatCover.lean) · [Anchor bounds](../../lean/Proximity/MCA/AnchorRankCompression.lean)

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
are `[0,3/8)` and `[0,1/4)`. For lists, Section 5 bounds every list at five
errors by six and constructs a list of at least thirty at six errors.
For pair MCA, squaring the sites pulls a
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

An alternating sum of intersection ranks counts the width-`m` syndrome
tuples that realize a chosen family of exact supports. Positivity detects
lists exceeding a given budget at any finite field size. For the 128-bit
target this determines every count on each prescribed domain. Below length
`2^127` a simpler deletion test suffices. The manuscript
proves a shortened rank enumeration and the half-rate subgroup crossing
at budget two. [Support ranks](../../lean/Proximity/Capacity/SupportRank.lean)

On any multiplicative coset, at exactly $n-k-1$ errors, the worst
list at every positive width has size at least $A=\binom n{k+1}/n$
and strictly less than $2A$, for $1\le k\le n-2$. The lower bound
groups agreement sets by their product. At $k+s$ agreements, also fixing
the first $s-1$ nonleading locator coefficients gives a two-sided factor
strictly below $2^s s!h^{s-1}$ for $1\le s\le(n-k)/2$, where $h$ is
the subgroup index in the multiplicative group of the normalized domain
field. At length 128 and dimension 32 over $\mathbb F_{257^{27}}$, the
last safe and first unsafe counts are 93 and 94 at every positive width.
[General estimate](../../lean/Proximity/Capacity/LocatorPrefix.lean) ·
[128-site threshold](../../lean/Proximity/Capacity/QuarterRateCoset.lean)

On the fixed sixteen sites $\mathbb F_{17}^{\times}$ at dimension eight,
the first unsafe list counts over $\mathbb F_{17^e}$ are zero for
$1\le e\le31$, then six, seven and eight at $e=32,33,34$, and nine for
every $e\ge35$. The result holds at every positive interleaving width.
[All extension degrees](../../lean/Proximity/Capacity/SixteenHalfList.lean)

For any prescribed RS domain with $1\le k<n$ and $q\le2^{256}$, all
radii meet the full-field 128-bit pair-MCA target exactly when
$\binom n{k+1}\le\lfloor q/2^{128}\rfloor$. When this inequality fails,
a received pair already exceeds the budget at $n-k-1$ errors.
On any sixteen sites over $\mathbb F_{17^{34}}$ at dimension eight,
the first unsafe count is seven for MCA and eight for lists.
[Certificate budget](../../lean/Proximity/MCA/CertificateBudget.lean) · [Sixteen-site MCA cutoff](../../lean/Proximity/MCA/CertificateSixteen.lean)

On the fixed sites $\mathbb F_{17}^{\times}$ at half rate, the first unsafe
pair-MCA counts are zero for $1\le e\le31$, four at $e=32$, six at $e=33$
and seven at $e=34$. Every radius is safe for $e\ge35$. Counting exact
supports in the quotient by the rational syndrome span bounds every received
line by 96 bad challenges at five errors over every odd-degree extension of
the site field. At degree 33 the budget is 118. Lean proves the upper bound
of 69 bad challenges at four errors and constructs a line
with at least 472 at six errors. The real safe interval at degree 33 is
$[0,6/16)$.
[Manuscript](main.pdf) · [Sharp fixed-triple bound](../../lean/Proximity/MCA/FiveErrorAnchor.lean) · [Triple packing](../../lean/Proximity/MCA/FiveErrorOverlap.lean) · [Lean bounds at four and six errors](../../lean/Proximity/MCA/SixteenExtensionBudget.lean)

The separate scalar list census tabulates exact base-field multiplicities
at five errors. [Reproducible enumeration](checks/sixteen_five_error_census.cpp)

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
completeness and sharpness. Appendix B gives the Zariski closure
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

## Submission scope and close reading

Paper 3 can be read and submitted before Paper 2 is finished. The coding
entry proves statements about arbitrary received words on a specified RS
code. The application entry uses the existing cochain layout, modular
coboundary and decoder definitions. Paper 2’s sampled verifier then uses
the coding bound for a pair fixed before a fresh uniform challenge.
[Paper 1](../paper1/main.pdf) · [Paper 2 working manuscript](../paper2/construction.pdf) · [Sampled verifier](../../lean/Protocol/Transfer/Certificates/SampledMCA.lean)

| Close-reading question | Where to check | Evidence |
|---|---|---|
| What can a pair certify before sampling a challenge? | §4, polynomial agreement | The best certified count equals the true error count through half the minimum distance. The completeness and sharpness proofs are in the canonical Lean development. |
| Which list statements hold for each prescribed code? | §5, universal capacity-grid equality and support-rank threshold test | The coding entry includes the exact list size at `n-k` errors. Lean proves the tuple-count criterion at any length and the shorter deletion test for `n < 2^127`. The manuscript proves the shortened enumeration. |
| How does the cover give the worst MCA count? | §6.9, marked support intersections | Each surviving scalar occurs on a common received line. Theorem 6.10 evaluates every 128-bit budget on the eight-site repetition code. |
| Where do the two concrete thresholds diverge? | §§5–6, sixteen-site example | On the half-rate subgroup over $\mathbb F_{17^{32}}$, the list crossing is $(5,6)$ and the pair-MCA crossing is $(3,4)$. Lean proves both. The public coding entry selects the MCA crossing. |
| What transfers to the cochain? | §7, Proposition 7.4 and §7.5 | The application entry checks the modular distances and the 4,096-site payload. A separate Lean proof gives the full Hodge residual bound with zero exact components, preserved error support, fewer than half the minimum distance in error sites and a sitewise energy bound. |

The two Palomar configurations select 56 coding declarations and 22
application declarations for this manuscript. Appendix A.4 lists proof
status result by result. Appendix C gives the extension-field list
calculations, the four-fiber witness for budget two, and the arithmetic
for the length-128 subfield example. The marked-support rank criterion
determines the pair-MCA threshold on every prescribed domain. General
closed-form evaluations at intermediate budgets remain open. [Coding selection](../../lean/Palomar/PaperThree/README.md) · [Application selection](../../lean/Palomar/PaperThree/Application/README.md) · [Proof ledger](SEMANTIC_PARITY.md)

For ePrint, one manuscript PDF covers both entries. A public proof commit
can accompany the first version, and a later revision can cite the
registered entries. The prize organizers separately require public posting
and acceptance at a field-appropriate conference or journal.
[ePrint policy](https://eprint.iacr.org/operations.html) · [Prize submission guidelines](https://proximityprize.org/)
