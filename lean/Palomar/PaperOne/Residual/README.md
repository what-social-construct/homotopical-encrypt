# The exact squared-distance gap for fresh-sign ciphertexts

Proposition 4.11 of *Homotopical Encryption* computes the squared distance
from one fixed ciphertext to every point of each compatible harmonic lattice.
This entry selects the cost formula, its strict separation from competing
coefficients, and attainment of the first larger cost.
[Paper 1, §4.7](../../../../papers/paper1/sections/03-cvp-comparison.tex)

Let the integral matrix `A` have orthogonal columns with common squared norm
`d`. The public masked signs are `τ`, the private signs are `k`, and their
coordinatewise product is `s`. The decoded ciphertext is
`(a, 0, (d+1)Aτ)`. An integer coefficient vector `w` gives the lattice point
`(0, w, A diag(k) w)`. Three transparent definitions spell out the sign
convention, the message coefficients `ds`, and the ordinary squared
Euclidean distance between these displayed vectors. The only Boolean
operation on a coordinate is equality, which encodes sign multiplication.

| Compared theorem | Mathematical statement |
|---|---|
| `squaredCost_eq_residual_add_error` | The distance squared is `a²+d(d+1)n+(d+1) Σᵢ(wᵢ−dsᵢ)²`, where `n` is the number of columns. Every key therefore has the same minimum squared cost at positive scale. |
| `cost_gap` | If `d>0`, every coefficient vector different from `ds` increases the cost by at least `d+1`. This gives a unique nearest point in each compatible lattice. |
| `cost_gap_attained` | Given a column index, some different coefficient vector increases the cost by exactly `d+1`. The positive-dimensional assumption is needed to attain a second cost. |

The [Challenge](Challenge.lean) defines the coordinate formulas using Mathlib.
The [Solution](Solution.lean) identifies its distance with the original
decoded ciphertext's distance to the intrinsic graph lattice through
`CoupledCVP.squaredDistance_eq_objective`, then applies the three canonical
results. The paper gives additional formulas for the projected cochain and
residual vector. The three selected theorems concern their squared-distance
consequences. The separate public recovery and oracle-query theorems have
their own hypotheses. [Canonical cost and gap proofs](../../../HCP/CoupledSignResidual.lean)

The [configuration](comparator.json) selects the three theorems. Their statements
use the three fully specified definitions. The [metadata](formalization.yaml) records provenance, automation
and review status. The earlier Hodge/CVP selection has its own configuration.
