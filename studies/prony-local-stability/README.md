# When a prescribed node has no best positive Prony fit

**Resolved for the model below.** Suppose a signal consists of $n$ distinct points in $(L,U)$ with positive masses, where $0\le L<U$. We observe its power moments of orders $0$ through $2n-1$. How small a change to the measurements allows a reconstruction with a point at a prescribed location $z$?

Even with exact real arithmetic, a nearest reconstruction may fail to exist. For example, start with unit masses at 1 and 3, require both points to lie in $(0,4)$ and measure error by the largest absolute change among the four observations $(2,4,10,28)$. Every $1<z<3$ is feasible at some finite cost. A smallest cost exists **exactly outside** $[9/5,19/7]$ within that gap. At $z=14/5$ it is $9/95$. These are Lean theorems in [Examples.lean](lean/Examples.lean).

## The test

Write the original positions and weights as $x_i,a_i$ and write $\ell_i$ for the degree $n-1$ cardinal polynomial with $\ell_i(x_j)=\delta_{ij}$. Allow measurement $k$ to move by at most $e t^k$, with $t>0$. For a target distinct from every $x_i$, form

$$
R(z)=(t+z)\sum_i\frac{\ell_i(-t)^2}{a_i(x_i-z)}.
$$

A best fit exists precisely when $R(z)<R(U)$ or $R(z)>R(L)$. Its cost is $1/|R(z)|$. The unique optimal observations are $m_k+(-t)^k/R(z)$. The theorem requires **no assumption that every perturbation at that cost is admissible**.

On each gap $(x_i,x_{i+1})$, the response increases strictly through every real value. The targets without a minimizer form a nondegenerate closed interval whose endpoints solve $R(z)=R(U)$ and $R(z)=R(L)$, in that order.

## Proof map

[Technical note](writeup/main.md) · [Lean entry point](lean/Main.lean) · [Exact declarations and axiom dependencies](verification/audit.txt)

| Modules | Selected results in `Prony` |
| --- | --- |
| `MomentDefs`, `SpectralPencil`, `Quadrature` | `quadrature` constructs the rule from two positive forms |
| `CardinalBasis`, `Envelope`, `Box` | `robust_test` and `two_corners` decide feasibility of entire boxes |
| `Comparison`, `Suffix` | `node_gap` and `Suffix.sandwich` give strict node and tail interlacing |
| `RangeRigidity`, `RangeContinuity`, `Detector`, `Extrema` | `node_interval`, `tail_interval` and `support_test` give exact coordinate ranges and a determinant test |
| `Radius`, `Secular`, `Target` | `exact_radius`, `target_test` and `nearest` handle geometric errors inside the robust regime |
| `Nearby`, `Contract`, `Optimal` | `best_iff_corner` treats arbitrary nonnegative widths, including exact measurements |
| `Attainment`, `ResponseFacts`, `Crossing`, `Reach`, `Gaps` | `attainment` and `gap_classification` give the global criterion and the failure intervals |
| `Sensitivity`, `Condition` | `node_derivative`, `condition_sharp` and `direction_path` relate the finite results to realizable perturbation directions |
| `Examples`, `Main` | `Example.window`, `best_unique` and `best_observations` |

The number of atoms is fixed and positive. Masses need not sum to one. The interval is open and the nodes are distinct. Allowing coalescence, zero masses or endpoint atoms changes the optimization problem. A center node already costs zero. At $t=0$ only the zeroth moment may vary. The algebraic test for attained optima includes this case, while the finite-cost assertion in every gap assumes $t>0$. The study does not compute the unattained infimum inside a failure interval.

## Context and verification

The starting point is the structured pencil of [Beckermann, Golub and Labahn (2007), equation (1) and Theorem 2.1](https://doi.org/10.1007/s00211-006-0054-x). We pose the global attainment question here. The [literature discussion](writeup/main.md#relation-to-earlier-results) identifies classical ingredients including nonlinear Chebyshev alternation. A search through 2026-12-26 did not locate the same response and gap classification. Priority is unverified. These are AI-assisted technical notes and have not been peer reviewed.

From the repository root, with the pinned Lean and Mathlib versions in [metadata.json](metadata.json), run

```sh
python -B tools/verify_study.py studies/prony-local-stability
python -B tools/validate_repo.py --strict-clean
python -B studies/prony-local-stability/scripts/check_boxes.py
python -B studies/prony-local-stability/scripts/fixed_node.py
```

The first command compiles all proof modules, checks [Audit.lean](lean/Audit.lean) and runs kernel replay. [Nanoda](verification/nanoda.json) also checked an export of all 152 named proof targets with the three permitted axioms. The last two commands run independent rational checks with Python's standard library. No proof imports their results.

For an exact rational query, `best` in [fixed_node.py](scripts/fixed_node.py) returns the cost and optimal moments, or `None` for nonattainment. It accepts strictly interior rational targets and positive scales. For example, from the `scripts` directory run

```python
from fractions import Fraction as Q
from fixed_node import best

center = ((1, 3), (1, 1), 0, 4, 1)
assert best(*center, Q(14, 5))[0] == Q(9, 95)
assert best(*center, Q(13, 5)) is None
```
