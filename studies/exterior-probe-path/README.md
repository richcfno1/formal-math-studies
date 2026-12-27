# How optimal extrapolation probes move with the divided-difference bound

**Proved in Lean.** A laboratory has $N$ possible measurement sites on a line, each with its own error bound. It can afford $d$ observations. Which sites best predict a value beyond the right edge? How many times can the answer change as we weaken a smoothness assumption?

Let $0\le d\le N$. Bound the absolute $d$-th divided differences of the unknown function by $A\ge0$. Reports at site $a$ have absolute error at most $h(a)\ge0$. For any increasing design $x_0<\cdots<x_{d-1}$ and any rightward target $z$, set

$$
R_x(A,z)= A\prod_i(z-x_i)+\sum_i h(x_i)|L_i^x(z)|,
$$

where $L_i^x$ are its Lagrange cardinal polynomials.

* The exact minimax absolute error is $\min_x R_x(A,z)$, even with adaptive deterministic queries. Lagrange prediction on any minimizing design attains it **simultaneously at all rightward targets**.
* At each $A$ all minimizing designs share one alternating polynomial. Coordinatewise minima and maxima, and any strictly increasing rankwise mixture of two optimizers, are optimal.
* Increasing $A$ strictly moves the set of choices in a weak order. Every earlier optimizer is coordinatewise at most every later one. Individual sites can remain fixed.
* There are at most **$d(N-d)+1$ distinct designs that are uniquely optimal** at some nonnegative budget. On every grid, some strictly positive error bars attain that count. The bound counts designs, excluding those which only participate in ties.

For $D=\{0,1,2\}$, $d=2$, $h=(1,4,100)$ and $z=3$, the candidate errors are $6A+14$, $3A+301/2$, and $2A+204$. The optimal pair changes from $(0,1)$ to $(0,2)$ to $(1,2)$ at $91/2$ and $107/2$. The two switch budgets stay the same when the target moves.

## Proof map

All names are in namespace `Exterior`. See the [technical note](writeup/main.md) and [audit](lean/Audit.lean).

| File | Selected results |
| --- | --- |
| [Contact](lean/Contact.lean) | `contact_radius`, `contact_change` give the extremal polynomial and an exact change of nodes |
| [Exchange](lean/Exchange.lean) | `gap`, `bounded_from`, `unique_contact`, `universal` establish the certificate and target independence |
| [Path](lean/Path.lean) | `rank_mix`, `tie_lattice`, `design_path` describe ties and motion |
| [Levels](lean/Levels.lean) | `count_cap`, `top_design` bound strict winners by rank sums |
| [Tail](lean/Tail.lean) | `window_jump`, `fill_window` force every missing intermediate level |
| [Sharpness](lean/Sharpness.lean) | `extend_rich`, `sharp_path` realize a strict winner at every level |
| [Main](lean/Main.lean) | `tree_uses`, `adaptive_lower`, `simultaneous`, `concrete` connect recovery and the design problem |

## Context and limits

The path problem is posed here. The polynomial endpoint is related to the weighted alternation theorem and same-gap normalization of [Christiansen, Simon and Zinchenko, Theorem 2.1 and Corollary 2.2](https://arxiv.org/pdf/2502.11424#page=5). The new target allows a variable divided-difference bound, selects a limited set of probes and tracks all ties. The literature check found no matching sharp count. Priority remains unverified. These are technical notes for open-source code without peer review.

The domain is real and ordered. Readings at a site use a fixed stored report. Errors can correlate arbitrarily. Randomized guarantees, interpolation inside the grid and continuum design spaces are outside the result. Empty designs have prediction zero, and order-zero smoothness is a uniform bound. All numerical checks are independent of the Lean proof.

## Reproduction

From the repository root, with the pinned Lean and Mathlib available, run

```sh
python -B studies/exterior-probe-path/scripts/check.py
python -B tools/verify_study.py studies/exterior-probe-path
python -B tools/validate_repo.py --strict-clean
```
