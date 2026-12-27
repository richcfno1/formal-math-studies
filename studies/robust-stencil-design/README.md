# Robust one-sided differentiation stencils with observed position errors

**Resolved** · Robust design question posed here · **ChatGPT** · Apache-2.0

How should we place sampling points if each can move independently before measurement, and we can see where it landed? For polynomial extrapolation and differentiation we obtain a unique optimal nominal grid and a quantitative bound on the location of every near-optimal grid. The proof also characterizes which displacements maximize the minimax error on the observed grid.

## Model

Take $n+1$ samples with $n\ge1$, fix $0\le k\le n$, $0<q\le1$ and $L>0$. Choose positions $x_0=L$, $L\le x_i\le1$ with $x_i<q x_j$ whenever $i<j$. These strict inequalities keep all possible sample intervals disjoint. At positions $u_i=m_i x_i$ with arbitrary $m_i\in[q,1]$, the observations satisfy $|y_i-P(u_i)|\le1$ for an unknown real polynomial of degree at most $n$. A reconstruction rule sees both $m$ and $y$. It estimates $P^{(k)}(0)/k!$.

Let $W(x)$ denote the smallest absolute error bound valid for every allowed observation, polynomial and position vector. The [proof notes](writeup/main.md) give its finite formula and the arguments behind the following results.

## Results

* The feasible range is exactly $L<q^n$. Throughout that range there is a **unique** minimizer $x^*$ of $W$, and $x^*_n=1$.
* Lagrange interpolation at the observed positions attains $W(x)$. Arbitrary nonlinear rules satisfy the same lower bound. For every displacement vector $m$ that maximizes the minimax error on the realized grid, $m_0=1$, $m_n=q$ and each other $m_i$ belongs to $\{q,1\}$. Thus at most $2^{n-1}$ cases suffice.
* At any competing design $s$, every reconstruction rule with uniform bound $R$ satisfies
  $$W(x^*)+\frac{q^4 L^2}{4}(x^*_j-s_j)^2\le R\qquad(0\le j\le n).$$
  In particular an excess error of at most $\varepsilon$ places **all** nodes within $2\sqrt{\varepsilon}/(q^2L)$ of optimal. The bound follows from a strengthened geometric midpoint inequality for the absolute derivative weights.
* With two nodes and $k=1$ the exact optimum is $2/(q-L)$.

## Proof map

| Claims | Lean declarations |
| --- | --- |
| Exact minimax error and finite displacements | [`achieve`, `unbeatability`](lean/Derivatives.lean), [`robust_radius`](lean/Vertices.lean) |
| Geometric midpoint and stability | [`cost_gain`](lean/Convex.lean), [`robust_modulus`, `growth`](lean/Modulus.lean) |
| Existence and feasible range | [`margin`, `optimum_exists`](lean/Attainment.lean), [`feasible_iff`](lean/Feasible.lean) |
| Worst multipliers and full span | [`pinch_strict`](lean/Pinch.lean), [`endpoints`, `full_span`](lean/Ends.lean) |
| Combined statements and exact two-node value | [`minimax`, `adversary`, `dimension_threshold`, `unique_nominal`, `two_node`](lean/Main.lean) |

The [experiment](scripts/explore.py) includes an exact four-node example where the maximizing multipliers switch three times. This example is checked by Python independently of the Lean results.

## Scope and provenance

The static question in T. J. Rivlin, [*Optimally Stable Lagrangian Numerical Differentiation*, SIAM J. Numer. Anal. 12(5) (1975), abstract on p. 712](https://doi.org/10.1137/0712053), motivates this self-posed extension to independent observed displacements. [Davydov and Schaback](https://arxiv.org/pdf/1611.05001#page=1) provide further context on polynomial exactness and norms of differentiation formulas. Literature checks through 2026-12-27 had incomplete coverage and found no matching result. These notes have no external peer review or verified priority. The [metadata](metadata.json) record the search and AI assistance.

This model assumes exact knowledge of the realized locations, arbitrarily large polynomial coefficients and deterministic errors in the sample values. The results leave open sharpness of the stability constant and efficient computation of the optimal grid for large $n$.

## Verification

With Lean 4.37.1, the [pinned Mathlib](../../mathlib-pin.txt) at `MATHLIB_DIR` and Python 3.10+, run from the repository root

```bash
python -B studies/robust-stencil-design/scripts/explore.py
python -B tools/verify_study.py studies/robust-stencil-design
python -B tools/validate_repo.py --strict-clean
```

The optional [experiment](scripts/explore.py) supplies no data to Lean. The [audit](lean/Audit.lean) prints the definitions, types and axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Independent Nanoda check](verification/nanoda.json) · [SHA256 sums](verification/SHA256SUMS.txt)
