# Sharp simultaneous conditioning of real Schur parameters

**Resolved** · Question formulated here · ChatGPT · Apache-2.0

A real positive definite Toeplitz matrix has entries $m_{|i-j|}$ and $m_0=1$. How far can its first $N$ reflection coefficients move if lag $k$ changes by at most $\varepsilon w_k$? Assume that for both inputs the coefficient at order $j$ has absolute value at most $R_j\in(0,1)$.

**One positive corner gives the sharp constants at every order.** Use the plus sign convention of [Kim and Reichel, equation (1.2)](https://www.math.kent.edu/~reichel/publications/sz.pdf#page=1). Start with $P_0=Q_0=1$ and form the polynomials at the caps

$$
P_{j+1}=zP_j+R_jQ_j,\qquad Q_{j+1}=Q_j+R_jzP_j.
$$

Write $P_{j,i}$ and $Q_{j,i}$ for coefficients of $z^i$. The smallest constant multiplying $\varepsilon$ at order $j<N$ is

$$
C_j(w)=\frac{\sum_{i=0}^{j+1}\sum_{l=0}^j P_{j+1,i}Q_{j,l}w_{|i-l|}}
{\prod_{h<j}(1-R_h^2)},\qquad w_0=0,\quad w_k\ge0.
$$

For instance, the first two constants are $w_1$ and $(w_2+2R_0(1+R_1)w_1)/(1-R_0^2)$. **The same pair of nearby admissible inputs approaches all the bounds at once.** Directions with some zero weights are allowed.

The [technical notes](writeup/main.md) derive the formula, the exact weighted output bound for an input energy budget and the infinite-order dichotomy. For unit tolerances on all positive lags, uniform stability across finite orders holds exactly when $\sum_j R_j<\infty$. Constant caps $r$ produce exponential growth with base $(1+r)/(1-r)$.

## Proof map

| Modules | Result |
| --- | --- |
| [Recursion](lean/Recursion.lean), [Rows](lean/Rows.lean), [Contrast](lean/Contrast.lean) | Orthogonality and a finite identity comparing two inputs |
| [Energy](lean/Energy.lean), [Inverse](lean/Inverse.lean), [Synthesis](lean/Synthesis.lean) | Positive definiteness, inversion and existence of the corner moments |
| [Majorant](lean/Majorant.lean), [Bound](lean/Bound.lean) | Coefficientwise domination and global bounds |
| [Continuity](lean/Continuity.lean), [Perturb](lean/Perturb.lean), [Sharp](lean/Sharp.lean) | Admissible perturbations and simultaneous sharpness |
| [Transfer](lean/Transfer.lean), [Kernel](lean/Kernel.lean), [Quadratic](lean/Quadratic.lean) | Homogeneous error measures, matrix representation and optimal energy constant |
| [Diagonal](lean/Diagonal.lean), [Growth](lean/Growth.lean), [Summability](lean/Summability.lean), [Main](lean/Main.lean) | Lost diagonal, growth estimates and uniform stability |

These results concern finite differences of exact real inputs. Numerical roundoff, complex parameters and singular Toeplitz matrices are outside scope. Priority remains unverified.

## Reproduction

With the pinned toolchain on the path, run these commands from the repository root.

```sh
python -B tools/verify_study.py studies/schur-echo-stability
python -B tools/validate_repo.py --strict-clean
python -B studies/schur-echo-stability/scripts/check.py
```

The optional [exact arithmetic checks](scripts/check.py) compare the formulas with dense linear solves in 224 rational cases through order six.

See the [entry point](lean/Main.lean), [audit](lean/Audit.lean), [kernel replay](verification/verification.txt), [axioms](verification/audit.txt) and [hashes](verification/SHA256SUMS.txt). For the independent [Nanoda check](verification/nanoda.json), place compiled modules on `LEAN_PATH`. In a temporary directory run `leanexport Main --` followed by the recorded targets, directing output to `proof.ndjson`. Save the recorded `config` object as `config.json` and run `nanoda_bin config.json`.
