# Convex order for calibrated Bernoulli portfolios

Each of $n$ names may trigger a unit loss. The individual probabilities are known and the dependence is unrestricted. The aggregate loss is the number $K$ of triggered names. Suppose we also have upper bounds on stop-loss expectations $C_j=E[(K-j)_+]$ and an upper bound on $E[f(K)]$.

**When does a single joint law maximize every convex function of the count in expectation?** For a guarantee that works for every feasible choice of marginal probabilities, strike caps and payoff ceiling, the exact condition is that

$$
f(j+1)-2f(j)+f(j-1)>0
$$

holds at **at most one** interior count $1\le j<n$. If it holds at two counts, even equal margins of $1/2$ admit a feasible counterexample. This is the result `payoff_safe_iff`. A feasible system with many qualifying bounds also has a common optimizer.

For a particular book of constraints, a row can fail this sign test without causing a conflict. The study gives an exact test for that instance, including signed linear combinations of calls. It also constructs a joint law, computes sharp prices by elimination, maximizes expected shortfall simultaneously at all levels when there is a greatest curve, and proves a sharp total variation estimate for near-optimal count distributions.

For three half-probability names the contrast is visible in two calls.

| Extra restrictions | Largest $C_1$ | Largest $C_2$ | Jointly attainable |
|---|---:|---:|---|
| $C_1\le 7/10$ and $2C_2-C_1\le-1/10$ | $7/10$ | $3/10$ | Yes |
| $C_1+C_2\le 1$ | $5/6$ | $1/3$ | No |

Theorems `compatible_caps` and `competing_caps` check these cases in Lean. See the [derivation and scope](writeup/main.md) and [exact examples](scripts/check.py). The question is posed here. The approach draws on [Bernoulli count probability optimization](https://arxiv.org/pdf/2109.01591#page=12), [max-closed inequalities](https://doi.org/10.1007/s10479-024-05980-z) and [expected shortfall for discrete distributions](https://doi.org/10.1016/S0378-4266%2802%2900271-6). The sign rule for halfspaces in unrestricted Euclidean space is classical. The necessity result here has to produce actual joint laws with the same margins.

## Lean map

All declarations use namespace `Risk`. The main results are `realization_iff`, `parametric_top`, `greatest_test`, `payoff_safe_iff`, `simultaneous` and `no_variation_improvement`.

| Module | Scope |
|---|---|
| [Laws](lean/Laws.lean) | Finite mixtures, marginal events, calls, tails, atoms and necessary subset inequalities |
| [Deletion](lean/Deletion.lean) | Elimination of one name and control of the probability to restore at each count |
| [Lift](lean/Lift.lean) | Conditional splitting and exact realization of any admissible curve |
| [Projection](lean/Projection.lean) | Fourier–Motzkin elimination with an external parameter |
| [Solver](lean/Solver.lean) | Back substitution, preservation of row signs and simultaneous optimality |
| [Book](lean/Book.lean) | Translation between the probabilistic model and finite linear inequalities |
| [Calibration](lean/Calibration.lean) | Feasibility, greatest curve and parameter endpoint |
| [Optimal](lean/Optimal.lean) | Sharp linear prices, greatest maximizers and tail and mass queries |
| [Payoff](lean/Payoff.lean) | Discrete convex order by call replication and the quantitative inequality |
| [Interior](lean/Interior.lean) | A full box of attainable interior prices at half marginals |
| [Characterization](lean/Characterization.lean) | Two incompatible laws for every offending normalized row |
| [General](lean/General.lean) | Exact test for any static system and classification of payoff caps |
| [Shortfall](lean/Shortfall.lean) | Fractional selection, a real deductible and a common optimal value |
| [Main](lean/Main.lean) | Simultaneous extremality and sharpness in every dimension $n\ge2$ |

## Verification

Use Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to the built checkout if needed. Run from the repository root.

```bash
python -B studies/bernoulli-calibration/scripts/check.py
python -B tools/verify_study.py studies/bernoulli-calibration
python -B tools/validate_repo.py --strict-clean
```

The [audit](lean/Audit.lean) prints 77 definitions and related declarations, checks 138 theorem signatures and lists axioms for all 215 named targets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [rational checks](scripts/check.py) are independent of the proof.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Nanoda](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

ChatGPT developed this open-source Lean study and its technical notes under Apache-2.0. The literature search through 2026-12-27 is recorded in [metadata.json](metadata.json). Priority and correspondence to the intended model require independent review.
