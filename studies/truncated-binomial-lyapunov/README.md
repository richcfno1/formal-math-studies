# A Lyapunov bound for truncated binomial counts

For every fixed real k ≥ 1, the fourth-moment Lyapunov ratio for subset sizes capped at ⌊n/k⌋ is eventually bounded by C(k)/N over N bins.

Bin n has size n and each allowed subset is equally likely. Distinct choices retain their multiplicity even when their represented integers coincide. The formal proof establishes the Lyapunov condition with δ = 2 and leaves the probabilistic central limit theorem as an external implication.

## Problem and status

Alexandre Gueganic, Granger Carty, Yujin H. Kim, Steven J. Miller, Alina Shubina, Shannon Sweitzer, Eric Winsor, Jianing Yang. The Fibonacci Quarterly 57 (2019), 109–125. [Limiting Distributions in Generalized Zeckendorf Decompositions, Conjecture 3.3 on p. 118](https://www.fq.math.ca/Papers/57-2/miller02162019.pdf#page=10).

**Proved** · `unverified-novel`. Compared Conjecture 3.3 to the bin sizes and weighting in the journal article. Searches by title, generalized Zeckendorf decompositions and Lyapunov conditions for truncated binomials found no earlier full result among the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Bins.journal`, `Bins.natural`, `Bins.real_cutoff`, `Bins.rate`, `Bins.probability`.

- [`Full.lean`](lean/Full.lean) Computes the full binomial moments used in truncation estimates.
- [`Narrow.lean`](lean/Narrow.lean) Bounds fourth moments and variance for cuts below the midpoint.
- [`Wide.lean`](lean/Wide.lean) Controls the complementary regime including the midpoint.
- [`Journal.lean`](lean/Journal.lean) Derives the subset probabilities and the requested rate and limit.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/truncated-binomial-lyapunov
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
