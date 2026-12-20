# Log-convexity of higher forward differences of A005773

The fourth forward differences are positive and strictly log-convex from the optimal index 3. For all nonnegative k ≤ 4·2^j the kth differences have the same properties from index 29+3j.

Forward differences use Δf(i)=f(i+1)−f(i), with A₀=A₁=1. The bound for general orders is sufficient and makes no claim of optimality beyond order four.

## Problem and status

Feng-Zhen Zhao. INTEGERS 25 (2025), A100. [The Log-Behavior of Some Sequences Related to a Linear Recurrence Sequence, equation (1) on p. 1 and Conjecture 1 on p. 8](https://math.colgate.edu/~integers/z100/z100.pdf#page=8).

**Proved** · `reproof`. Checked the journal conjecture and the LuminaBench solution record. Its fourth-order statement includes the optimal index. This proof uses signed trigonometric moments and gives a common estimate for all orders. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [LuminaBench, Log-convex fourth differences of the meander numbers (2 December 2026)](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity) Prior Lean proof and sharp starting point for fourth differences.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Zhao.lean) is the starting point for the formalization. The main results are `Zhao.conjecture_one`, `Zhao.classification`, `Zhao.sharp`, `Zhao.all_orders`.

- [`Source.lean`](lean/Source.lean) Proves the integral representation from the defining recurrence.
- [`Threshold.lean`](lean/Threshold.lean) Establishes eventual positivity and strict log-convexity with an order-dependent threshold.
- [`Zhao.lean`](lean/Zhao.lean) Combines the uniform bound and the initial checks to find the optimal fourth-order start.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/meander-forward-differences
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
