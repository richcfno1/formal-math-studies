# Extremal legal sums when distance k − 2 is allowed

For k ≥ 8 a least-missing-sum sequence satisfies the proposed two-term recurrence starting at n = k + 2. The proof identifies the unique maximizing legal set and shows both boundaries are sharp.

With forbidden differences [1,k] minus {k − 2}, the recurrence is a(n+1) = a(n) + a(n−k). It cannot start at n = k + 1. The first failure at k = 7 and n = 22 corrects a numerical remark outside the conjectured range.

## Problem and status

Guilherme Zeus Dantas e Moura, Andrew Keisling, Astrid Lilly, Annika Mauro, Steven J. Miller, Matthew Phang, Santiago Velazquez Iannuzzelli. The Fibonacci Quarterly 61 (2023), 257–274. [Recurrence Relations for S-Legal Index Difference Sequences, Conjecture 2.9 on p. 265](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9).

**Proved** · `unverified-novel`. The sufficient conditions of Theorem 3.10 leave out k = 8. Searches by S-LID, forbidden distances and conjecture number found no earlier proof at every parameter. Conjecture 2.8 allows a different short distance. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Lid.journal`, `Lid.sharp_start`, `Lid.sharp_parameter`, `Lid.sharp_bound`, `Lid.maximum_unique`.

- [`Candidate.lean`](lean/Candidate.lean) Sets up candidate sequences for the least missing and largest legal sums.
- [`Maximum.lean`](lean/Maximum.lean) Proves uniqueness of the maximizing index set.
- [`Recurrence.lean`](lean/Recurrence.lean) Identifies the predicted terms with the sequence from the missing-sum rule.
- [`Failure.lean`](lean/Failure.lean) Checks the competing values at the first failure for k = 7.
- [`Journal.lean`](lean/Journal.lean) Combines the positive result and both sharpness statements.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/s-lid-distance-k-minus-two
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
