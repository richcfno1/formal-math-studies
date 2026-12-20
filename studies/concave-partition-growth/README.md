# The logarithmic factor in the growth of concave partitions

The logarithm of the concave partition count has order n^(1/3) (log n)^(2/3). The exponent 1/3 survives on a logarithmic scale, while any constant multiple of n^(1/3) is eventually too small.

Explicit two-sided bounds hold for n ≥ 16. The interpretation as a growth order fails, while the weaker exponent statement holds. The normalized leading constant is undetermined.

## Problem and status

Jan Snellman, Michael Paulsen. Journal of Integer Sequences 7 (2004), 04.1.3. [Enumeration of Concave Integer Partitions, unnumbered growth conjecture after (30) on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL7/Snellman/snellman2.pdf#page=9).

**Disproved-with-nuance** · `unverified-novel`. Checked the wording after (30) and searched for growth estimates under concave partitions and integrally closed monomial ideals. The block decomposition and colength formula were already known. No earlier matching order surfaced in the consulted sources. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Snellman.lean) is the starting point for the formalization. The main results are `ConeCount.refuted`, `ConeCount.original_count`, `ConeCount.log_correction`, `ConeCount.divergence`, `ConeCount.weak_exponent`, `ConeCount.separation`.

- [`Closure.lean`](lean/Closure.lean) Relates the row inequalities to the original definition by integral closure.
- [`Lower.lean`](lean/Lower.lean) Counts admissible diagrams for the lower estimate.
- [`Upper.lean`](lean/Upper.lean) Bounds the count through weighted lattice decompositions.
- [`Limits.lean`](lean/Limits.lean) Derives the divergent ratio and second logarithmic term.
- [`Snellman.lean`](lean/Snellman.lean) Compares the two counts and rejects a constant-multiple upper bound.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/concave-partition-growth
```

The verifier treats Lean warnings as errors and replays all 17 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
