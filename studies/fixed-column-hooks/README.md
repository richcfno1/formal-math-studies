# Hooks in a fixed column and marked parts of a partition

The number of k-hooks in column d+1 across partitions of n+k is at most the total multiplicity of part d across partitions of n. Equality holds exactly when n < 2d+k−1.

The shifted inequality holds for positive d and k and nonnegative n. The unshifted conjecture is also checked directly in its stated range, with column m ≥ 2 and k ≥ m.

## Problem and status

Philip Cuthbertson. INTEGERS 25 (2025), A28. [Fixed Hooks in Arbitrary Columns of Partitions, Conjecture 1, p. 13](https://math.colgate.edu/~integers/z28/z28.pdf#page=13).

**Proved** · `unverified-novel`. Checked the archived journal and preprint comparison and web results on Cuthbertson, arbitrary columns and hook positivity. No prior proof was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjecture.lean) is the starting point for the formalization. The main results are `ColumnHooks.conjecture_one`, `ColumnHooks.all_columns`, `ColumnHooks.optimal_shift`, `ColumnHooks.erase_injective`, `ColumnHooks.missing_count`.

- [`Conjecture.lean`](lean/Conjecture.lean) Proves nonnegativity of the printed difference and gives the equality range after shifting.
- [`Ferrers.lean`](lean/Ferrers.lean) Proves injectivity of deleting a distinguished hook.
- [`Fibres.lean`](lean/Fibres.lean) Counts excluded hook lengths for each mark.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/fixed-column-hooks
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
