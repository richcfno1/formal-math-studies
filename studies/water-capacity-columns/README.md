# Column order and finite differences of water capacity

For functions from [n] to [n], total water capacity increases strictly with distance from the nearer edge. Exchangeable weights give sign rules for higher differences.

Columns and heights in the conjecture start at one. Reflection pairs j with n+1−j. The strict column comparison applies to the uniform sum, while general exchangeable weights can produce ties.

## Problem and status

Aubrey Blecher, Arnold Knopfmacher. Contributions to Mathematics 12 (2025), 82–88. [Water capacity of random functions, conjecture after Corollary 4.1, p. 86](https://doi.org/10.47443/cm.2025.097).

**Proved** · `unverified-novel`. Reviewed the study's source comparison and searched for the authors, random functions, column monotonicity and unimodality. Related work on total capacity and reservoirs did not yield a prior proof. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Columns.lean) is the starting point for the formalization. The main results are `Water.main`, `Water.all_columns`, `Water.tail_signs`, `Water.plateau`.

- [`Words.lean`](lean/Words.lean) Defines depth from the two actual side maxima and sums over all functions.
- [`Columns.lean`](lean/Columns.lean) Orders every pair of columns by distance to the boundary.
- [`Fixed.lean`](lean/Fixed.lean) Determines the plateau of maximizing columns for a fixed multiset.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/water-capacity-columns
```

The verifier treats Lean warnings as errors and replays all 14 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
