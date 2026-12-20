# A five-row reduction for the Jacobsthal Hankel determinants

The three residue-class generating functions for the third lower diagonal of Barry’s Jacobsthal array are correct. Their printed merged expression has the wrong sign in degree eleven and disagrees exactly at indices 11, 14, 17 and so on.

The matrix entries come from the bivariate reciprocal series in the article. Both printed formulas are checked independently. Replacing the final numerator term +z¹¹ by −z¹¹ gives the correct merged expression.

## Problem and status

P. Barry. Journal of Integer Sequences 19 (2016), Article 16.3.5. [Unnumbered Hankel conjecture at the end of Section 7, pp. 34–35](https://cs.uwaterloo.ca/journals/JIS/VOL19/Barry/barry321.pdf#page=34).

**Nuanced** · `unverified-novel`. Searched for Barry, Jacobsthal diagonals and Hankel transforms and reviewed the source’s citation search. Indexed work on shifted Catalan Hankel problems and the central transform concerns other formulas. No prior full resolution of the third lower diagonal was identified. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Jacob.threeSections`, `Jacob.allOrders`, `Jacob.corrected`, `Jacob.refutation`, `Jacob.errors`.

- [`Series.lean`](lean/Series.lean) Recovers the defining two-variable coefficient recurrence.
- [`Reduction.lean`](lean/Reduction.lean) Reduces the Hankel determinant to a determinant of order five.
- [`Gap.lean`](lean/Gap.lean) Calculates the coefficient discrepancy of the merged expression.
- [`Journal.lean`](lean/Journal.lean) Proves the three sections, the corrected expression and all failing indices.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/jacobsthal-hankel-sections
```

The verifier treats Lean warnings as errors and replays all 18 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
