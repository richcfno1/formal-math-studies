# A density obstruction to Campbell’s binary expression bound

With leaves 1 and 2, almost every positive integer n has complexity above (801/800)log₂ n. A counting argument refutes the proposed Brauer-type bound and asymptotic equivalence.

The cost counts every leaf occurrence in an expression tree with addition and multiplication. Both 1 and 2 are allowed. The proof establishes existence of counterexamples in every stated large interval without computing an individual failing integer.

## Problem and status

John M. Campbell. INTEGERS 24 (2024), A94. [A Binary Version of the Mahler–Popken Complexity Function, Definition 1 on p. 2 and Conjecture 1 on p. 8](https://doi.org/10.5281/zenodo.13992586).

**Disproved** · `unverified-novel`. Reviewed the MathDB record and searched for Campbell's binary bound and recent integer-complexity estimates. Konyagin and Oganesyan treat expressions using only ones. No prior binary refutation was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Campbell.lean) is the starting point for the formalization. The main results are `Campbell.refutation`, `Campbell.few_predicted`, `Campbell.binary_density`, `Campbell.alphabet_gap`.

- [`Sparsity.lean`](lean/Sparsity.lean) Bounds the number of integers admitting very short expressions via a counting argument.
- [`Density.lean`](lean/Density.lean) Proves a density-one gap for any fixed alphabet of leaves 1 through b with b ≥ 2.
- [`Campbell.lean`](lean/Campbell.lean) Specializes the estimate to the conjectured intervals and the binary ratio.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/binary-expression-complexity
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
