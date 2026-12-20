# Counterexamples to the 2-complexity formulas for powers of six and ten

Expressions using 47 twos for 6¹⁶ and 39 twos for 10¹⁰ refute both equalities. The resulting savings grow linearly and persist after multiplication by any power of two.

The expressions certify upper bounds and need not have minimum cost. Optimization of the mixed-product savings is relative to the specified replacements. An additional theorem gives an explicit stability threshold.

## Problem and status

Pengcheng Zhang. INTEGERS 24 (2024), A109. [The 2-Complexity of Even Positive Integers, Conjecture 2 on p. 2](https://doi.org/10.5281/zenodo.14340011).

**Disproved** · `unverified-novel`. Checked the MathDB listing, archived citation notes and web results for Zhang and powers of six and ten. The trureturing stability result addresses Question 3. No prior refutation of Conjecture 2 was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [The Omega Institute, Zhang L-Complexity Eventual Stability, Theorem 1.5](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Congruence/ZhangLComplexityEventualStability.html) Qualitative stability was known for general leaf labels. The principal target here is Conjecture 2.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Zhang.lean) is the starting point for the formalization. The main results are `Twos.refutation`, `Twos.both_false`, `Twos.six16`, `Twos.ten10`, `Twos.stable_cutoff`.

- [`Certificates.lean`](lean/Certificates.lean) Verifies expression trees and their numbers of leaves.
- [`Zhang.lean`](lean/Zhang.lean) Derives strict bounds for both families at every doubling exponent.
- [`Stability.lean`](lean/Stability.lean) Bounds the onset of unit cost increases under repeated doubling.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/two-complexity-powers
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
