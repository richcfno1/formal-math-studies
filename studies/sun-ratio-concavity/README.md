# Strict concavity of successive ratios for Sun polynomials

The ratios of Sun’s weighted binomial sums are strictly concave and strictly log-concave for every real weight at least one from the fourth ratio onward. The first three comparisons have individual sign thresholds.

At weight one the first valid triple begins with R₅/R₄ and the preceding triple fails. The neighboring root-ratio question in Conjecture 4.8 is outside this result.

## Problem and status

Brian Yi Sun. Journal of Inequalities and Applications 2018 (2018), Article 24. [Conjecture 4.7, p. 9](https://doi.org/10.1186/s13660-018-1614-1).

**Proved** · `unverified-novel`. Reviewed the original study’s citation search and searched for Sun, Conjecture 4.7 and ratio log-concavity. Earlier ratio monotonicity results and work on root sequences address different inequalities. The accessible results yielded no earlier solution to 4.7. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Sun.journal`, `Sun.sharp`, `Sun.strict_concavity`, `Sun.classification`.

- [`Recurrence.lean`](lean/Recurrence.lean) Derives the recurrence from the weighted binomial sum.
- [`Journal.lean`](lean/Journal.lean) Proves the concavity inequalities and the sharp starting index for the journal specialization.
- [`Phase.lean`](lean/Phase.lean) Classifies the sign changes of the three earlier log-concavity comparisons.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/sun-ratio-concavity
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
