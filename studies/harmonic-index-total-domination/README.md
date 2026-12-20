# The sharp error in a harmonic-index bound for trees

The proposed lower bound fails on stars and on a family with total domination number four. Stars realize the largest error at each order, and the least uniform correction is 7/12.

For every finite simple tree of order n ≥ 2 the replacement is 12H ≥ 7γₜ + 10 − 24/n. The formal sharpness result quantifies over rational corrections. The original equality cases and the extra restriction to odd total domination number are outside the result.

## Problem and status

Roslan Hasni, Fateme Movahedi, Hailiza Kamarulhaili, Mohammad Hadi Akhbari. Ars Combinatoria 159 (2024), 179–186. [Sharp Upper Bound for Harmonic Index of Trees with Given Total Domination Number, Conjecture 1 and (3) on p. 185](https://combinatorialpress.com/article/ars/sharp-upper-bound-for-harmonic-index-of-trees-with-given-total-domination-number.pdf#page=7). [DOI 10.61091/ars159-15](https://doi.org/10.61091/ars159-15).

**Disproved** · `unverified-novel`. Checked the lower-bound conjecture separately from the preceding upper-bound comparison. Searches for harmonic index, total domination and counterexamples on trees found no earlier resolution in the consulted records. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Harmonic.counterexample`, `Harmonic.sharp`, `Harmonic.uniform`, `Harmonic.corrected`, `Harmonic.Star.exactGap`, `Harmonic.Broom.counter`.

- [`Mark.lean`](lean/Mark.lean) Builds a total dominating set recursively from the leaves.
- [`Global.lean`](lean/Global.lean) Combines local contributions with counting estimates at branch vertices.
- [`Correction.lean`](lean/Correction.lean) Proves the corrected inequality for all orders.
- [`Stars.lean`](lean/Stars.lean) Computes the extremal discrepancy exactly on stars.
- [`Answer.lean`](lean/Answer.lean) Refutes the original inequality and characterizes the uniform corrections.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/harmonic-index-total-domination
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
