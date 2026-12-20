# Ledin’s weighted Fibonacci sums and the Bernoulli coefficient matrix

A polynomial difference operator proves all five coefficient recurrences of Shannon and Ollerton. It also gives an integral inverse for every finite truncation of their coefficient matrix.

The proof starts with the finite sums of iᵐFᵢ for nonnegative m and identifies both polynomial families and the constant sequence uniquely. Bernoulli numbers use the convention B₁ = 1/2. Matrix claims concern finite leading sections.

## Problem and status

A. G. Shannon, R. L. Ollerton. The Fibonacci Quarterly 59 (2021), 47–56. [A Note on Ledin’s Summation Problem, §6, Conjectures 1–5 on pp. 53–55](https://www.fq.math.ca/Papers/59-1/shannon04022020.pdf#page=7).

**Proved** · `unverified-novel`. Checked the five statements. Adegoke, arXiv:2108.04113, p. 24 discusses a direction for proof, and Dresden, INTEGERS 22, A105, reports numerical checks for the fifth claim. Searches for Ledin and Brousseau sums and Bernoulli coefficient identities found no prior complete proof in the material examined. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Ledin.journal`, `Ledin.identify`, `Ledin.integers`, `Ledin.inverse_entries`, `Ledin.matrix_inverse`.

- [`Operator.lean`](lean/Operator.lean) Inverts the shift operator g(x+1) + g(x) − g(x−1) on polynomials.
- [`Source.lean`](lean/Source.lean) Telescopes the weighted Fibonacci sum and proves uniqueness of its representation.
- [`Claims.lean`](lean/Claims.lean) Derives each of the five recurrences in the journal notation.
- [`Matrix.lean`](lean/Matrix.lean) Checks both matrix products against the identity.
- [`Journal.lean`](lean/Journal.lean) Links the original coefficient definitions to the recurrences and integral inverse.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/ledin-sums-bernoulli-matrix
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
