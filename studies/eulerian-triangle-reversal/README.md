# Reversal and gamma positivity for generalized Eulerian triangles

Barry’s reversed and inverse-binomial-transformed array has the predicted generating function and Pascal-like symmetry. The sharp range for gamma positivity and increase to the center in every row is r ≥ −1.

The input uses (α,β,d) = (r,1,1). The row identity applies to real r, with the integer-power generating-function statement for r+1 a natural number. The other conjecture in Section 3 is separate.

## Problem and status

Paul Barry. Journal of Integer Sequences 16 (2013), Article 13.9.6. [General Eulerian Polynomials as Moments Using Exponential Riordan Arrays, conjecture at the end of Example 18, p. 11, using Theorem 14 on p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry4/barry271.pdf#page=11).

**Proved** · `unverified-novel`. Checked the archived source and sequence comparisons and searched for Barry, Example 18, inverse binomial transforms and Pascal-like arrays. No resolution of this specific conjecture was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `EulerGamma.barry`, `EulerGamma.finalGF`, `EulerGamma.gammaExpansion`, `EulerGamma.rising_iff`, `EulerGamma.positive_iff`.

- [`Journal.lean`](lean/Journal.lean) Combines Pascal symmetry with the output generating series.
- [`Expansion.lean`](lean/Expansion.lean) Identifies the transformed polynomials with their gamma expansions.
- [`Regimes.lean`](lean/Regimes.lean) Proves the sharp parameter thresholds and the eventual negativity below them.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/eulerian-triangle-reversal
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
