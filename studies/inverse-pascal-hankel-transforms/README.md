# Diagonal Hankel transforms of inverse Pascal-like arrays

The continued fraction in Barry’s second prediction gives the claimed Hankel determinant, while binomial conjugation shifts its parameter by one. The unshifted matrix formula already fails at index two.

The formulas hold over commutative rings with identity. The matrix with parameter r corresponds to the fraction at p = r+1. At r = 1 over the integers the actual index-two determinant is 3 while the unshifted prediction gives 0.

## Problem and status

P. Barry. Journal of Integer Sequences 16 (2013), Article 13.5.6. [Second Hankel conjecture, p. 18, and its conjugation on p. 17](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry3/barry252.pdf#page=18).

**Nuanced** · `unverified-novel`. Reviewed the known LuminaBench result for p. 16 and searched for inverse Pascal-like arrays, diagonal Hankel transforms and Barry’s conjugation. No earlier resolution of the p. 18 comparison was located. The first determinant formula is credited separately. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [LuminaBench, Inverse Pascal-like Hankel determinants, 4 December 2026](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/inverse-pascal-hankel) The first conjecture on p. 16 has a public Lean proof. This study rederives it while investigating p. 18.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `InvPascal.companionConjecture`, `InvPascal.shiftedConjecture`, `InvPascal.discrepancy`, `InvPascal.exampleOne`, `InvPascal.conjugateSeries`.

- [`Riordan.lean`](lean/Riordan.lean) Proves the multiplication rule for finite array truncations.
- [`Conjugate.lean`](lean/Conjugate.lean) Identifies the binomial conjugate and its parameter shift.
- [`Fractions.lean`](lean/Fractions.lean) Relates both diagonal generating functions to the continued fractions.
- [`Journal.lean`](lean/Journal.lean) Evaluates the determinants and computes the discrepancy in the unshifted formula.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/inverse-pascal-hankel-transforms
```

The verifier treats Lean warnings as errors and replays all 19 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
