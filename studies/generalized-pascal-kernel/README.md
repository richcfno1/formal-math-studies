# Determinant and rank of Barry’s generalized Pascal kernel

Barry’s determinant formula holds over every commutative ring with identity for all sizes and parameters. Over fields the factorization also determines the rank at singular parameters.

The kernel is defined by the divided difference of adjacent Riordan row polynomials. The proof preserves the prescribed variable order, works with zero divisors and needs no parameter inversion.

## Problem and status

P. Barry. Journal of Integer Sequences 16 (2013), Article 13.5.4. [Conjecture 31, Section 6, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry2/barry231.pdf#page=19).

**Proved** · `unverified-novel`. Searched for Barry, Conjecture 31, Pascal kernels and determinants. The Trureturing entry barry2013riordanpascal explicitly targets Conjecture 32. Ulas (DOI 10.1007/s10998-020-00369-4) supplies a related resultant method over fields. No direct solution of 31 was identified, and a general theorem may imply it. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Barry.conjecture31`, `Barry.uniqueSource`, `Barry.rank31`.

- [`Riordan.lean`](lean/Riordan.lean) Identifies the row polynomials from formal power series coefficients.
- [`Kernel.lean`](lean/Kernel.lean) Proves existence and uniqueness of the polynomial difference quotient.
- [`Journal.lean`](lean/Journal.lean) Identifies the source matrix and establishes the determinant formula.
- [`Ranks.lean`](lean/Ranks.lean) Determines the rank over fields, including degenerate parameter values.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/generalized-pascal-kernel
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
