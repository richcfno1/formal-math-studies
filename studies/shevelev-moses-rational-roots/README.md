# All rational roots of the Shevelev–Moses polynomials

The only rational zeros occur at −4/3 for n = 3 and at −n/2 for indices divisible by four. Each of these zeros is simple.

The classification covers every positive index and every rational argument of the journal polynomials. Simplicity is a separate derivative calculation. No classification of irrational roots is claimed.

## Problem and status

Vladimir Shevelev, Peter J. C. Moses. INTEGERS 13 (2013), A9. [On a Sequence of Polynomials with Hypothetically Integer Coefficients, Conjecture (4) on p. 2](https://math.colgate.edu/~integers/n9/n9.pdf#page=2).

**Proved** · `unverified-novel`. Checked the stated conjecture and searched by the authors, polynomial family, A174531 and rational roots. The sequence record and coefficient results do not supply the full rational-root classification. No earlier solution surfaced in these searches. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/RootTheorem.lean) is the starting point for the formalization. The main results are `Shevelev.classification`, `Shevelev.fourth`, `Shevelev.simple`, `Shevelev.slope`.

- [`Journal.lean`](lean/Journal.lean) Identifies the polynomial family by the original recurrences and proves uniqueness.
- [`Clear.lean`](lean/Clear.lean) Restricts possible denominators in the odd-index root problem.
- [`RootTheorem.lean`](lean/RootTheorem.lean) Translates the reduced root classifications back to the original variable.
- [`Simple.lean`](lean/Simple.lean) Computes derivative information at the classified zeros.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/shevelev-moses-rational-roots
```

The verifier treats Lean warnings as errors and replays all 19 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
