# The content of the Shevelev polynomials

The gcd of all ordinary power-basis coefficients of the nth Shevelev polynomial is n/rad(n) for every n ≥ 1. The recurrence over the rationals yields the same integral polynomials.

Content includes the constant coefficient and rad(n) is the product of the distinct primes dividing n. Other claims collected under OEIS A174531 are outside this result.

## Problem and status

V. Shevelev, P. J. C. Moses. INTEGERS 13 (2013), A9. [On a Sequence of Polynomials with Hypothetically Integer Coefficients, Conjecture (1) on p. 2, remaining clause identified on p. 3 after Theorem 2](https://math.colgate.edu/~integers/n9/n9.pdf#page=2).

**Proved** · `unverified-novel`. Reviewed the article and OEIS A174531 comparison and searched for Shevelev–Moses, gcd and content. Integrality was known from the source. No earlier proof of the full gcd formula was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Shevelev.conjecture`, `Shevelev.formula`, `Shevelev.all_coefficients`, `Shevelev.rational`.

- [`Arithmetic.lean`](lean/Arithmetic.lean) Determines the precise prime powers dividing every coefficient.
- [`Radical.lean`](lean/Radical.lean) Converts the valuation test to the formula n/rad(n).
- [`Journal.lean`](lean/Journal.lean) Applies the formula to the stated recurrence over the integers and rationals.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/shevelev-polynomial-content
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
