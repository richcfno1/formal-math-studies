# Marked vertical cancellations in decimal fractions

For each fixed nonzero digit the total number of marked cancellations and the number of marks on pairs with multiple cancellations both have order n²·10ⁿ. The second count is therefore not little-o of the first.

The counts include the marked position. The numerator exceeds the denominator, both have n digits, and deletion must preserve the quotient with positive denominator. No limit for the ratio is asserted.

## Problem and status

Mohsen Aliabadi. Journal of Combinatorial Mathematics and Combinatorial Computing 131 (2026), 495–514. [The exponential rarity of vertical cancellable fractions, Conjecture 5.1 on p. 510 and Definitions 1.1–1.2 on p. 497](https://doi.org/10.61091/jcmcc131-24).

**Disproved** · `unverified-novel`. Checked the archived analysis and searched Aliabadi, vertical cancellable fractions, multiplicity and Conjecture 5.1. No earlier determination of the two orders was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Vertical.counterexample`, `Vertical.order`, `Vertical.multiple_order`, `Vertical.transfer`.

- [`Digits.lean`](lean/Digits.lean) Models decimal deletion by integer blocks and cross multiplication.
- [`Duplicate.lean`](lean/Duplicate.lean) Injects each mark into a multiply cancellable example one digit longer.
- [`Answer.lean`](lean/Answer.lean) Proves both two-sided asymptotic bounds and negates the proposed comparison.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/vertical-digit-cancellation
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
