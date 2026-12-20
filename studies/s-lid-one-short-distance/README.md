# A recurrence and greedy form with one short distance allowed

When the only allowed distance in [1,k] is k − 1, the first missing sums satisfy a two-term recurrence for every k ≥ 2. A stricter spacing rule gives unique greedy representations.

For S = [1,k] minus {k − 1}, the identity a(n+1) = a(n) + a(n−k) holds for n ≥ k + 1. Uniqueness applies to the normal form allowing only the exceptional pair {1,k} at short distance. General legal representations need not be unique.

## Problem and status

Guilherme Zeus Dantas e Moura, Andrew Keisling, Astrid Lilly, Annika Mauro, Steven J. Miller, Matthew Phang, Santiago Velazquez Iannuzzelli. The Fibonacci Quarterly 61 (2023), 257–274. [Recurrence Relations for S-Legal Index Difference Sequences, Conjecture 2.8 on p. 265](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9).

**Proved** · `unverified-novel`. Checked Conjecture 2.8, Proposition 2.3 and Example 3.11. The paper treats k = 2 and supplies the large-k result from k = 11. Searches by S-LID, forbidden distance and conjecture number found no earlier proof over the full parameter range. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Lid.journal`, `Lid.normal_form`, `Lid.explicit_terms`, `Lid.recurrence`.

- [`Basis.lean`](lean/Basis.lean) Constructs the sequence from the least missing positive sum and proves uniqueness.
- [`Envelope.lean`](lean/Envelope.lean) Bounds the largest legal sums through the initial and recursive ranges.
- [`Recurrence.lean`](lean/Recurrence.lean) Forces the critical indices in a hypothetical representation and derives the recurrence.
- [`Normal.lean`](lean/Normal.lean) Proves greedy recovery and uniqueness under the stricter spacing condition.
- [`Journal.lean`](lean/Journal.lean) States the recurrence and normal form for the original parameters.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/s-lid-one-short-distance
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
