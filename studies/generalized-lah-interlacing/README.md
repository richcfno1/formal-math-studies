# Real roots and strict interlacing for generalized Lah polynomials

For positive ℓ and r the nth generalized Lah polynomial has a zero of multiplicity r and n−r simple negative roots. Consecutive rows have strictly interlacing nonzero roots.

The row index satisfies n ≥ r ≥ 1. Coefficients count tuples of partitions into lists with shared block minima. Strict interlacing concerns roots remaining after the common factor X^r is removed.

## Problem and status

Aleks Žigon Tankosič. Journal of Integer Sequences 26 (2023), Article 23.2.6. [The (l, r)-Lah Numbers, Conjecture 10 on p. 14, equations (21) and (28) on pp. 8 and 13](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.pdf#page=14).

**Proved** · `reproof`. Checked the journal conjecture and Shankar's Table 1 with the accompanying (r,r) initialization. The existing stability theorem covers real-rootedness. This study supplies a direct root comparison for varying shifts. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Umesh Shankar, Multivariate stability of powered triangular recurrences and parametrised Eulerian polynomials, Theorem B and Table 1 (2026)](https://arxiv.org/abs/2609.15651) The Lah specialization with the (r,r) start implies Conjecture 10.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/LahResult.lean) is the starting point for the formalization. The main results are `Lah.conjecture10`, `Lah.multiplicities`, `Lah.strict_interlacing`, `Lah.interlacing`, `Lah.formula28`, `Lah.recurrence`.

- [`Partitions.lean`](lean/Partitions.lean) Models the tuples by insertion histories in flattened lists with block-end markers.
- [`Counting.lean`](lean/Counting.lean) Derives the recurrence from deletion and unique insertion slots.
- [`Rows.lean`](lean/Rows.lean) Proves interlacing for products of shifted Euler operators with nondecreasing positive shifts.
- [`LahResult.lean`](lean/LahResult.lean) Applies the general theorem to the combinatorial rows, including complex roots and multiplicities.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/generalized-lah-interlacing
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
