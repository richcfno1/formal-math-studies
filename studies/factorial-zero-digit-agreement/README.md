# Digit agreement for factorial trailing-zero counts

The leading-digit agreement bound of Conjecture 23 holds, while the squarefree estimate of Conjecture 26 fails. Base 2310 with exponent 2309 witnesses both sharpness of the first result and failure of the second.

A terminating expansion is represented by its infinite tail of maximal digits. Zero difference has length zero by convention. At the common witness the difference is positive and equals 2569, with exactly two disagreeing digits.

## Problem and status

Antonio M. Oller-Marcén, José María Grau. Journal of Integer Sequences 14 (2011), Article 11.6.8. [On the Base-b Expansion of the Number of Trailing Zeros of bᵏ!, Conjectures 23 and 26 on p. 15 and digit convention on p. 4](https://cs.uwaterloo.ca/journals/JIS/VOL14/Oller/oller3.pdf#page=15).

**Resolved** · `reproof`. The recorded Lean proofs of both statements predate this study. Web results on factorial digit agreement also identify a public audit of LuminaBench’s Conjecture 23 proof. This is a secondary formal proof. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [LuminaBench, Digit agreement for factorial trailing zeros (4 December 2026)](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/factorial-digit-agreement) Lean proof of Conjecture 23.
- [wray-lee, oeis-conjectures-lean, JIS_11_6_8.lean at a5c7084](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/JIS_11_6_8.lean) Prior refutation of Conjecture 26 with the same base and exponent.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Trail.journal23`, `Trail.refutation`, `Trail.sharp`, `Trail.counter`.

- [`Journal.lean`](lean/Journal.lean) Proves the limiting ratio, both string lengths and the agreement bound.
- [`Witness.lean`](lean/Witness.lean) Evaluates the squarefree example and disproves Conjecture 26.
- [`Sharp.lean`](lean/Sharp.lean) Verifies simultaneous attainment of the digit discrepancy and length bounds.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/factorial-zero-digit-agreement
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
