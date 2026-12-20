# Progression-free sequences near power curves

For each real 1 < p < 2 a translated power curve admits strictly increasing integer approximations from above with error smaller than every positive power of the index. Their values contain no three-term arithmetic progression.

The progression is sought among sequence values with arbitrary positive indices. The source's Appendix C imposes a further condition that Question 11 does not require.

## Problem and status

Kota Saito, Yuuya Yoshida. Journal of Integer Sequences 22 (2019), Article 19.2.1. [Arithmetic Progressions in the Graphs of Slightly Curved Sequences, Question 11 on p. 14 and discussion on p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL22/Yoshida/yoshida4.pdf#page=14).

**Disproved** · `unverified-novel`. Reviewed the source and the finite results of Graham and Behrend cited in the study. A search for Saito–Yoshida, Question 11 and subpower errors found no prior counterexample to the infinite-sequence question. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Curved.refutation`, `Curved.allPowers`, `Curved.family`, `Curved.littlePowers`.

- [`Error.lean`](lean/Error.lean) Controls the upward rounding error by little-o of each positive power.
- [`Journal.lean`](lean/Journal.lean) Checks the differentiability and growth hypotheses and negates the progression assertion.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/progression-free-power-curves
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
