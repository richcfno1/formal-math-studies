# A critical exact slow Nim position attaining the excluded weight

For nine-pile moves a fourteen-pile position is 10-critical with weight 99, the excluded upper endpoint. The lower weight bound and the individual height bound hold for all parameters.

The conjecture quantifies over all 0 < k < n. The witness consists of four piles of five, seven of seven and three of ten. Criticality excludes every strictly smaller vector in the coordinatewise order, including reductions by several tokens.

## Problem and status

Vladimir Gurvich, Denis Martynov, Vladislav Maximchuk, Michael Vyalyi. INTEGERS 24 (2024), G1. [On Remoteness Functions of Exact Slow k-NIM with k + 1 Piles, Conjecture 1 in §4 on p. 18](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18). [DOI 10.5281/zenodo.13909093](https://doi.org/10.5281/zenodo.13909093).

**Disproved-with-nuance** · `unverified-novel`. Checked the scope of the journal conjecture and searched for later remoteness formulas and critical-position bounds. Results for two-pile moves and n = k + 1 cover narrower ranges. A companion study gives a different counterexample to the same conjecture, so this witness carries no separate priority claim. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Disproof.lean) is the starting point for the formalization. The main results are `Critical.conjecture1_false`, `Critical.counterexample`, `Critical.strict_failure`, `Critical.remaining_bounds`.

- [`Peeling.lean`](lean/Peeling.lean) Connects the recursive remoteness function with Smith's iterative deletion labels.
- [`Truncate.lean`](lean/Truncate.lean) Proves the truncation property used for the individual height bound.
- [`Certificate.lean`](lean/Certificate.lean) Checks that labeled replies cover all opponent moves and excludes smaller positions.
- [`Disproof.lean`](lean/Disproof.lean) Certifies equality at the forbidden endpoint k(m + 1) and proves the two surviving bounds.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/exact-slow-nim-critical-equality
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
