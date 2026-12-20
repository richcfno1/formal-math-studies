# Minimum token density of penults in Impartial Tak

A boundary-sensitive lower bound and an explicit construction show that the minimum fraction of occupied squares in a penult tends to one third.

A penult must admit a move and every move must give the opponent an immediate win. The minimum is attained for every n ≥ 2. No penult exists on the unit board, where the natural-number empty infimum is zero.

## Problem and status

Boris Alexeev, Paul Ellis, Michael Richter, Thotsaporn Aek Thanatipanonda. INTEGERS 25 (2025), G1. [The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games, Conjecture 3 on p. 12](https://math.colgate.edu/~integers/zg1/zg1.pdf#page=12). [DOI 10.5281/zenodo.15283760](https://doi.org/10.5281/zenodo.15283760).

**Proved** · `unverified-novel`. Checked the definitions and conjecture and searched for the minimum penult density in Impartial Tak. The published upper bound addresses one direction. No earlier proof of the matching lower bound surfaced in the search. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Density.lean) is the starting point for the formalization. The main results are `Penults.conjecture3`, `Penults.density`, `Penults.sharpened`, `Penults.no_unit_penult`.

- [`Game.lean`](lean/Game.lean) Defines winning paths and the two layers of moves in a penult.
- [`Cover.lean`](lean/Cover.lean) Bounds the number of squares reached by connected occupied components.
- [`Grid.lean`](lean/Grid.lean) Derives the grid lower bound with a correction for occupied boundary squares.
- [`Stripes.lean`](lean/Stripes.lean) Constructs safe seeds that extend to penults of low density.
- [`Density.lean`](lean/Density.lean) Combines the bounds and proves convergence.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/tak-penult-density
```

The verifier treats Lean warnings as errors and replays all 5 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
