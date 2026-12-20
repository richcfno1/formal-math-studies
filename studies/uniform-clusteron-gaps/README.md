# Uniform terminal gaps in random two-sided dispersion

Starting with n ≥ 2 consecutive occupied rooms and choosing uniformly among adjacent occupied pairs, the unique double gap at termination occurs after each of the n−1 possible chips with probability 1/(n−1).

The chips move to the nearest vacancies on opposite sides. The final position is considered up to translation. A finite bound on play establishes termination.

## Problem and status

Tanya Khovanova, Rich Wang. Enumerative Combinatorics and Applications 4:3 (2024), S2R20. [Conjecture 7.1, p. 11](https://ecajournal.haifa.ac.il/Volume2024/ECA2024_S2A20.pdf#page=11). [DOI 10.54550/ECA2024V4S3R20](https://doi.org/10.54550/ECA2024V4S3R20).

**Proved** · `unverified-novel`. Compared the source and preprint with later work on chip firing and enumeration of terminal configurations. No earlier proof of the random hitting law was found in the records reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Clusteron.journal`, `Clusteron.extension`.

- [`Rooms.lean`](lean/Rooms.lean) Models the occupied rooms.
- [`Termination.lean`](lean/Termination.lean) Bounds the duration of play.
- [`Uniform.lean`](lean/Uniform.lean) Proves the uniform distribution.
- [`Journal.lean`](lean/Journal.lean) States the original law and its extension.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/uniform-clusteron-gaps
```

The verifier treats Lean warnings as errors and replays all 27 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
