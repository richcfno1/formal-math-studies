# Hankel determinants of the Chebyshev–Boubaker inverse diagonals

The Hankel determinants have generating series (1+(2−s)z−sz²−z³)/(1+(r²−2)z²+z⁴) over every commutative ring with identity. The integer cases admit a complete boundedness criterion.

Diagonal means constant row plus column in the inverse triangular array. Index n denotes a Hankel matrix of size n+1. For integer parameters boundedness is equivalent to r²=1 or (r,s)=(0,1), with least period twelve in the former case.

## Problem and status

Paul Barry, Aoife Hennessy. Journal of Integer Sequences 13 (2010), Article 10.9.4. [Meixner-Type Results for Riordan Arrays and Associated Integer Sequences, unnumbered conjecture on p. 31](https://cs.uwaterloo.ca/journals/JIS/VOL13/Barry5/barry96s.pdf#page=31).

**Proved** · `unverified-novel`. Checked the source notes and searched for Barry–Hennessy, Chebyshev–Boubaker arrays and Hankel transforms. Results on restricted polynomial row sums concern different sequences. No prior two-parameter proof was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Boubaker.conjecture`, `Boubaker.classification`, `Boubaker.smallest`, `Boubaker.twelve`.

- [`Source.lean`](lean/Source.lean) Defines inverse entries through finite leading triangular squares.
- [`Journal.lean`](lean/Journal.lean) Identifies each Hankel determinant with a coefficient of the proposed series.
- [`Periodic.lean`](lean/Periodic.lean) Classifies bounded integer specializations and proves least period.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/chebyshev-boubaker-hankel
```

The verifier treats Lean warnings as errors and replays all 14 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
