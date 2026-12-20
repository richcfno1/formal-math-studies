# Winning openings in Kotzig’s Nim when two steps make a half-turn

The first player always wins on a cycle of size 2(a + b) with clockwise steps a and b. The parity of the reduced steps and their sum modulo four determine every winning opening.

Both distances are positive and their sum equals half the board size. After division by the gcd, an even sum allows either opening. For sums congruent to 1 or 3 modulo four the winning reduced step is respectively odd or even.

## Problem and status

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.11 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

**Proved** · `unverified-novel`. Checked the statement against Remark 4.12, which covers two odd steps. Searches by conjecture number, Arun's partial results and Liang's periodicity theorem revealed no full opening classification. Access to some journal full texts and citation records was limited. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Solution.lean) is the starting point for the formalization. The main results are `HalfTurn.conjecture411`, `HalfTurn.openings`, `HalfTurn.generalized`, `HalfTurn.normalized`.

- [`Play.lean`](lean/Play.lean) Defines normal play with the initial vertex already occupied.
- [`Recursion.lean`](lean/Recursion.lean) Reduces boundary configurations to recursive position values.
- [`Geometry.lean`](lean/Geometry.lean) Relates the cyclic board to the ladder of reduced coordinates.
- [`Solution.lean`](lean/Solution.lean) Removes the normalization and identifies every winning first move.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/kotzig-nim-half-turn-sum
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
