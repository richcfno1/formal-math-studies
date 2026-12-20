# Losing positions in Minnie for arbitrary numbers of heaps

The first player wins whenever the two smallest heaps have sizes at least four and six respectively. A classification of losing positions also covers arbitrary finite multisets of positive heap sizes.

A move removes at most the current minimum positive size from one chosen heap and drops any emptied heap. The unique reduction statement fixes a particular smallest heap, with repeated sizes allowed.

## Problem and status

T. Mullen, R. Nowakowski. INTEGERS 20 (2020), G8. [The Self-Referential Impartial Game Minnie, Conjecture 1 on p. 10 and rules on p. 2](https://math.colgate.edu/~integers/ug8/ug8.pdf#page=10).

**Proved** · `unverified-novel`. Reviewed the thesis and journal comparison and searched for Mullen–Nowakowski, losing positions and Minnie. The thesis states the same conjecture. ALBUS has different move rules. No earlier solution was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjecture1.lean) is the starting point for the formalization. The main results are `Minnie.conjecture1`, `Minnie.unique_reduction`, `Minnie.all_heaps`.

- [`Conjecture1.lean`](lean/Conjecture1.lean) Proves a winning move from the two lower bounds and its uniqueness for the chosen heap.
- [`AllHeaps.lean`](lean/AllHeaps.lean) Gives a necessary and sufficient losing-position test for arbitrary positive heap multisets.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/minnie-losing-positions
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
