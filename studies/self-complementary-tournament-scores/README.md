# Counting self-complementary tournament score sequences

The number of distinct self-complementary score sequences has order 2ⁿ/n^(3/4) both for all tournaments and for strongly connected tournaments. Explicit simultaneous bounds hold for n ≥ 4.

Each sorted list of scores counts once. Self-complementarity means that opposite entries sum to n−1, with no isomorphism requirement on the realizing tournament. The bounds give the order of growth without an asymptotic leading constant.

## Problem and status

P. K. Stockmeyer. Journal of Integer Sequences 26 (2023), Article 23.5.2. [Joint conjecture at the end of Section 6, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Stockmeyer/stock14.pdf#page=8).

**Proved** · `unverified-novel`. Searched for Stockmeyer and self-complementary tournament score sequences and reviewed the recorded checks of OEIS A345470 and A351869. Known counts for unrestricted tournaments and related undirected degree-sequence estimates leave the joint claim distinct. No earlier solution appeared in these results. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Literal.lean) is the starting point for the formalization. The main results are `Score.literal`, `Score.stockmeyer`, `Score.explicit`.

- [`Stockmeyer.lean`](lean/Stockmeyer.lean) Derives the two growth bounds from the estimates on score lists.
- [`Realization.lean`](lean/Realization.lean) Relates the sorted score inequalities to realizations by tournament games.
- [`Literal.lean`](lean/Literal.lean) Links cuts to directed reachability and transfers both bounds to actual score-sequence counts.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/self-complementary-tournament-scores
```

The verifier treats Lean warnings as errors and replays all 21 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
