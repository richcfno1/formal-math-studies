# An exponential lower bound for efficient dominating sets on square grids

The count of nonisomorphic 1,2-efficient dominating sets on the square of side 2^k exceeds 2^(k−1) for every k ≥ 5. The proposed number is a valid lower bound for every k ≥ 1.

Classes are taken under graph automorphisms. The exact-count reading already fails at side 32, where at least 32 classes exist. The weaker lower-bound reading holds. Exact finite enumeration in the notes is separate from the formal lower bounds.

## Problem and status

J. T. Hedetniemi, K. D. Hedetniemi, S. M. Hedetniemi, S. T. Hedetniemi. Utilitas Mathematica 124 (2025), 171–187. [1,2-efficiency in grid graphs, Figure 22 and Conjecture 7.1, p. 184](https://doi.org/10.61091/um124-11).

**Disproved-with-nuance** · `unverified-novel`. Reviewed the publication comparison and searched for the authors, efficiency in grids and Conjecture 7.1. Related quasi-efficient domination studies did not supply an earlier resolution of this count. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Grid.counterexample`, `Grid.exponential`, `Grid.eventual`, `Grid.first`, `Grid.atLeast`.

- [`Construct.lean`](lean/Construct.lean) Encodes binary words injectively as grid patterns.
- [`Corners.lean`](lean/Corners.lean) Bounds the full automorphism group by eight via corner images.
- [`Answer.lean`](lean/Answer.lean) Derives an exponential orbit bound and strict violations of the predicted counts.
- [`Reading.lean`](lean/Reading.lean) Verifies the weaker lower-bound interpretation including small sides.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/efficient-grid-domination
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
