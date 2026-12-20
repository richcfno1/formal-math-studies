# Nonintersecting unit diagonals in odd rectangles

The proposed maximum number of pairwise disjoint cell diagonals holds for every positive odd-by-odd rectangle. A recursive braided packing attains the bound.

Segments are closed, so touching at endpoints is forbidden. Both side orders and width one are included. The three-dimensional problem remains outside the result.

## Problem and status

P. Boyland, I. Roth, G. Pintér, I. Laukó, J. E. Schoenfield, S. Wasielewski. Journal of Integer Sequences 20 (2017), Article 17.2.4. [On the Maximum Number of Non-intersecting Diagonals in an Array, conjecture on p. 14, Proposition 13 on p. 15 and Question 1 on p. 23](https://cs.uwaterloo.ca/journals/JIS/VOL20/Pinter/pinter3.pdf#page=14).

**Proved** · `unverified-novel`. Reviewed the archived references and searched for odd rectangular diagonal packings. Song treats odd squares and Fisher–Fitzpatrick address a related rectangular path bound. No previous complete treatment of odd rectangles was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Luyu Song, Nonintersecting Unit Diagonals in Odd Square Arrays, arXiv:2610.33042 (2026)](https://arxiv.org/abs/2610.33042) Prior solution for squares. The present argument uses the block idea for general odd rectangles.
- [D. C. Fisher and S. L. Fitzpatrick, The Isometric Path Number of a Graph, JCMCC 38 (2001), Theorem 7](https://combinatorialpress.com/jcmcc-articles/volume-038/the-isometric-path-number-of-a-graph/) Related path-cover bound for rectangles.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/AllOrders.lean) is the starting point for the formalization. The main results are `OddGrids.allOdd`, `OddGrids.conjecture`, `OddGrids.optimum`.

- [`Journal.lean`](lean/Journal.lean) Combines the height bound and recursive construction in the discrete packing model.
- [`Geometry.lean`](lean/Geometry.lean) Transfers the optimum to real line segments and provides an attaining braided packing.
- [`AllOrders.lean`](lean/AllOrders.lean) Handles both orders of the side lengths.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/odd-rectangle-diagonal-packings
```

The verifier treats Lean warnings as errors and replays all 25 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
