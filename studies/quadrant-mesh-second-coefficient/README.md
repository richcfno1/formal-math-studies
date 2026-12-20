# The second coefficient of a quadrant mesh distribution on 132-avoiders

A transfer identity equates the complete distributions for (1,ℓ,1,0) and (0,ℓ+1,1,0). It gives the second highest coefficient at every threshold and every length where that coefficient exists.

The source conjectures that a formula can be found and supplies no proposed general expression. The proof treats every nonnegative ℓ, separating the linear case n = ℓ + 3 from the general formula at n ≥ ℓ + 4. Shorter lengths give constant polynomials.

## Problem and status

Sergey Kitaev, Jeffrey Remmel, Mark Tiefenbruck. INTEGERS 15 (2015), A39. [Quadrant Marked Mesh Patterns in 132-Avoiding Permutations III, unnumbered conjecture before Theorem 11 on p. 14](https://math.colgate.edu/~integers/p39/p39.pdf#page=14).

**Proved** · `unverified-novel`. Checked the question before Theorem 11 and searched for subsequent formulas and distribution identities. The paper gives ℓ = 1 and 2. Part II, Theorem 16, varies the third coordinate in a different family. No prior full solution was found in the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Quadrant.journal`, `Quadrant.distribution`, `Quadrant.exact_count`, `Quadrant.boundary`, `Quadrant.constant_range`.

- [`Family.lean`](lean/Family.lean) Proves that the recursive decomposition at the maximum counts exactly the 132-avoiding permutations.
- [`Score.lean`](lean/Score.lean) Tracks quadrant requirements under the permutation split.
- [`Series.lean`](lean/Series.lean) Proves the distribution transfer by an identity of generating series.
- [`Journal.lean`](lean/Journal.lean) Extracts the leading coefficients, the boundary cases and their counting interpretations.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/quadrant-mesh-second-coefficient
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
