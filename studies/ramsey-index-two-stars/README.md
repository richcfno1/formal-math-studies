# Ramsey chains on two disjoint stars

For two nonempty disjoint stars with m edges between successive triangular numbers Tₖ and Tₖ₊₁, k ≥ 4, the Ramsey index is k. At m = Tₖ the index is k−1 or k.

Each layer is a monochromatic subgraph and successive layers embed without regard to color. The chain uses disjoint edge sets. The source permits two index values at triangular numbers, leaving a stronger exact-value question in a separate article.

## Problem and status

R. Chatterjee, P. Zhang. Journal of Combinatorial Mathematics and Combinatorial Computing 129 (2026), 3–16. [Conjecture 4.1, p. 14](https://doi.org/10.61091/jcmcc129-01).

**Proved** · `unverified-novel`. Searched for Chatterjee, Zhang, Ramsey index and two-star galaxies. The same-numbered conjecture in Electronic Journal of Mathematics 10 (2025), DOI 10.47443/ejm.2025.038, seeks more at triangular edge counts. No complete prior proof of the JCMCC statement was found. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Index.lean) is the starting point for the formalization. The main results are `Galaxy.main`, `Galaxy.ramsey`, `Galaxy.colored`, `Galaxy.exact_exception`.

- [`Stars.lean`](lean/Stars.lean) Defines the two-star graph and successive graph embeddings on actual endpoints.
- [`Index.lean`](lean/Index.lean) Deduces the Ramsey index from the chain construction for each coloring.
- [`Obstruction.lean`](lean/Obstruction.lean) Classifies the exceptional capacities for single-star layers.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/ramsey-index-two-stars
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
