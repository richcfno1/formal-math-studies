# Extended irregular domination on cycles of order divisible by four

For n ≥ 1 the cycle C₄ₙ admits an extended irregular dominating labeling exactly when n ≥ 3. Its minimum size in that range is 2n+1.

Centers and labels are both distinct. The required label zero covers its own center, and each other label covers vertices at precisely its indicated distance.

## Problem and status

Lorenzo Mella, Anita Pasotti. Communications in Combinatorics and Optimization 11(3) (2026), 717–737. [The extended irregular domination problem, Definition 1 on p. 718 and Conjecture 10 on p. 735 (preprint Conjecture 6.1)](https://doi.org/10.22049/cco.2024.30046.2289).

**Proved** · `unverified-novel`. Reviewed the source and web results for Mella–Pasotti and cycles. Wang et al. (arXiv:2611.35827) treat other congruence classes. The trureturing Mella–Pasotti result concerns paths. No prior proof for all C₄ₙ was located. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Result.lean) is the starting point for the formalization. The main results are `Cycles.main`, `Cycles.classification`, `Cycles.solution`, `Cycles.lower`, `Cycles.unique_cover`.

- [`Cycle.lean`](lean/Cycle.lean) Defines exact-distance domination on the cycle and bounds the number of centers below.
- [`Rigidity.lean`](lean/Rigidity.lean) Shows every vertex is covered exactly once.
- [`Result.lean`](lean/Result.lean) Combines the modular constructions and small exceptions to prove the classification.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/cycle-irregular-domination
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
