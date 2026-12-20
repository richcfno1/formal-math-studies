# Strict monotonicity of the hitting time index of broom graphs

Increasing the handle of an n-vertex broom from d to d+1 vertices raises its hitting time index by at least (d−1)(n−d−1). A leaf relocation argument applies to arbitrary connected cores.

For n ≥ 4 each step has 2 ≤ d < n−1, where d counts path vertices. The index sums the larger of the two directional mean first hitting times for every unordered pair.

## Problem and status

A. Petojević, J. L. Palacios, S. Orlić. Mathematics 14 (2026), Article 2174. [Unnumbered monotonicity conjecture at the end of Section 3, p. 13](https://doi.org/10.3390/math14122174).

**Proved** · `unverified-novel`. Searched broom hitting-time monotonicity and reviewed partial handle ranges in the source and later edge-relocation work. The abstract of arXiv:2611.34295 addresses extrema over all graphs. No solution covering every broom step was identified in the results reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Trajectory.lean) is the starting point for the formalization. The main results are `Broom.literal`, `Broom.increment`, `Broom.gain`.

- [`RandomWalk.lean`](lean/RandomWalk.lean) Obtains the finite first hitting time equations from survival probabilities.
- [`Gain.lean`](lean/Gain.lean) Bounds the change of the index under the leaf relocation.
- [`Monotonicity.lean`](lean/Monotonicity.lean) Identifies the relocation with one step between brooms.
- [`Trajectory.lean`](lean/Trajectory.lean) Connects the index to expected first visits via finite walk probabilities.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/broom-hitting-time-monotonicity
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
