# Counterexamples to the revised neighbor scattering bound

Joining a clique to disjoint six-cycles violates both proposed lower bounds at every order from 31 onward. The gap between ordinary and revised neighbor scattering numbers can grow linearly.

The ranges printed on p. 163 are empty. The explicit square-root restatement on p. 165 applies to nonsquares and fails in both branches. The witnesses at square orders fall below both candidate bounds even though the strict ranges omit those orders.

## Problem and status

Z. Wei, W. Fu. Utilitas Mathematica 126 (2026), 159–169. [Neighbor-isolated scattering number of graphs, Conjecture 2.10 on p. 163 as explicitly restated on p. 165](https://doi.org/10.61091/um126-07).

**Disproved-with-nuance** · `unverified-novel`. Compared the two recorded source passages and searched for Wei–Fu and revised neighbor-isolated scattering. The study found no erratum or earlier solution, and the follow-up search found none. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Source.lean) is the starting point for the formalization. The main results are `Scatter.counterexample`, `Scatter.vacuous`, `Scatter.all_orders`, `Scatter.Graph.gap`.

- [`Scores.lean`](lean/Scores.lean) Defines both scores on the nonempty graph left after removing closed neighborhoods.
- [`Gain.lean`](lean/Gain.lean) Bounds the difference of the two optima for connected noncomplete graphs.
- [`Source.lean`](lean/Source.lean) Separates the vacuous printing from the substantive restatement and constructs counterexamples.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/neighbor-isolated-scattering
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
