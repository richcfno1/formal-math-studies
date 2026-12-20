# Nonbipartite doubly Eulerian graphs of minimum size

For each even n ≥ 14 a nonbipartite graph with n vertices and n+2 edges has a pair of avoiding Eulerian circuits from every start. The edge count is minimal.

At all intermediate times the walkers must occupy distinct nonadjacent vertices. The classification concerns four internally disjoint paths of length at least two between two hubs. Other problems in Section 6 are separate.

## Problem and status

Grahame Erskine, Terry S. Griggs, Robert Lewis, James Tuite. Ars Mathematica Contemporanea 26 (2026), P3.09. [Mutually avoiding Eulerian circuits, Problem 6.6 on p. 26, with definitions on p. 2](https://doi.org/10.26493/1855-3974.3220.12a).

**Proved** · `unverified-novel`. Checked the source analysis and searched for the authors, Problem 6.6 and nonbipartite doubly Eulerian graphs. No prior construction covering every requested order was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Witness.lean) is the starting point for the formalization. The main results are `Avoid.main`, `Avoid.lower`, `Avoid.Lengths.classification`.

- [`Witness.lean`](lean/Witness.lean) Builds the nonbipartite example at every requested even order.
- [`Classification.lean`](lean/Classification.lean) Characterizes the four-path graphs by a test on their lengths.
- [`Minimum.lean`](lean/Minimum.lean) Derives the lower bound on the number of edges.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/avoiding-eulerian-circuits
```

The verifier treats Lean warnings as errors and replays all 14 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
