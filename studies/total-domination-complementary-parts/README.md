# Total domination across complementary vertex classes

Two graphs without isolated vertices, complementary inside each of k parts on n common vertices, have total domination numbers summing to at most n+2k. The equality cases are classified when cross edges agree.

Total domination requires selected vertices to have selected neighbors. In the degree-class application the δ-complement keeps all cross edges. Equality requires no cross edges and one perfect matching on each part in one of the graphs.

## Problem and status

Pinhe Chen. Mathematics 14(11) (2026), 1797. [Refined Nordhaus–Gaddum-Type Bounds for Roman and Total Domination on δ-Complement Graphs, §6.2, Conjecture 4](https://doi.org/10.3390/math14111797).

**Proved** · `reproof`. Reviewed the source and prior Lean proof record. A web check for Chen and the delta complement also found the Nistal attribution in MathWorld. This study gives a partition argument and equality analysis. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Jaime Nistal, Chen’s total-domination conjecture for the delta complement, Palomar Registry (27 November 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000025&version=1) Prior resolution of Chen’s inequality.
- [Jaime Nistal, formal proof in conjecture-lab, commit 519eaf69](https://github.com/n1stal/conjecture-lab/blob/519eaf69d1aa38f53663759817c66aee8f105698/results/delta-complement-total-domination/Palomar/ChenTotalDomination/Solution.lean)

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Bound.lean) is the starting point for the formalization. The main results are `DeltaTotal.chen`, `DeltaTotal.equality`, `DeltaTotal.Partners.bound`, `DeltaTotal.Partners.no_shared`, `DeltaTotal.Partners.equality`.

- [`Pivot.lean`](lean/Pivot.lean) Bounds the cost of totally covering one class by a common pivot argument.
- [`Bound.lean`](lean/Bound.lean) Combines the local budgets and specializes to the degree partition.
- [`Equality.lean`](lean/Equality.lean) Characterizes equality when the two graphs share their cross edges.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/total-domination-complementary-parts
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)
