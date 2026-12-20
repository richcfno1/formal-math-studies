# The complete graph maximizes every iterated line-graph Wiener ratio

For a connected simple graph on n ≥ 3 vertices and every positive iteration count k, the ratio of the Wiener index of the kth line graph to that of the original graph is maximized uniquely by the complete graph.

The Wiener index sums over unordered pairs. The claim covers the maximum alone. The separate minimum prediction already has second-iterate counterexamples.

## Problem and status

K. Hriňáková, M. Knor, R. Škrekovski. The Art of Discrete and Applied Mathematics 1 (2018), #P1.09. [Maximum assertion in the abstract and Conjecture 1.5](https://doi.org/10.26493/2590-9770.1257.dda).

**Proved** · `unverified-novel`. Reviewed the original conjecture and its restatement in the 2024 survey, Conjecture 10.8. The first iterate was known. Ghebleh and Kanso (arXiv:2401.12370) treat the minimum. A search for the authors, maximum Wiener ratio and iterated line graphs found no prior proof of the general maximum. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Literal.lean) is the starting point for the formalization. The main results are `Ratio.exact_result`, `Ratio.maximum_conjecture`.

- [`Averaging.lean`](lean/Averaging.lean) Transfers a pointwise bound on distance sums to the line graph.
- [`Relabel.lean`](lean/Relabel.lean) Averages over permutations of the common label set.
- [`Maximum.lean`](lean/Maximum.lean) Proves the ratio bound including strictness for noncomplete graphs.
- [`Literal.lean`](lean/Literal.lean) Identifies the sums and the iterated graph with the unordered-pair formulation.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/iterated-line-wiener-maximum
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
