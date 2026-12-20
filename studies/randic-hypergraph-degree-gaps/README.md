# Large degree gaps at Randić sum maxima in uniform hypergraphs

For each uniformity k ≥ 3, infinitely many edge counts admit connected maximizers whose degree gap must exceed one. The gap grows at least linearly in the complete-size parameter.

For m = binomial(n,k) + r with r ≥ 1 and n ≥ 2rk, every connected maximizer satisfies 2(Δ − δ) ≥ n − 3. This refutes the degree prediction of part (2). Part (1) at complete sizes and the separate vertex-count prediction in part (2) remain undecided here.

## Problem and status

Wei Gao. Discrete Mathematics Letters 17 (2026), 7–14. [On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs, Conjecture 5.1(2) on p. 14](https://www.dmlett.com/archive/v17/DML26_v17_pp7-14.pdf#page=8). [DOI 10.47443/dml.2025.164](https://doi.org/10.47443/dml.2025.164).

**Disproved-with-nuance** · `unverified-novel`. Checked the two conclusions in part (2) separately and searched for Randić sums on uniform hypergraphs and degree-gap counterexamples. No prior disproof of this degree assertion was identified among the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Randic.printed`, `Randic.restricted`, `Randic.refute`, `Randic.family`, `Randic.existence`, `Randic.gap`.

- [`Model.lean`](lean/Model.lean) Defines uniform hypergraphs, degree products, connectivity and the extremal claim.
- [`Existence.lean`](lean/Existence.lean) Realizes a maximum over the allowed finite competitors.
- [`Spread.lean`](lean/Spread.lean) Forces a growing difference between high and low degrees.
- [`Answer.lean`](lean/Answer.lean) Supplies connected maximizers and the quantified disproof of the degree claim.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/randic-hypergraph-degree-gaps
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
