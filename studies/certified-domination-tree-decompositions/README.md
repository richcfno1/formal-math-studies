# Certified domination and number-preserving tree decompositions

The proposed component criterion can fail by an arbitrarily large gap even when the decomposition is unique. Requiring the spanning forest to preserve the ordinary domination number gives an exact criterion.

For each positive k a tree of order 7k + 6 has a certification gap k. Uniqueness of its minimal DD₂ spanning forest addresses both existential and universal readings. The corrected characterization applies to trees of order at least two.

## Problem and status

Mateusz Miotk. Discrete Mathematics Letters 16 (2025), 29–34. [On a Class of Graphs with Equal Domination and Certified Domination Numbers, Conjecture 4.1 on p. 34](https://www.dmlett.com/archive/v16/DML25_v16_pp29-34.pdf#page=6). [DOI 10.47443/dml.2025.085](https://doi.org/10.47443/dml.2025.085).

**Disproved-with-nuance** · `unverified-novel`. Checked Miotk's conjecture and searched for certified domination, DD₂ forests and structural decompositions. An earlier constructive characterization by Cabrera-Martínez is related. Its full text was unavailable in the source audit. No direct prior disproof of this decomposition criterion surfaced in the consulted material. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [A. Cabrera-Martínez, constructive characterization of trees with equal domination and certified domination numbers](https://doi.org/10.1007/s13226-025-00907-1) Related characterization of the equality class. This study addresses Miotk's specific spanning-forest criterion and makes no claim to a first characterization.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Certified.refuted`, `Certified.arbitrary_gap`, `Certified.exact_gap`, `Certified.unique_decomposition`, `Certified.necessary`, `Certified.corrected`.

- [`Journal.lean`](lean/Journal.lean) Defines the domination parameters, allowed components and minimal spanning decompositions.
- [`Forcing.lean`](lean/Forcing.lean) Shows that every eligible spanning subgraph of the example contains the specified forest.
- [`Upper.lean`](lean/Upper.lean) Computes the exact minimum sizes of ordinary and certified dominating sets.
- [`Answer.lean`](lean/Answer.lean) Proves the counterexample family and unbounded gap.
- [`Character.lean`](lean/Character.lean) Proves the corrected equivalence with preservation of the domination number.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/certified-domination-tree-decompositions
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
