# Sharp counterexamples for the sum of a tree index and its reciprocal index

One positive symmetric weight gives the required opposite path and star extrema at every order, yet both proposed bounds for their sum fail. For this weight the supremum of the excess over the star is 99/10.

Reciprocals are taken separately on each edge. A four-vertex example and an infinite family of double stars disprove the proposed implication. The sharp constant belongs to the exhibited function and does not challenge the paper's positive results for other specified weights.

## Problem and status

Wei Gao. MATCH Communications in Mathematical and in Computer Chemistry 93 (2025), 535–547. [The Sum of a Topological Index and Its Reciprocal Index, Conjecture 4.1 on p. 546](https://match.pmf.kg.ac.rs/electronic_versions/Match93/n2/match93n2_535-547.pdf#page=12). [DOI 10.46793/match.93-2.535G](https://doi.org/10.46793/match.93-2.535G).

**Disproved** · `unverified-novel`. Checked the general conjecture and the definition of the reciprocal index. Searches located particular-function results, including those under a matching constraint, but no earlier resolution for general symmetric functions in the consulted sources. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Gao.refute`, `Gao.refuteGlobal`, `Gao.family`, `Gao.premises`, `Gao.universal`, `Gao.sharp`.

- [`Definition.lean`](lean/Definition.lean) Defines edge sums and both the fixed-order and uniform formulations.
- [`Point.lean`](lean/Point.lean) Verifies the admissible symmetric weight and strict monotonicity.
- [`Bounds.lean`](lean/Bounds.lean) Proves the separate extrema and bounds the excess over the star.
- [`Gap.lean`](lean/Gap.lean) Approaches the limiting excess along double stars.
- [`Answer.lean`](lean/Answer.lean) Gives the fixed-order and global disproofs and the sharp constant.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/reciprocal-tree-index-sum
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
