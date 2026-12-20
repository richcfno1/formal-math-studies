# Two colors on the generalized triangle

Repeated stars disprove the proposed colored bound. This formalization classifies equality for two colors at every order and for every number of colors on at most six vertices, and quantifies a loss from repeated triples.

The forbidden copy has five distinct vertices and uses exactly two chosen edge colors. The disproof and the two-layer maximum have existing public Lean proofs. For three or more colors the large-order conjectural bound remains outside the classification.

## Problem and status

J. Wang, W. Wang, W. Yang. Electronic Journal of Combinatorics 33(4) (2026), P4.18. [Conjecture 23, Section 5, p. 22](https://doi.org/10.37236/14444).

**Disproved** · `prior-art-found`. A search by Wang, F5, Conjecture 23 and Trureturing found a prior public formal disproof and a sharp bound for two layers. This study adds explicit equality classifications and small-order multicolor analysis relative to the reviewed statements. No priority is claimed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Trureturing, A five-vertex counterexample to the two-colored F5 bound](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-wang-yang-2026-two-colored-f5.html) A repeated star refutes the same journal conjecture. The resource also gives the optimum for a fixed two-layer support.
- [Trureturing, The sharp two-layer bound for F5](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.html) A public Lean proof gives the maximum for two layers at every n ≥ 6.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Extremal.lean) is the starting point for the formalization. The main results are `ColoredF5.sharp`, `ColoredF5.equality`, `ColoredF5.binary`, `ColoredF5.counterexample`, `ColoredF5.violates`, `ColoredF5.Valid.gap`.

- [`Model.lean`](lean/Model.lean) Encodes the colored forbidden triple system and verifies a repeated-star counterexample.
- [`Extremal.lean`](lean/Extremal.lean) Establishes sharpness, identifies the equality families and gives the two-layer estimates.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/generalized-triangle-color-extrema
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
