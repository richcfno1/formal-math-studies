# Vertex-magic total labelings of unions of cubic Harary graphs

For n congruent to 4 modulo 8 and t ≥ 2, the disjoint union of t cubic Harary graphs admits an edge-first vertex-magic total labeling. For copies of K₄ both conventions work exactly when t > 1.

The common vertex weight is 17t(n/4) + 2. The classification under both conventions concerns only copies of K₄. Larger single components and orders congruent to two modulo four are outside the result.

## Problem and status

T.-M. Wang. Mathematics 13 (2025), 3969. [On Vertex Magic 3-Regular Graphs with a Perfect Matching, Conjectures 1 and 2 on p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-13-03969/article_deploy/mathematics-13-03969.pdf#page=10). [DOI 10.3390/math13243969](https://doi.org/10.3390/math13243969).

**Proved** · `unverified-novel`. Compared Wang's conjectures with Gómez and Kovář, Ars Combinatoria 113 (2014), Figure 9 and Conjecture 1. Their three-copy labels inform the insertion construction. Searches for Harary graph unions and vertex-magic total labelings found no earlier full solution among the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Complete.lean) is the starting point for the formalization. The main results are `Magic.Harary.resolved`, `Magic.Harary.allOdd`, `Magic.solution`, `Magic.classification`.

- [`Harary.lean`](lean/Harary.lean) Defines the cycle and diametrical edges and the edge-first labeling condition.
- [`Lift.lean`](lean/Lift.lean) Lifts the component labels while preserving incidence sums and bijectivity.
- [`Complete.lean`](lean/Complete.lean) Assembles the constructions for the full Harary family.
- [`Answer.lean`](lean/Answer.lean) Classifies the admissible numbers of copies of K₄.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/harary-unions-magic-labelings
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
