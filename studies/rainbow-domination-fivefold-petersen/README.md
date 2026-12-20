# Two-rainbow domination of P(5k,k) at even steps

For even k ≥ 4 the minimum weight is 4k when k is 2 or 8 modulo 10 and 4k + 2 otherwise. This refutes the conjectured sharpness of two upper bounds.

For k congruent to 0 or 4 modulo 10 the proposed upper bound is one unit too large. A weight-18 labeling of P(20,4) gives a concrete witness. The odd steps and the separate claims about P(5k,2k) are outside this classification.

## Problem and status

R. Erveš, J. Žerovnik. Symmetry 13 (2021), 809. [On 2-Rainbow Domination Number of Generalized Petersen Graphs P(5k,k), sharpness conjecture in §3 on p. 10 for Theorem 1](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf#page=10). [DOI 10.3390/sym13050809](https://doi.org/10.3390/sym13050809).

**Disproved-with-nuance** · `unverified-novel`. Checked the sharpness statement and searched for exact values on P(5k,k), including P(20,4). Theorem 2 of Mathematics 11 (2023), 2271 restates bounds. The searches found no earlier even-step classification and may miss unindexed work. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Rainbow.counterexample`, `Rainbow.classification`, `Rainbow.exactValue`, `Rainbow.infinite`.

- [`Basis.lean`](lean/Basis.lean) Defines the graph, allowed color sets and weight of a rainbow dominating function.
- [`Lower.lean`](lean/Lower.lean) Uses regular column runs and their boundary constraints to sharpen the lower bound.
- [`Construction.lean`](lean/Construction.lean) Builds the candidate labelings from periodic columns and boundary blocks.
- [`Answer.lean`](lean/Answer.lean) Matches the bounds and extracts the infinite counterexample families.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/rainbow-domination-fivefold-petersen
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
