# A sharp packing bound for quasi-total Roman domination

The domination and total domination numbers sum to at most the quasi-total Roman number plus the standard packing number, with a sharp coefficient. The printed alternative condition fails on trees.

The main theorem assumes a finite simple graph without isolated vertices and a packing with pairwise disjoint closed neighborhoods. The printed definition instead requires pairwise intersections. Under that reading the claimed inequality fails by an unbounded margin even on connected trees.

## Problem and status

A. Cabrera Martínez, J. C. Hernández-Gómez, J. M. Sigarreta. Mathematics 9 (2021), 2823. [On the Quasi-Total Roman Domination Number of Graphs, final conjecture in §3 on p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-02823/article_deploy/mathematics-09-02823.pdf#page=10). [DOI 10.3390/math9212823](https://doi.org/10.3390/math9212823).

**Nuanced** · `unverified-novel`. Compared the printed condition with Theorem 1 and Lemma 2 and searched for the packing conjecture and results on coronas. Theorem 12 imposes extra graph hypotheses. No prior resolution for all isolate-free graphs was found in the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Inequality.lean) is the starting point for the formalization. The main results are `Roman.standard`, `Roman.covers`, `Roman.tight`, `Roman.literalFailure`, `Roman.unbounded`.

- [`Parameters.lean`](lean/Parameters.lean) Defines the domination parameters and both candidate neighborhood conditions.
- [`Covers.lean`](lean/Covers.lean) Constructs open and closed covers together with a disjoint-neighborhood packing.
- [`Inequality.lean`](lean/Inequality.lean) Uses the covers to prove the standard inequality for every admissible graph.
- [`Sharp.lean`](lean/Sharp.lean) Verifies sharpness and the failures for the printed definition.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/quasi-total-roman-packing
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
