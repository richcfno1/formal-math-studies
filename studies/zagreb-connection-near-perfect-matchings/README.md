# The second Zagreb connection index near a perfect matching

For trees of order 2m + r with matching number at least m ≥ 4 and r = 1 or 2, the maximum is (m−1)(m+r−1)(m+r+1). The unique maximizing tree has m−1 two-edge arms and r+1 direct leaves.

Only the explicitly numbered cases n − 2m = 1 and 2 are proved here. The general three-candidate assertion had already been disproved for n − 2m = 5. The examples (10,4) and (12,5) were already reported in the original article.

## Problem and status

Xia Wang, Lingping Zhong, Guoqing Ding. Ars Combinatoria 164 (2025), 117–131. [On Maximum Zagreb Connection Indices for Trees with Fixed Matching Number, Conjecture 3.1(1)–(2) on p. 128 and Figure 10](https://combinatorialpress.com/article/ars/volume%20164/on-maximum-zagreb-connection-indices-for-trees-with-fixed-matching-number.pdf#page=12). [DOI 10.61091/ars164-07](https://doi.org/10.61091/ars164-07).

**Proved** · `unverified-novel`. Checked the two special orders against the paper's examples and the public counterexample at (17,6). Searches under second Zagreb connection index, second leap Zagreb index and fixed matching number found no earlier complete proof for these two orders among the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [LuminaBench, Counterexample to the general Zagreb tree conjecture, 2 December 2026](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/zagreb-tree) The counterexample has n = 17 and m = 6. It leaves both special-order statements considered here undecided.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Sharp.lean) is the starting point for the formalization. The main results are `Zagreb.first`, `Zagreb.second`, `Zagreb.classification`, `Zagreb.rigid`.

- [`Journal.lean`](lean/Journal.lean) Encodes the printed index, matching hypothesis and equality tree.
- [`Triples.lean`](lean/Triples.lean) Expresses the index using products along the relevant paths.
- [`Gap.lean`](lean/Gap.lean) Derives the upper estimate using the matching constraint.
- [`Rigidity.lean`](lean/Rigidity.lean) Forces the equality structure of an extremal tree.
- [`Sharp.lean`](lean/Sharp.lean) Proves the sharp bound and uniqueness for the two requested orders.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/zagreb-connection-near-perfect-matchings
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
