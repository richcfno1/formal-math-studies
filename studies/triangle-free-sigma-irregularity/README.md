# Maximum total sigma irregularity in triangle-free graphs

Every connected triangle-free maximizer of total sigma irregularity is complete bipartite. After exclusion of all complete bipartite graphs the maximizers for n ≥ 10 have one missing cross-edge and optimal part sizes.

The objective sums squared degree differences over all unordered vertex pairs. The main result covers connected graphs of order at least two. The additional optimization excludes the whole complete bipartite family.

## Problem and status

S. Filipovski, D. Dimitrov, M. Knor, R. Škrekovski. Ars Mathematica Contemporanea 26 (2026), #P4.01. [Conjecture 6.1, p. 11](https://amc-journal.eu/index.php/amc/article/download/3268/2206#page=11). [DOI 10.26493/1855-3974.3268.60f](https://doi.org/10.26493/1855-3974.3268.60f).

**Proved** · `unverified-novel`. Reviewed the journal statement and searched for total sigma irregularity and triangle-free graphs. Proposition 3.3 addresses the complete bipartite class. The nearby ratio result of Cambie and Chang concerns a different conjecture. No prior solution to 6.1 surfaced in the indexed sources. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Literal.lean) is the starting point for the formalization. The main results are `Irregularity.literal`, `Irregularity.conjecture`, `Irregularity.runner_up`.

- [`Stability.lean`](lean/Stability.lean) Bounds the loss in total irregularity from missing cross-edges.
- [`Extrema.lean`](lean/Extrema.lean) Characterizes the extremizers with and without complete bipartite graphs.
- [`Literal.lean`](lean/Literal.lean) Expresses the extremal statement in terms of the unordered-pair sum.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/triangle-free-sigma-irregularity
```

The verifier treats Lean warnings as errors and replays all 7 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
