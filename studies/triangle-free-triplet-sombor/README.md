# The triplet Sombor maximum for triangle-free graphs

Among triangle-free graphs on n ≥ 4 vertices, the balanced complete bipartite graph uniquely maximizes the triplet Sombor index up to isomorphism. The conclusion allows disconnected competitors.

Connected triples are unordered and use vertex degrees in the ambient graph. A more general bound uses a cap on the sum of degrees at the ends of each edge and characterizes equality. The nonbipartite case admits a stronger estimate for n ≥ 5.

## Problem and status

X. Ding, X. Zuo, A. Jahanbani. MATCH Communications in Mathematical and in Computer Chemistry 98(1) (2027), 457–476, online 26 November 2026. [On the Triplet Sombor Index: Corrections and Extremal Results, Conjecture 2 on pp. 475–476](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19). [DOI 10.46793/match.98-1.46726](https://doi.org/10.46793/match.98-1.46726).

**Proved** · `unverified-novel`. Checked the conjecture and the journal issue date against the earlier online publication date. The authors report finite checks up to order ten for triangle-free graphs and 120 for complete bipartite graphs. Searches for the index and extremal family located no prior general proof in the material checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Triple.answer`, `Triple.result`, `Triple.maximum`, `Triple.sharp`, `Triple.refined`, `Triple.nonBipartite`.

- [`Triples.lean`](lean/Triples.lean) Defines the index directly on connected induced triples.
- [`Wedge.lean`](lean/Wedge.lean) Shows that counting triples by their centers preserves the sum.
- [`Bound.lean`](lean/Bound.lean) Proves the refined inequality under an edge degree-sum cap.
- [`Answer.lean`](lean/Answer.lean) Specializes the result to the connected graph conjecture.
- [`Canonical.lean`](lean/Canonical.lean) Identifies equality by isomorphism to the balanced complete bipartite graph.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/triangle-free-triplet-sombor
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
