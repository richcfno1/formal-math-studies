# The second triplet Sombor value and a prescribed vertex degree

Among trees on n ≥ 6 vertices other than the path, the unique minimizer is the spider with legs 1, 1 and n−3. Prescribing maximum degree D gives a spider with D−1 unit legs and one leg of length n−D.

The prescribed maximum degree ranges from 3 through n−3. Uniqueness is up to graph isomorphism. The connected-graph result extends the tree comparison.

## Problem and status

X. Ding, X. Zuo, A. Jahanbani. MATCH Communications in Mathematical and in Computer Chemistry 98 (2027), 457–476, online 26 November 2026. [Conjecture 3, p. 476](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=20). [DOI 10.46793/match.98-1.46726](https://doi.org/10.46793/match.98-1.46726).

**Proved** · `unverified-novel`. Checked Conjecture 3 and the preceding work on the triplet Sombor index by Sultan, Shaveisi and Edalatzadeh. No prior resolution was located in the records reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Spider.answer`, `Spider.ranking`, `Spider.connectedSecond`.

- [`Model.lean`](lean/Model.lean) Defines the graph model.
- [`Triples.lean`](lean/Triples.lean) Describes the contributions of triples.
- [`Answer.lean`](lean/Answer.lean) Collects the extremal and ranking statements.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/triplet-sombor-spiders
```

The verifier treats Lean warnings as errors and replays all 19 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
