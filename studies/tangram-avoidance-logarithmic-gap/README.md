# The logarithmic gap in tangram avoidance

The difference between the minimum admissible alphabet size and log₂ k tends to positive infinity. In particular no additive constant bounds this difference above for every positive cut budget k.

Each cut leaves nonempty consecutive pieces whose permutation can form two equal words. The negative answer to Problem 1 and the interleaving lemma are formalized. The additional upper bound and second-order asymptotic in the exposition rely on two external existence lemmas and are outside the Lean claim.

## Problem and status

M. Dębski, J. Grytczuk, B. Pawlik, J. Przybyło, M. Śleszyńska-Nowak. Annals of Combinatorics 29 (2025), 905–920. [Problem 1, Section 5](https://doi.org/10.1007/s00026-024-00736-9).

**Disproved** · `unverified-novel`. Reviewed the journal question and arXiv:2407.03819 and searched the title, cut number, logarithmic gap and Problem 1. Ochem and Pierron settle the fixed k = 4 case. No previous solution of the additive-constant problem was located. Some problem databases were available only through indexed excerpts. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Tangrams.lean) is the starting point for the formalization. The main results are `Tangrams.problem1_false`, `Tangrams.divergence`, `Tangrams.three_logs`, `Tangrams.interleave`.

- [`Cuts.lean`](lean/Cuts.lean) Defines admissible alphabets, cut-number avoidance, the logarithm and the source question.
- [`Tangrams.lean`](lean/Tangrams.lean) Proves the quantitative obstruction and negates the constant-gap upper bound.
- [`Interleave.lean`](lean/Interleave.lean) Combines two avoidance assumptions on complementary ranges of lengths.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/tangram-avoidance-logarithmic-gap
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
