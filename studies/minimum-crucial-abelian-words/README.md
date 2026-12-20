# Minimum lengths of crucial abelian power-free words

For k ≥ 4 and alphabet size n ≥ 100k² the shortest crucial word avoiding abelian kth powers has length k²(n−1)−k−1. The proof bounds the total deficit of rare letters and gives a matching construction.

The word uses all n letters, avoids the power internally and creates one after every single-letter right extension. The sufficient alphabet-size threshold need not be optimal. This is the minimum-length question, distinct from the rare-letter conjecture.

## Problem and status

A. Glen, B. V. Halldórsson, S. Kitaev. Discrete Mathematics & Theoretical Computer Science 12(5) (2010), 83–96. [Conjecture 1, p. 94](https://dmtcs.episciences.org/articles/513/download#page=12). [DOI 10.46298/dmtcs.513](https://doi.org/10.46298/dmtcs.513).

**Proved** · `unverified-novel`. The source gives the upper bound in Theorem 11. Avgustinovich et al. (DOI 10.1016/j.dam.2009.11.010) restate the same conjecture and prove a weaker lower bound. Searches for the title, authors and minimal lengths located no earlier full proof. The prior ProbXiv check covered only its web index. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Minimum.lean) is the starting point for the formalization. The main results are `Minimum.glen_halldorsson_kitaev`, `Minimum.explicit_minimum`, `Minimum.lower_bound`, `Minimum.construction`.

- [`Words.lean`](lean/Words.lean) Defines abelian powers and the crucial-word minimum using actual factors.
- [`Lower.lean`](lean/Lower.lean) Combines the multiplicity and deficit estimates into the minimum-length lower bound.
- [`Minimum.lean`](lean/Minimum.lean) Checks the construction and proves attainment together with the eventual equality.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/minimum-crucial-abelian-words
```

The verifier treats Lean warnings as errors and replays all 19 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
