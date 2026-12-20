# Arbitrarily long S-crucial square-free permutations

For every n ≥ 77 congruent to 5 modulo 8 there is a square-free permutation in which inserting any new rank into any gap creates a square.

A square compares the relative orders of adjacent blocks of width at least two. The proof checks all insertion gaps, including gaps 2 and n−2. The arithmetic progression establishes unbounded lengths without classifying every attainable length.

## Problem and status

I. Gent, S. Kitaev, A. Konovalov, S. Linton, P. Nightingale. Journal of Integer Sequences 18 (2015), Article 15.6.5. [Conjecture 10, Section 4, p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kitaev/kitaev10.pdf#page=16).

**Proved** · `unverified-novel`. Reviewed the original conjecture and searched for S-crucial square-free permutations. Valyuzhenich (DOI 10.1016/j.dam.2026.03.046) corrects the earlier four-position test and leaves the full problem open. Bicrucial constructions only handle the ends. No prior all-gap construction was found. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Super.lean) is the starting point for the formalization. The main results are `Super.journal`, `Super.family`, `Super.all_insertions`.

- [`Super/Basic.lean`](lean/Super/Basic.lean) Defines pattern equality, squares and insertion of a fresh rank.
- [`Super/Glue.lean`](lean/Super/Glue.lean) Proves that joining the end patterns to the inner permutation preserves square-freeness.
- [`Super.lean`](lean/Super.lean) Builds the infinite family and establishes the obstruction at every insertion gap.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/supercrucial-square-free-permutations
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
