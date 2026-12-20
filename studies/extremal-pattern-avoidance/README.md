# Extremal pattern avoidance on every finite alphabet

An infinite family of patterns of avoidability index three admits extremal avoiding words on every finite nonempty alphabet. Starting from the least letter, the nonchalant algorithm reaches such a word and halts.

The pattern is XYYZ₁…ZqX with q ≥ 1. Under the printed convention distinct variables receive distinct nonempty words. The proof also handles nonerasing substitutions allowing coincident images, with a different terminal length.

## Problem and status

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Conjectures 15 and 16, p. 12, with the occurrence convention on p. 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=12).

**Disproved** · `unverified-novel`. Searched for extremal pattern avoidance, nonchalant algorithms and the two conjectures. Prior results on squarefree words, a separate finiteness question and patterns with one repeated variable differ from this family. No previous disproof of the paired assertions was located. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Patterns.lean) is the starting point for the formalization. The main results are `Patterns.journal`, `Patterns.unrestricted`, `Patterns.obstruction_family`, `Patterns.cap_formula`.

- [`Meaning.lean`](lean/Meaning.lean) Equates morphic pattern occurrence with the family-specific factorization.
- [`Binary.lean`](lean/Binary.lean) Establishes the obstruction on two letters used to determine the avoidability index.
- [`Greedy.lean`](lean/Greedy.lean) Proves the forced prefix trajectory from the least symbol.
- [`Patterns.lean`](lean/Patterns.lean) Derives the terminal lengths and both refutations under each convention.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/extremal-pattern-avoidance
```

The verifier treats Lean warnings as errors and replays all 16 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
