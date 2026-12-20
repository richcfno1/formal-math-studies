# A sharp counterexample on rare letters in crucial words for abelian powers

A length-188 word on four letters avoids abelian seventh powers, but every right extension creates one. Three letters other than the last in completion order occur fewer than 49 times, and both the first failing exponent and its shortest witness are certified.

Letters are ordered by the least width of a completing suffix. The example is internally power-free and each completing width is unique. The lower bounds allow weakly crucial words and arbitrary alphabet sizes.

## Problem and status

S. Avgustinovich, A. Glen, B. V. Halldórsson, S. Kitaev. Discrete Applied Mathematics 158 (2010), 605–607. [Conjecture 2, Section 3, p. 607](https://bioinformatics.ru.is/papers/DAM_CrucialWords.pdf#page=4). [DOI 10.1016/j.dam.2009.11.010](https://doi.org/10.1016/j.dam.2009.11.010).

**Disproved** · `unverified-novel`. Searched for crucial words, abelian powers and the rare-letter condition and reviewed the study’s OpenAlex citation screen. Searches primarily returned the source and related length questions. No earlier resolution of Conjecture 2 appeared, subject to the limits of citation-title screening. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Crucial.lean) is the starting point for the formalization. The main results are `Crucial.refutation`, `Crucial.journal`, `Crucial.minimum`, `Crucial.sharp`.

- [`Crucial/Words.lean`](lean/Crucial/Words.lean) Defines abelian powers, completion widths, crucial words and the rare-letter failure predicate.
- [`Crucial/Witness.lean`](lean/Crucial/Witness.lean) Checks the explicit word and each of its four unique completions.
- [`Crucial.lean`](lean/Crucial.lean) Reconciles the reading direction and combines the counterexample with the minimality argument.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/rare-letters-crucial-words
```

The verifier treats Lean warnings as errors and replays all 7 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
