# Shortest overlap-free binary words with a prescribed number of periods

For every p ≥ 3 the shortest overlap-free binary word with p nontrivial periods has length (34·4^(p−3)+2)/3. The only minimizers are the proposed word and its complement.

The stronger minimization also permits the whole word to be an overlap and asks only for at least p nontrivial periods. The trivial full-length period is excluded.

## Problem and status

D. Gabric, N. Rampersad, J. Shallit. International Journal of Foundations of Computer Science 32 (2021), 597–614. [Section 6, Remark 22 on p. 16 of the author copy](https://socs.uoguelph.ca/~dgabric/papers/PeriodInequality.pdf#page=16). [DOI 10.1142/S0129054121410094](https://doi.org/10.1142/S0129054121410094).

**Proved** · `unverified-novel`. Compared the author copy with Remark 21 in the earlier preprint and checked follow-up work on periods of overlap-free words. No earlier proof of optimality was located in the records reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Borders.journal`, `Borders.full`, `Borders.exact_class`.

- [`Words.lean`](lean/Words.lean) Defines the word and period conditions.
- [`Lower.lean`](lean/Lower.lean) Derives the lower bound.
- [`Classify.lean`](lean/Classify.lean) Classifies equality in the bound.
- [`Journal.lean`](lean/Journal.lean) Restates optimality for the proposed recursive words.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/shortest-binary-period-words
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
