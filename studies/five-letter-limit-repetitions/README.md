# Exact sets of limit repetitions in five-letter Dejean words

Two infinite words attain exactly 45 and 46 distinct factors of exponent 5/4. The first has one limit repetition of period 40. Every other limit repetition has period four.

The counts distinguish contents, even when a factor occurs repeatedly. Both witnesses avoid larger exponents at every length. The separate computational lower bound in Fact 4.6 is outside this result.

## Problem and status

G. Badkobeh, M. Crochemore, M. Rao. RAIRO – Theoretical Informatics and Applications 48 (2014), 419–430. [Conjecture 4.7, p. 427](https://www.numdam.org/item/ITA_2014__48_4_419_0.pdf#page=9). [DOI 10.1051/ita/2014017](https://doi.org/10.1051/ita/2014017).

**Proved** · `unverified-novel`. Checked the journal article, the earlier version (Conjecture 1), and searches in English and French for limit repetitions, five letters, LR(5), 45 and 46. No earlier resolution of these two existence claims surfaced. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Five.lean) is the starting point for the formalization. The main results are `Five.journal`, `Five.conjecture_4_7`, `Five.witnesses`.

- [`Five/Paper.lean`](lean/Five/Paper.lean) Relates the original prefix and occurrence predicates to least periods.
- [`Five/Checks.lean`](lean/Five/Checks.lean) Checks local constraints on the coded blocks.
- [`Five/Long.lean`](lean/Five/Long.lean) Handles matches extending past the finite checks.
- [`Five.lean`](lean/Five.lean) States both exact factor sets and the original two existence claims.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/five-letter-limit-repetitions
```

The verifier treats Lean warnings as errors and replays all 102 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
