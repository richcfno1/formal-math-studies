# The exact minimum of a four-variable Jacobsthal–Tverberg sum

The four-variable alternating floor sum is at least −3⌊m/3⌋ for all positive moduli m. The proof determines the exact minimum and all extremizing tuples, improving the proposed bound by one for m > 1 congruent to 1 modulo 3.

The four inputs and the inclusive upper summation limit range independently from 0 to m−1. Repeated inputs retain distinct positions. The related equality question in Conjecture 17 is treated only in dimension four.

## Problem and status

T. Thanatipanonda, E. Wong. Journal of Integer Sequences 21 (2018), Article 18.1.8. [Unnumbered lower-bound conjecture before Theorem 15, Section 4, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL21/Wong/wong7.pdf#page=15).

**Proved** · `unverified-novel`. Searched the title, authors, Jacobsthal and Tverberg floor sums and Conjecture 17. Theorem 15 of the source gives a weaker estimate. No prior proof of the separate four-variable assertion was found in the accessible results. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Four.lean) is the starting point for the formalization. The main results are `Floors.four_conjecture`, `Floors.sharp_bound`, `Floors.attained`, `Floors.thirds`.

- [`Differences.lean`](lean/Differences.lean) Encodes the alternating floor sum using forward differences.
- [`Classify.lean`](lean/Classify.lean) Classifies equality cases by the five step sizes including the summation length.
- [`Four.lean`](lean/Four.lean) Expands the sixteen subset terms and proves the sharp bound and attainment.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/four-variable-floor-sums
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
