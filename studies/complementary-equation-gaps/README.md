# Index gaps and rigidity in a complementary equation

The occurrence indices have gaps 1 through 5 and admit no eventual linear recurrence in characteristic zero. The complementary equation’s first sequence itself has gaps 6, 7 and 8.

The printed gap formula uses the values of a, while the surrounding discussion concerns the indices r where aₙ=7n+4. The formal proof distinguishes these sequences and also controls discrepancy in progressions with step prime to three.

## Problem and status

Clark Kimberling, P. J. C. Moses. Journal of Integer Sequences 24 (2021), Article 21.3.3. [Complementary Equations with Advanced Subscripts, §4, Conjecture 8 and equation (10), p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9).

**Nuanced** · `reproof`. Compared the journal statement and the study’s prior-art record. That record identifies Section 8.1 of Gupta's preprint as resolving both readings. The Zenodo PDF was inaccessible during this follow-up. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Naitik Gupta, Gap Frequencies in a Complementary Sequence of Kimberling and Moses, §8.1 (13 December 2026)](https://zenodo.org/records/25172515/files/Gap-Frequencies.pdf) Previous resolution of the gap and recurrence question, including the two readings.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/KM.lean) is the starting point for the formalization. The main results are `Complementary.conjecture8_indices`, `Complementary.printed_gaps`, `Complementary.printed_false`, `Complementary.affine_rigidity`, `Complementary.all_bases`, `Complementary.arithmetic`.

- [`Equation.lean`](lean/Equation.lean) Constructs the increasing complementary sequences satisfying the defining equation.
- [`Affine.lean`](lean/Affine.lean) Proves rigidity of affine subsequences of the indicator.
- [`KM.lean`](lean/KM.lean) Derives both gap statements and the uniform arithmetic-progression estimate.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/complementary-equation-gaps
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
