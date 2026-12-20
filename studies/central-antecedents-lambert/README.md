# Lambert W and the classification of central antecedents

Barry’s Catalan–Riordan central coefficients agree with the Lambert W formula. A full classification over the rational formal series gives one antecedent per prescribed nonzero constant whenever the target has constant term one.

All coefficient identities are formal over the rationals. The printed ratio has a zero denominator at (m,n)=(0,1), where direct extraction gives −1. The classification also covers series of constant term zero.

## Problem and status

Paul Barry. Journal of Integer Sequences 23 (2020), Article 20.8.3. [On the Central Antecedents of Integer (and Other) Sequences, Conjecture 14 on p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL23/Barry/barry444.pdf#page=12).

**Proved** · `reproof`. Checked the journal reference and indexed ProbXiv record of a prior Lagrange-inversion solution. The record frames the standard case m ≥ 2. This study also handles small parameters and classifies all preimages. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [ProbXiv, solution record for On the Central Antecedents of Integer (and Other) Sequences, 17 August 2026](https://probxiv.com/problems/on-the-central-antecedents-of-integer-and-other-sequences) Prior Lagrange–Bürmann proof of the Lambert W identity.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/BarryResult.lean) is the starting point for the formalization. The main results are `Barry.conjecture14`, `Barry.shifted_transfer`, `Barry.printed_formula`, `Barry.unit_classification`, `Barry.nonunit_classification`, `Barry.barry_classification`.

- [`Lagrange.lean`](lean/Lagrange.lean) Proves the change of variable formula for inverse series and diagonal extraction.
- [`Classification.lean`](lean/Classification.lean) Inverts the central map for a fixed nonzero constant and treats zero constants separately.
- [`BarryResult.lean`](lean/BarryResult.lean) Identifies the Catalan and Lambert coefficient extractions and characterizes the antecedents of each target.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/central-antecedents-lambert
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)
