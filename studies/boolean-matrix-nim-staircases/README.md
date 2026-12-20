# Pairing strategies in the Boolean matrix deletion game

Even upper triangular staircases have Grundy value zero. The proof characterizes valid fixed pairing strategies on general Boolean matrices and establishes uniqueness on these staircases.

A legal move deletes a row or column containing a one in the remaining matrix. The conjecture applies to even sizes n ≥ 2 with the diagonal included. Uniqueness concerns fixed same-side pairings and does not classify every winning strategy or the odd-order values.

## Problem and status

Stephen J. Curran, Stephen C. Locke, Richard M. Low. INTEGERS 23 (2023), G4. [A Variant of Nim Played on Boolean Matrices, Conjecture 1 on p. 4](https://math.colgate.edu/~integers/xg4/xg4.pdf#page=4). [DOI 10.5281/zenodo.8174520](https://doi.org/10.5281/zenodo.8174520).

**Proved** · `unverified-novel`. Checked the game rules, Remark 1 and Conjecture 1. Searches by title, Boolean matrix deletion and staircase Grundy values found no prior general solution. The source audit records limited coverage and a rate-limited citation request. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Triangle.lean) is the starting point for the formalization. The main results are `MatrixNim.conjecture_one`, `MatrixNim.local_iff`, `MatrixNim.ferrers_criterion`, `MatrixNim.unique_defense`, `MatrixNim.trim_value`.

- [`Matrix.lean`](lean/Matrix.lean) Defines the Grundy value and proves invariance under pruning zero lines.
- [`Defense.lean`](lean/Defense.lean) Proves the local test for a pairing strategy and its sufficiency for zero value.
- [`Triangle.lean`](lean/Triangle.lean) Verifies adjacent pairs on each even staircase.
- [`Unique.lean`](lean/Unique.lean) Shows that a valid fixed pairing on these boards is forced.
- [`Structure.lean`](lean/Structure.lean) Gives a criterion for such pairings on Ferrers matrices.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/boolean-matrix-nim-staircases
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
