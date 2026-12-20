# Gap-vertex numbers of generalized Petersen graphs

The gap-vertex number is four for P(3,1) and P(6,2), two when n is even and k odd, and three in every other case.

The parameters are integers with n ≥ 3 and 1 ≤ k < n/2. Colors are ranges of labels over open neighborhoods. Every edge must connect different colors, and translating all labels by one preserves every range.

## Problem and status

Sundarrajan R., Murugan V.. Ars Combinatoria 168 (2026), 123–137. [Gap-vertex labellings of generalized Petersen graphs, Conjecture 4.1](https://doi.org/10.61091/ars168-08).

**Proved** · `reproof`. Reviewed the journal record and the earlier public classification by Troy Valiyaparampil. The index of the earlier work explicitly reports the complete solution. This separate formalization combines periodic words and modular slope estimates. No priority claim is made. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Troy Valiyaparampil, The Gap-Vertex Number of Generalized Petersen Graphs, proof and Lean archive v1.0.0 (1 December 2026)](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0) Earlier full-range solution of Conjecture 4.1.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `GP.solution`, `GP.classification`, `GP.equivalent`, `GP.large`, `GP.stepTwo`, `GP.reflected`.

- [`Petersen.lean`](lean/Petersen.lean) Defines the three edge tests and proves equivalence of zero-based and one-based labelings.
- [`Arithmetic.lean`](lean/Arithmetic.lean) Finds simultaneous modular strides for the large nonspecial parameter range.
- [`Step.lean`](lean/Step.lean) Handles step two by extending periodic witnesses and transfers to 2k+1=n.
- [`Answer.lean`](lean/Answer.lean) Combines the lower bounds and all constructions into the exact classification.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/generalized-petersen-gap-labeling
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)
