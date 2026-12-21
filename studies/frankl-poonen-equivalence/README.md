# Frankl's half bound and Poonen's strict-majority conjecture

**Partial result.** The theorem `StrictMajority.frankl_iff_poonen` proves that the following two universal assertions are equivalent. The truth of each assertion remains open in this study.

* **Frankl.** Every finite union-closed family with a nonempty member has a point in at least half of its members.
* **Poonen.** Every nonempty finite separating union-closed family on its support is either the full power set or has a point in strictly more than half of its members.

The formulations are from Bruhn and Schaudt, *The journey of the union-closed sets conjecture*, [Section 1, p. 1](https://arxiv.org/pdf/1309.3297#page=1) and [Conjecture 14, Section 4, p. 14](https://arxiv.org/pdf/1309.3297#page=14). Conjecture 15 about a unique abundant point is a different assertion.

A column records the membership of one point across the rows. A separating family has distinct columns. For arbitrary nonempty union-closed families, `Bound.patterns` proves that **assuming Frankl's conjecture**, the only families with no strict majority consist of all unions of the blocks of identical used columns. For example, on two inseparable points the empty set and the pair form the two rows. Each unused point stays absent.

## What is checked

All names below are in the `StrictMajority` namespace. [The proof guide](writeup/main.md) gives the argument and its relation to previous work.

| Lean files | Result |
| --- | --- |
| [Products](lean/Products.lean), [Boxes](lean/Boxes.lean) | `Bound.transfer` and `Bound.mix` pass a frequency bound to an average over maximum-size classes of a compatible cover. |
| [Shuffles](lean/Shuffles.lean), [Cover](lean/Cover.lean) | `Bound.shuffle` uses a block for every permutation to control all products involving at least two positions. |
| [Blanks](lean/Blanks.lean), [Strict](lean/Strict.lean) | `blank_gap` and `Bound.strict` add one empty symbol after enough repetitions. |
| [Signs](lean/Signs.lean), [Projection](lean/Projection.lean) | `Decrease` and `Bound.projection` turn a strict drop in a logarithmic size bound into a strict majority, assuming Frankl. |
| [Consequences](lean/Consequences.lean) | `single_decrease` and `pair_decrease` check the signs for one minority column and for two negatively correlated balanced columns. |
| [Equality](lean/Equality.lean) | `equality_patterns`, `equality_cube` and `Poonen.bound` prove the induction and the converse. |
| [Main](lean/Main.lean) | `Bound.balanced`, `Bound.pairLower`, `Bound.patterns` and `frankl_iff_poonen` assemble the implications. |

Rows are Boolean functions on a finite type and are counted once. Closure requires binary unions. The empty row is optional. The empty family is excluded in the equality classification. On an empty support the only nonempty family is the one-row power set. Integer inequalities use cross multiplication, and all logarithms used in comparisons have positive arguments.

## Prior work and scope

The projection criterion follows from [Mira's random-family inequality (2)](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/random-families.md). This proof directly implements a finite version of [the permuted product construction](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/nonattainment.md). The transfer and box-counting code adapts material from [PR 135](https://github.com/richcfno1/formal-math-studies/pull/135) under a separate namespace. There are no imports from that PR. The present application uses the two-column test and an induction that tracks identical columns.

The literature search through 20 December 2026 is described in [metadata.json](metadata.json). Access to some indexes was limited. This is a formalization for review with no claim of priority or peer review.

## Verification

Use the repository's Lean toolchain and the Mathlib revision pinned in [metadata.json](metadata.json). From the repository root with the built Mathlib checkout selected by `MATHLIB_DIR`, run

```sh
python -B tools/verify_study.py studies/frankl-poonen-equivalence
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the definitions, checks all theorem statements and reports their dependencies. It also tests the one-point cube, repeated columns and a strict majority. See the [build log](verification/verification.txt) and the [audit log](verification/audit.txt).

A separate [Nanoda run](verification/nanoda.json) checked all 64 named theorems exported from `Main`, totaling 18,516 declarations including dependencies. The record includes tool hashes, source hashes, the list of targets, the checker configuration and its output. The optional check uses `leanexport` and `nanoda_bin` separately from the repository verifier.
