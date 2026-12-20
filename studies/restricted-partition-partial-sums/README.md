# Partial sums in restricted partition polynomials

The partial-sum test for indexed terms holds in all bases above two and fails in base two for tuples of length at least two. Collecting equal monomials imposes a separate exponent condition.

The study treats indexed summands and actual coefficient sums on the right of (66). The prefix optimization concerns preselected tests. The generating-function identity itself is assumed as context.

## Problem and status

Karl Dilcher, Larry Ericksen. Journal of Integer Sequences 22 (2019), Article 19.3.2. [Polynomial Analogues of Restricted b-ary Partition Functions, pp. 19–20, conjecture before Example 24, equations (66) and (70)](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dilcher/dilcher44.pdf#page=20).

**Disproved-with-nuance** · `unverified-novel`. Checked the archived source analysis and searched for the authors, restricted b-ary partitions and partial sums. The carry criterion is classical (Dickson, Lemma 22 in the source). No earlier full classification was located. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `PartialSums.dilcherEricksen`, `PartialSums.indexed_iff`, `PartialSums.singleEntry`, `PartialSums.parameterClassification`, `PartialSums.schedule_iff`.

- [`Journal.lean`](lean/Journal.lean) Translates the weighted summand constraint and isolates the binary exception.
- [`Support.lean`](lean/Support.lean) Characterizes when collecting exponent vectors preserves the term test.
- [`Spacing.lean`](lean/Spacing.lean) Determines which schedules of prefix tests detect carries.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/restricted-partition-partial-sums
```

The verifier treats Lean warnings as errors and replays all 16 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
