# Repeated blocks in square-root continued fractions

For central quotient a−1, the blocks (1,m,2m+1) work for every positive m and every repetition count. A continuant criterion classifies admissible blocks and their radicands.

The counterexamples retain the flanking ones in Theorem 5 and satisfy the quadratic-family and least-period requirements. If repetition instead covers the entire wing without these ones, a separate obstruction applies for a ≥ 8.

## Problem and status

A. S. Nimbran, P. Levrie. Journal of Integer Sequences 26 (2023), Article 23.2.8. [Patterns in Continued Fractions of Square Roots, conjecture following Theorem 5 on p. 12, with the family convention on p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=12).

**Disproved-with-nuance** · `unverified-novel`. Reviewed the source discussion and searched for Nimbran and Levrie, repeated blocks and the central quotient. No previous resolution was identified. Section 6 changes the center. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Strings.lean) is the starting point for the formalization. The main results are `Center.refutation`, `Center.mixed_family`, `Center.classify`, `Center.bare_impossible`.

- [`Strings.lean`](lean/Strings.lean) Constructs positive three-digit blocks and refutes the uniqueness conjecture.
- [`Templates.lean`](lean/Templates.lean) Classifies repetitions using the block matrix and identifies the unique progression parameter.
- [`Bare.lean`](lean/Bare.lean) Rules out the alternative whole-wing powers for large initial quotients.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/square-root-period-blocks
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
