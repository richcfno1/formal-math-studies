# Reduced denominators and numerator reversal for leafed cycles

The conjectured denominator of the Laplacian cone series is reduced, but the proposed numerator reversal fails at every stated cycle length. An exact reversal identity replaces it.

The cycle has length 2ᵏ for k ≥ 2. The proof starts from the integer points of the Laplacian cone and proves the series identity throughout the open unit disk. Reversal appends exactly one zero, using the proved numerator degree k·2ᵏ⁻¹ − 1.

## Problem and status

Benjamin Braun, Robert Davis, Jessica Doering, Ashley Harrison, Jenna Noll, Clifford Taylor. INTEGERS 13 (2013), A41. [Compositions Constrained by Graph Laplacian Minors, Conjecture 7.1 on p. 20](https://math.colgate.edu/~integers/n41/n41.pdf#page=20).

**Disproved-with-nuance** · `unverified-novel`. Checked the displayed formula and searched for the leafed-cycle denominator and reversal conjecture. Earlier character methods and generating functions for these cones provide context. The search located no prior resolution of both claims and had limited coverage of related terminology. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Leafed.lean) is the starting point for the formalization. The main results are `Leaf.conjecture`, `Leaf.refuted`, `Leaf.represents`, `Leaf.no_cancel`, `Leaf.degree_complex`, `Leaf.true_relation`.

- [`Inversion.lean`](lean/Inversion.lean) Identifies admissible integer points with nonnegative vectors satisfying a congruence.
- [`ConeSum.lean`](lean/ConeSum.lean) Evaluates the convergent series by a roots-of-unity filter.
- [`Poles.lean`](lean/Poles.lean) Rules out cancellation at the candidate denominator roots.
- [`Leafed.lean`](lean/Leafed.lean) Proves uniqueness, the corrected reversal and failure of the proposed formula.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/leafed-cycle-numerator-reversal
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
