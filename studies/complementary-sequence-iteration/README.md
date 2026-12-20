# Unbounded iteration counts for complementary sequences

A single strictly increasing omitted sequence defeats Wu’s proposed iteration bound simultaneously for all positive integer exponents. A stronger construction can dominate any prescribed function while realizing successive first hitting times 2, 3, 4, … .

The counts measure the first time the iterate reaches the desired complementary value. The example has gaps tending to infinity. A separate theorem treats an additional convexity assumption.

## Problem and status

C. W. Wu. INTEGERS 25 (2025), A95. [Algorithms for Complementary Sequences, Conjecture 2 on p. 18 and Algorithm 1 on p. 4](https://math.colgate.edu/~integers/z95/z95.pdf#page=18).

**Disproved** · `unverified-novel`. Checked the citation notes and searched Wu, complementary sequences and fixed point iteration. The trureturing result on pyramidal numbers addresses Conjecture 1. No earlier resolution of Conjecture 2 was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Counterexample.lean) is the starting point for the formalization. The main results are `Wu.refute`, `Wu.universal`, `Wu.exact_window`, `Wu.convex_wu`.

- [`Window.lean`](lean/Window.lean) Calculates exact stopping times from a finite affine window in the omitted sequence.
- [`Counterexample.lean`](lean/Counterexample.lean) Produces one sequence violating every proposed exponent bound.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/complementary-sequence-iteration
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
