# Critical positions of remoteness eighteen in exact slow Nim

For moves on four piles, a position with eleven nonempty piles is 18-critical and has total 76, attaining the excluded endpoint. Adding empty piles gives further counterexamples.

The source quantifies over 0 < k < n. Each move removes one token from exactly k distinct nonempty piles. The lower weight bound and height bound hold generally, and the proof gives the replacement upper bound km + (k−1)m.

## Problem and status

V. Gurvich, D. Martynov, V. Maximchuk, M. Vyalyi. INTEGERS 24 (2024), #G1. [Conjecture 1, p. 18](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18).

**Disproved-with-nuance** · `unverified-novel`. Checked the journal statement and subsequent work on exact slow Nim. A companion study attains the same excluded endpoint for moves on nine piles. This proof gives a smaller counterexample and a general replacement upper bound. Citation access was incomplete. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Results.lean) is the starting point for the formalization. The main results are `Slow.counterexamples`, `Slow.bounds`.

- [`Rules.lean`](lean/Rules.lean) Defines legal moves.
- [`Certificate.lean`](lean/Certificate.lean) Checks the finite certificate.
- [`Results.lean`](lean/Results.lean) Proves the family of counterexamples and the general bounds.

The [bitmap certificate](lean/Certificate.lean) uses five shorter kernel reductions to limit memory consumption. Lean proves that chaining them computes the original recurrence. The proposed intermediate masks carry no proof authority.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/four-move-slow-nim-remoteness
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
