# A factor bound for binary generalized pseudostandard words

Every binary generalized pseudostandard word has at most 6n−2 distinct factors of length n for every positive n. This proves the conjectured strict bound of 6n.

Both infinite directive sequences are unrestricted. Complexity counts distinct contiguous words of a fixed positive length. Palindromic and antipalindromic closures are both included.

## Problem and status

J. Florian, Ľ. Dvořáková. INTEGERS 17 (2017), A61. [Conjecture 2, p. 26](https://math.colgate.edu/~integers/r61/r61.pdf#page=26).

**Proved** · `unverified-novel`. Compared Definition 5 and Conjecture 2 with later work on pseudostandard factor complexity. The earlier refutation of a 4n bound concerns a separate statement. Citation access was incomplete and no prior proof of the 6n estimate was located. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `SixN.journal`, `SixN.improved`, `SixN.exact_definition`.

- [`Closures.lean`](lean/Closures.lean) Defines closure operations.
- [`Directive.lean`](lean/Directive.lean) Relates successive prefixes to the directive sequences.
- [`Complexity.lean`](lean/Complexity.lean) Counts distinct factors.
- [`Journal.lean`](lean/Journal.lean) Connects the construction to the source and proves both bounds.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/binary-pseudostandard-complexity
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
