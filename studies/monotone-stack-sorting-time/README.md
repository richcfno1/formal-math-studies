# Maximum sorting time for the monotone stack

The maximum number of passes needed to sort a permutation of length n ≥ 3 is 2n−3 for odd n and 2n−4 for even n. Both upper bounds are attained.

A pass uses the greedy rule for a stack constrained to remain monotone. The sorting time is the first iterate reaching the identity. The composite map in Conjecture 5.2 is a separate problem.

## Problem and status

J. Mi, J. Xu, J. Yang. Enumerative Combinatorics and Applications 5:3 (2025), S2R22. [Conjecture 4.1, p. 4](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A22.pdf#page=4). [DOI 10.54550/ECA2025V5S3R22](https://doi.org/10.54550/ECA2025V5S3R22).

**Proved** · `unverified-novel`. Checked the journal statement, prior attainment examples, Crossref and OpenAlex records, and the Trureturing entry concerning the separate composite map in Conjecture 5.2. No prior proof of the maximal sorting time was found. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `MonoStack.conjecture_4_1`, `MonoStack.journal`, `MonoStack.attained`.

- [`Stack.lean`](lean/Stack.lean) Defines a pass of the stack.
- [`Records.lean`](lean/Records.lean) Tracks entries that are extreme relative to the suffix.
- [`Lower.lean`](lean/Lower.lean) Establishes lower bounds.
- [`Journal.lean`](lean/Journal.lean) Combines the universal bound with witnesses for both parities.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/monotone-stack-sorting-time
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
