# Greedy parasequences for rotations and quadratic bounds for coverage

The greedy rule reproducing Example 22 uses every positive integer exactly once for every real rotation. Under the printed mex equations the same example omits three.

The example-based rule starts at 1 and alternates left then right, choosing the least unused compatible positive integer. At √2 the radius for m is at most 28m(m+2)+3. The literal equations and the displayed sample are checked separately.

## Problem and status

C. Kimberling. Journal of Integer Sequences 25 (2022), Article 22.2.1. [Example 22, p. 10, read alongside Definition 16, p. 8, and the algorithm on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kimberling/kimber16.pdf#page=10).

**Nuanced** · `unverified-novel`. Reviewed the journal sample, definition and algorithm, plus the previous search for corrections. Searching Kimberling, parasequences, fractional parts and the conjecture found no public correction or earlier full solution. The interpretation is supported by the terms in print, without confirmation of author intent. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Kimberling.lean) is the starting point for the formalization. The main results are `Para.kimberling`, `Para.all_rotations`, `Para.literal_omits_three`, `Para.printed`, `Para.example21`.

- [`Coverage.lean`](lean/Coverage.lean) Gives a general coverage criterion using two injections.
- [`Example.lean`](lean/Example.lean) Checks the displayed terms for the example-based greedy rule.
- [`Kimberling.lean`](lean/Kimberling.lean) Proves the rotation result and the quadratic bound, then separates them from the literal mex recurrence.
- [`Coprime.lean`](lean/Coprime.lean) Applies the same criterion to the coprime selector in Example 21.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/kimberling-rotation-parasequences
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
