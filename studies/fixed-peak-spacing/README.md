# Optimal spacing of a prescribed number of permutation peaks

For n ≥ 2s+1 every maximizing set of s peak positions has gaps differing by at most one. Over unrestricted positive n and s the literal assertion holds exactly when n ≥ 2s+1 or n ≤ s+1.

Gaps include the two distances to 0 and n+1. For infeasible peak counts all candidate sets tie at zero, with a literal failure at (5,3) and vacuity for s > n. Part (b) is excluded.

## Problem and status

S. Billey, K. Burdzy, B. E. Sagan. Journal of Integer Sequences 16 (2013), Article 13.6.1. [Permutations with given peak set, Conjecture 19(a), p. 14, with a note on p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.pdf#page=14).

**Disproved-with-nuance** · `unverified-novel`. Reviewed the source note and searched for fixed peak counts, Billey–Burdzy–Sagan and equidistribution. Kasraoui allows the peak count to vary and uses a different last part. The public counterexample for part (b) concerns ordering. No earlier general fixed-count proof was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [A. Kasraoui, The most frequent peak set of a random permutation, Theorem 1.1](https://arxiv.org/abs/1210.5869) Related unrestricted maximization credited by the source's note.
- [mikesellitto, A counterexample to part (b) of the Equidistribution Conjecture for peak sets (2026)](https://isitsolved.com/journal/2611.00473/a-counterexample-to-part-b-of-the-equidistribution) Resolves a separate part of the conjecture.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Peak.conjecture19a`, `Peak.allParameters`, `Peak.literalException`, `Peak.peakTransfer`, `Peak.improvement`.

- [`Improvement.lean`](lean/Improvement.lean) Constructs a strictly better profile at fixed length and sum for unbalanced gaps.
- [`Journal.lean`](lean/Journal.lean) Transfers the comparison to actual peak counts and classifies the full parameter range.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/fixed-peak-spacing
```

The verifier treats Lean warnings as errors and replays all 32 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
