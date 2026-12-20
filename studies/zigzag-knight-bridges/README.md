# Step counts in zigzag knight bridges

The mean step count has leading term (1+1/√5)n/2 for both parities and constant correction 1/√5−3/10. The proof also establishes the asymptotic variance and Gaussian moment limits.

The measure is uniform on paths to (n,0). The paths may cross the horizontal axis. The leading term for even sizes was previously known.

## Problem and status

J.-L. Baril, N. Hassler, S. Kirgizov, J. L. Ramírez. Enumerative Combinatorics and Applications 5:1 (2025), S2R6. [Conjecture 3.1, p. 11](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=11). [DOI 10.54550/ECA2025V5S1R6](https://doi.org/10.54550/ECA2025V5S1R6).

**Proved** · `unverified-novel`. Compared the conjecture with the even-size statement in Theorem 3.4, the axis specialization in Theorem 3.3 and the preprint. No resolution for the full sequence was located in the literature reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjecture.lean) is the starting point for the formalization. The main results are `Zigzag.conjecture_3_1`, `Zigzag.conjecture_by_paths`, `Zigzag.correction_limit`.

- [`Bijection.lean`](lean/Bijection.lean) Relates encodings and paths.
- [`Mean.lean`](lean/Mean.lean) Analyzes the mean number of steps.
- [`Gaussian.lean`](lean/Gaussian.lean) Handles the asymptotics of moments.
- [`Conjecture.lean`](lean/Conjecture.lean) Transfers the asymptotic statement to the original paths.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/zigzag-knight-bridges
```

The verifier treats Lean warnings as errors and replays all 21 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
