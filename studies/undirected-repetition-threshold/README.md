# Undirected repetition thresholds for all alphabets of size at least four

For k ≥ 4 the undirected repetition threshold is (k−1)/(k−2). The proof identifies the entire set of avoidable exponents through 2 and constructs a word attaining the endpoint.

The two copies in a factor may agree directly or after reversal. They are nonempty and the intervening word may be empty. Attainment of the bound and avoidance of exponents at or above a parameter use different inequalities.

## Problem and status

J. D. Currie, L. Mol. Theoretical Computer Science 866 (2021), 56–69. [Conjecture 1, p. 3 of the author version](https://arxiv.org/pdf/2006.07474#page=3). [DOI 10.1016/j.tcs.2021.03.010](https://doi.org/10.1016/j.tcs.2021.03.010).

**Proved** · `unverified-novel`. Compared the publisher abstract with the author version and searched for the authors, URT(k), undirected powers and k = 22. Checked Arevalo on extremal finite lengths. No general resolution was found in the material consulted. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Threshold.lean) is the starting point for the formalization. The main results are `URT.Paper.actual_infimum`, `URT.Paper.full_interval`, `URT.Paper.endpoint`.

- [`URT/Literal.lean`](lean/URT/Literal.lean) Expresses a repetition with contiguous lists and reversal.
- [`Endpoint.lean`](lean/Endpoint.lean) Connects the construction with the literal factor conditions.
- [`Threshold.lean`](lean/Threshold.lean) Proves the exact interval, real infimum and endpoint statements.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/undirected-repetition-threshold
```

The verifier treats Lean warnings as errors and replays all 59 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
