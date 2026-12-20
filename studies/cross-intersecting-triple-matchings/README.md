# The sharp bound for cross-intersecting matchings of triples

The four parallel classes in the affine plane of order three score 24 ordered block pairs against a conjectured limit of 20. At uniformity three this is the only system exceeding 20 up to relabeling and unused points.

Each class contains at least two disjoint blocks and every two blocks from different classes intersect. The conjectured universal zero-error bound fails at k = 3. The optimal bound for k ≥ 4 is outside the classification.

## Problem and status

Z. Füredi, A. Imolay, Á. Schweitzer. Electronic Journal of Combinatorics 33(2) (2026), P2.47. [Unnumbered zero-error conjecture following Lemma 7, equation (2.1), Section 2.2, p. 5](https://doi.org/10.37236/14969).

**Disproved** · `unverified-novel`. Reviewed the source and preprint record arXiv:2510.01509 and searched for cross-intersecting matchings, the authors and affine-plane counterexamples. The plane is classical. No earlier application refuting this zero-error claim or proving the classification was found. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Sharp.lean) is the starting point for the formalization. The main results are `Cross.sharp`, `Cross.counterexample`, `Cross.exception`, `Cross.minimum_slack`, `Cross.runner_up`.

- [`Affine.lean`](lean/Affine.lean) Realizes the four matchings on nine points and computes the score.
- [`Sharp.lean`](lean/Sharp.lean) Proves rigidity above 20 and obtains the least error at uniformity three.
- [`Baseline.lean`](lean/Baseline.lean) Constructs the system attaining the next score, 20.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/cross-intersecting-triple-matchings
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
