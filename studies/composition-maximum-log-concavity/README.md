# Log-concavity of the largest part in fixed-length compositions

The number of compositions of a fixed total and length, indexed by their largest part, forms a log-concave sequence. This proves the weak unimodality assertion of Li’s Conjecture 4.

The formal statement uses the difference of two polynomial coefficients for every n and c and all positive largest parts. A maximum exists with weak increase before it and weak decrease after it. A separate prediction for the location of a maximum has already been refuted.

## Problem and status

J. Li. Journal of Integer Sequences 23 (2020), Article 20.1.3. [Conjecture 4, p. 3, restricted to the unimodality assertion](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.pdf#page=3).

**Proved** · `unverified-novel`. Reviewed the Trureturing mode counterexample and its source record, which explicitly separates weak unimodality from the predicted location. Searches for Li, Conjecture 4, OEIS A180281 and largest-part unimodality yielded no previous proof of the weak assertion. The verdict applies only to that assertion. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [Trureturing, Li’s fixed-length composition mode](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.html) The location prediction fails at a small parameter value. This leaves the unimodality assertion addressed here.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Li.lean) is the starting point for the formalization. The main results are `FixedParts.conjecture4_unimodal`, `FixedParts.li_log_concave`, `FixedParts.li_compositions`, `FixedParts.li_strong`.

- [`PolynomialCount.lean`](lean/PolynomialCount.lean) Identifies the coefficients with counts of positive compositions with prescribed maximum.
- [`Marked.lean`](lean/Marked.lean) Weights each composition by the last position of its largest part.
- [`Li.lean`](lean/Li.lean) Transfers the product inequality to the journal coefficients and proves log-concavity and unimodality.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/composition-maximum-log-concavity
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
