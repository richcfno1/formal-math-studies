# Error detection by open neighborhoods in cubic bipartite graphs

A connected 56-vertex cubic bipartite graph requires exactly 54 detectors for one missed report. Its minimum density 27/28 exceeds both numerical bounds in the source.

Both proposals are tested separately. The result raises the lower bound on any universal upper bound to 27/28 without determining the optimum. No graph-isomorphism or graph novelty claim is made.

## Problem and status

D. C. Jean, S. J. Seo. Ars Combinatoria 165 (2025), 63–77. [On error-detecting open-locating-dominating sets, proposed 21/22 bound on p. 75 and Conjecture 6.1 on p. 76 (20/21)](https://doi.org/10.61091/ars165-05).

**Disproved** · `unverified-novel`. Checked the source comparison and searched for Jean–Seo, DET:OLD and both fractions. Cubic bipartite graphs of this order and diameter were already known. No earlier detection-density refutation was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [M. Miller and J. Širáň, Moore graphs and beyond, EJC Dynamic Survey 14, second edition (2013), p. 36](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf/#page=36) Reports the earlier Bond–Delorme examples with 56 vertices and diameter five.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Detect.counterexample`, `Detect.numbered`, `Detect.Lift.minimum`, `Detect.Graph.reports_iff`, `Detect.Graph.extremal`.

- [`Reports.lean`](lean/Reports.lean) Connects the missed-report model to the detector conditions.
- [`Routes.lean`](lean/Routes.lean) Certifies the minimum on the explicit bipartite lift.
- [`Answer.lean`](lean/Answer.lean) Contradicts both proposed density bounds.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/cubic-open-detectors
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
