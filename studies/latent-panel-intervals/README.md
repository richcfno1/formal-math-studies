# Sharp latent prevalence from interval panels

Suppose a population has two unobserved classes. Several binary tests are conditionally independent and more likely to be positive in the same class. We have intervals for their positive rates and a sparse collection of one- or two-sided bounds on pairwise covariances. Which class prevalences are possible?

**The identified set is empty, the whole open unit interval, or a closed interval strictly inside it.** A signed graph computed without guessing the prevalence gives both endpoints and short forms of rejection certificates. In a four-test chain with no useful mean data, three one-sided covariance reports can force the prevalence to equal one half.

The [technical notes](writeup/main.md) explain the nonlinear interval formula, the finite response law behind each feasible point and a second result on simultaneous calibration. Any finite collection of interval requirements on prevalence and standardized loadings can be met jointly if every subcollection of at most two can. The witnesses for different pairs may have different prevalences.

[Jaffe, Nadler and Kluger (2015)](https://proceedings.mlr.press/v38/jaffe15.html) give a starting point in the rank-one structure of off-diagonal covariances. We formulate the interval identification question here. The result assumes strictly informative, consistently oriented tests and an interior class probability. It concerns population moments. Sampling uncertainty requires separate treatment.

## Module guide

| Module | Scope |
| --- | --- |
| [Routes](lean/Routes.lean) | Finite path generation and the splice lemma |
| [Closure](lean/Closure.lean) | Signed feasibility with unobserved pairs and isolated tests |
| [Responses](lean/Responses.lean) | Full pattern masses, normalization and marginal moments |
| [Scale](lean/Scale.lean) | Elimination and recovery of conditional rates |
| [LogGraph](lean/LogGraph.lean) | Translation to signed path constraints |
| [Nine](lean/Nine.lean) | Nine inequalities per path and their inversion |
| [Intervals](lean/Intervals.lean) | Sharp interval and compatibility |
| [Median](lean/Median.lean) | Coordinatewise median of feasible profiles |
| [Consensus](lean/Consensus.lean) | Two-request calibration theorem |
| [Bands](lean/Bands.lean) | Sharp feasibility with additional loading bands |
| [Failure](lean/Failure.lean) | Boundary cases, active paths and rejection certificates |
| [Main](lean/Main.lean) | An analytic four-test family with a point-identification transition |

## Verification

Use Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to the built checkout if needed. Run from the repository root.

```bash
python -B studies/latent-panel-intervals/scripts/check.py
python -B tools/verify_study.py studies/latent-panel-intervals
python -B tools/validate_repo.py --strict-clean
```

The [audit](lean/Audit.lean) prints 69 definitions and related declarations, checks 91 theorem signatures and lists axioms for all 160 named targets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [rational checks](scripts/check.py) are independent of the proof.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Nanoda](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

ChatGPT developed this open-source Lean study and its technical notes under Apache-2.0. The literature search through 2026-12-27 is recorded in [metadata.json](metadata.json). Priority and correspondence to the intended model require independent review.
