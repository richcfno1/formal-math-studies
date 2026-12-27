# The exact reserve envelope for online fractional scheduling

**Resolved for heterogeneous initial reserves and an anonymous quota on new work.** Jobs arrive with arbitrary eligibility sets. The scheduler must split each entire job immediately. A benchmark schedule, chosen with hindsight, can put at most $Q_k$ units of new work on any $k$ machines. The question is how much of the initial reserve can be protected against every admissible sequence.

[The main Lean theorem](lean/Main.lean) gives the exact worst sum of the $k$ smallest residuals for every $k$, and the worst total shortfall below every threshold. A single rule achieves all these bounds. For any competing finite lottery of rules there is a single input of $n$ jobs witnessing all the lower bounds, chosen before seeing the random seed.

The study also addresses two inverse questions.

* **Provisioning.** With machine-specific lower and upper limits and a fixed total budget, one design works optimally for every benchmark and every shortfall threshold. For a fixed benchmark at most two computed levels describe *all* designs with the same full guarantee.
* **Identification.** The full deficit curve determines the anonymous quota when reserves are known. In the other direction, even the worst individual residual at every positive uniform workload can hide information. With initial reserves $(0,10-s,10+s)$ for $0\le s\le10$, those observations identify exactly $\max(s,10/3)$. For example, $s=0$ and $s=1$ agree for all such workloads, yet their total shortfalls differ at workload one and threshold nine.

## Relation to existing results

[Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*, Theorem 1, Lemma 2 and Theorem 3](https://arxiv.org/pdf/2603.26893#page=9) establish majorization minimax optimality and the importance of nested sequences. Their [subsequent polymatroid treatment](https://arxiv.org/pdf/2612.04735#page=18) includes a stepwise comparison for general load vectors. These are prior results. Here the initial heterogeneous reserve vector is fixed across all instances, while the benchmark bounds *only new work*. The reserve recursion, design and identification questions are posed in the [technical note](writeup/main.md).

This is an AI-assisted, unreviewed study under the repository Apache-2.0 license. A search through 2026-12-27 did not establish priority. See the [scope and search notes](metadata.json).

## Proof map

| Files | Main claims in namespace `Reserve` |
| --- | --- |
| [Levels](lean/Levels.lean), [Envelope](lean/Envelope.lean) | `level_eq`, `height_count`, `cut_bound` and `cut_tight` derive the recursion as a finite envelope of affine bounds. |
| [Jobs](lean/Jobs.lean), [Filling](lean/Filling.lean), [Upper](lean/Upper.lean) | `pressure_bound`, `deficit_charge` and `water_floor` prove a simultaneous guarantee for arbitrary histories. |
| [Ladder](lean/Ladder.lean), [Adversary](lean/Adversary.lean), [Mixtures](lean/Mixtures.lean) | `ladder_feasible`, `water_exact` and `all_thresholds` give matching inputs and the finite randomization bound. |
| [Spectrum](lean/Spectrum.lean), [Recovery](lean/Recovery.lean), [Sampling](lean/Sampling.lean) | `hinge_sum`, `inverse_knots`, `identify_profile`, `identify_reserves` and `sampled_iff` solve the inverse problems. |
| [Passage](lean/Passage.lean), [Defect](lean/Defect.lean), [Capacity](lean/Capacity.lean) | `propagation`, `exact_defect` and `critical_design` quantify how heterogeneity changes the capacity requirement. |
| [Design](lean/Design.lean), [Polyhedron](lean/Polyhedron.lean), [Interpolation](lean/Interpolation.lean) | `two_knot_test`, `simultaneous` and `interpolation_iff` give the optimal design set, linear certificates and equality in concavity. |
| [Checks](lean/Checks.lean), [BlindInterval](lean/BlindInterval.lean), [Main](lean/Main.lean) | `missing_counts`, `worst_machine_tie`, `indistinguishable`, `minimax`, `provision` and `overload_budget` connect the results to the scheduling game. |

## Scope and checks

The machine set and each history are finite. The history length is unrestricted. Work is real, nonnegative, divisible and irrevocably assigned. Reserves may be signed. Any overload is measured after assignment. A guarantee of nonnegative residuals at the end of every admissible history ensures capacity safety throughout. There is no migration, rejection or integral rounding. The randomization lower bound covers finite distributions of deterministic policies.

With Lean 4.37.1 and `MATHLIB_DIR` pointing to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, run from the repository root.

```sh
python -B studies/online-reserve-envelope/scripts/check.py
python -B tools/verify_study.py studies/online-reserve-envelope
python -B tools/validate_repo.py --strict-clean
```

The first command runs independent rational experiments. Their output is outside the proof chain. The verifier compiles 20 proof modules with warnings as errors, checks the [audit of 177 theorems](lean/Audit.lean) and replays all proof modules. See the [verification log](verification/verification.txt), [audit output](verification/audit.txt) and [independent kernel report](verification/nanoda.json).

For the optional independent replay put `lean`, `leanexport` and `nanoda_bin` on PATH. Set `LEAN_PATH` to the absolute search path of the built Mathlib installation. Run `python -B studies/online-reserve-envelope/scripts/nanoda.py`. It compiles in a temporary directory and prints JSON.
