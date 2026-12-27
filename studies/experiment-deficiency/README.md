# Exact simulation deficiency and the posterior collision frontier

**Proved in Lean.** A simulator observes nothing about a uniform hidden state. How closely can it reproduce the signal of a finite statistical experiment, and how much does the simulation error reveal about the posterior?

Let $d$ be the smallest total variation distance between the true joint law and the joint law of the state and an independently generated signal. Let $c$ be the mean probability that two independent draws from the posterior coincide. For $n\ge2$ states, the exact feasible region is

$$
0\le d\le 1-1/n,\qquad
\frac1n+\frac{nd^2}{k(n-k)}\le c\le\frac1n+d,\qquad
k=\min(\lfloor n/2\rfloor,\lfloor n(1-d)\rfloor).
$$

Every point has a construction on at most $n(n+1)$ signals. At $n=4$ the lower endpoint jumps from $1/2$ to a right limit of $7/12$ at $d=1/2$. The [technical exposition](writeup/main.md) explains the discrete transition, the optimal simulators and the equality cases.

| Claim | Lean declarations in `RankRisk` |
| --- | --- |
| Direct tests on arbitrary joint tables | [Main](lean/Main.lean) · `simulator_formula`, `table_region`, `table_frontier`, `finite_signals` |
| All optimal simulators and a bounded decision problem attaining the dual value | [Simulation](lean/Simulation.lean) · `sim_eq`, [Threshold](lean/Threshold.lean) · `exact_simulator`, [Decisions](lean/Decisions.lean) · `duality` |
| Full interval for any convex functional on ordered posteriors | [Layers](lean/Layers.lean) · `convex_bounds`, [Realize](lean/Realize.lean) · `convex_range` |
| Exact projection and integer rule | [Faces](lean/Faces.lean) · `face_fill`, [Phases](lean/Phases.lean) · `phase_exists`, `attainable_interval` |
| Quantitative gap and endpoint classification | [RankEquality](lean/RankEquality.lean) · `inverse_bound`, `floor_eq`, `ceiling_eq` |

The definition follows [van Rooyen and Williamson, Section 4](https://arxiv.org/pdf/1402.4884#page=7) with half the absolute sum as distance. [Sakai's generalized Fano inequality](https://doi.org/10.3390/e22030288) is an important predecessor for the fixed-list step. The inverse problem here is formulated in this study. It assumes a uniform prior and finite alphabets, permits zero columns and optimizes over the simulator law. It places no arbitrary cap on the available number of signals. The search in [metadata](metadata.json) found no equivalent combined result. Priority remains unverified and the note has not been peer reviewed.

The exact-arithmetic regression script checks 19,525 binary-output tables and 1,620 inverse constructions, including the breakpoints.

## Reproduction

Use Lean 4.37.1 and the Mathlib revision pinned by the repository. From its root run

```sh
python -B tools/verify_study.py studies/experiment-deficiency
python -B tools/validate_repo.py --strict-clean
python -B studies/experiment-deficiency/scripts/check.py
```

The [build log](verification/verification.txt) records 13 proof modules and 93 audited results. See the [definition and theorem audit](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The last command is an independent numerical check outside the proof.

The [Nanoda report](verification/nanoda.json) covers all 93 theorem targets and their dependencies, totaling 12,053 declarations. For optional independent replay, put `leanexport` and `nanoda_bin` on PATH. In a disposable checkout run the verifier with `--keep-build`, then from the pinned Mathlib checkout run `lake env python -B /absolute/path/to/studies/experiment-deficiency/scripts/replay.py`. The retained local build must be outside the study for strict validation.
