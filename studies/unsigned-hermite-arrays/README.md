# Optimal erasure-resistant Hermite sampling with one unknown sign per station

A real polynomial $p$ has degree below $d$, where $d\ge1$. A station reads consecutive Taylor coefficients beginning at order zero at one or more real sites. The whole station vector arrives with one unknown sign. Signs may differ across stations. The goal is to identify $p$ up to a single global sign, allowing $r$ known erasures and $e$ arbitrarily replaced station reports.

Put $b=r+2e$. Charge one unit per scalar coefficient, including repeats. Every installed station has positive size.

| Effective losses | Minimum scalar cost | All optimal shapes |
|---|---:|---|
| $b=0$ | $d$ | One station of size $d$ |
| $b=1$ | $2d$ | For any $d=kt$, exactly $2k$ stations of size $t$ |
| $b\ge2$ | $2d+b-1$ | Exactly $2d+b-1$ stations of size one |

When an optimal shape uses $k\ge2$ stations per spanning group, the station supports must be pairwise disjoint. In the last row $k=d$. When $k=1$, different stations may reuse sites freely. The sign is shared by all entries within a station, including those from different sites.

**Example.** For degree below six and one lost station, optimal size lists include two sixes, four threes, six twos and twelve ones. They all cost twelve. With one unknown replacement and no erasure the unrestricted optimum costs thirteen. With a cap of five stations the best cost is fifteen, achieved by five size-three stations on disjoint supports.

## Additional results

* An exact test for any overlapping array uses the maximum measured depth at each site on each side of a partition of the surviving stations.
* Under independent entry errors of known size, a sharp test for the diameter of the possible coefficient vectors reduces to linear inequalities. Finite diameter for every report is equivalent to exact noiseless recovery under the same fault budget.
* A lower bound on scalar cost and station count gives exact designs for certain station caps and installation fees. The fee result assumes a specified integer balance condition.

The [technical note](writeup/main.md) gives proofs, the scope of the optimality assertions and examples. These are self-posed design questions motivated by the real complement property in [Balan, Casazza and Edidin](https://doi.org/10.1016/j.acha.2005.07.001) and [Bandeira et al., Definition 2 and Theorem 3](https://arxiv.org/pdf/1302.4618#page=3). Priority is unverified.

## Lean guide

The namespace is `Herald`. The [entry point](lean/Main.lean) imports the full proof and states the design results with the actual erasure and error counts. Several intermediate statements index positive effective loss by its predecessor.

| Result | Declarations | Modules |
|---|---|---|
| Jets, multiplicity and partitions | `interpretation`, `vanish`, `defeat`, `complement` | Taylor, Separation |
| Scalar cost and equality structure | `saturation`, `lower`, `uniform_size`, `full_iff` | Budget, Crossing, Threshold, Overlap |
| Exact optimal designs | `necessary`, `sufficient`, `rigidity`, `optimum`, `bare_optimum` | Critical, Minimum, Baseline |
| Adversarial replacements | `correction`, `resource_law`, `optimal_design` | Faults, Correction, Main |
| Caps and installation fees | `tradeoff`, `tariff_optimum`, `limited_equality`, `fixed_limit` | Trim, Installation, StationLimit, Main |
| Noisy feasible-set diameter | `diameter`, `stability`, `linear_recovery`, `finite_iff`, `noisy_design` | Resolution, Diameter, Outliers, Channels, Amplification, FiniteRadius, Main |

## Reproduction

Use the repository's pinned Lean and mathlib environment from the repository root.

```sh
python -B studies/unsigned-hermite-arrays/scripts/shapes.py
python -B studies/unsigned-hermite-arrays/scripts/check.py
python -B tools/verify_study.py studies/unsigned-hermite-arrays
python -B tools/validate_repo.py --strict-clean
```

The Python scripts perform integer partition tests and exact rational linear algebra. They provide separate checks on the model. All proofs run without the scripts. See the [audit](lean/Audit.lean), [replay log](verification/verification.txt) and [independent Nanoda check](verification/nanoda.json).
