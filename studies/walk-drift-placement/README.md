# Exact finite placement of drifts to minimize random walk traversal time

Consider a nearest-neighbor walk on $0,\ldots,N$ reflected to the right at zero and absorbed at $N$. There are $K<N$ marked interior sites with a stronger tendency to move right than the background. Which placements minimize the expected traversal time?

This project gives **exact finite optimality tests** for two site types at every multiplicity and for unequal marked strengths in prescribed left-to-right order. The tests move a subset of the marks by one site in the same direction, preserving strictly increasing positions. Each test is a weighted directed cut plus a linear term.

For strictly positive marked odds below the background odds, the formalization proves the following.

- There are at most $K+1$ optimal placements. They form a chain under coordinatewise comparison and any corresponding positions differ by at most one site. An infinite family attains $K+1$ for every $K$.
- Increasing the target from $N$ to $N+1$ makes each optimal mark stay put or move right by one. This holds for **every** choice of optima at the two lengths.
- The optimal value is strictly convex in the target distance. An explicit second-difference bound and a weighted estimate for nonoptimal placements quantify the two effects.

Single-site moves can miss the answer. In the [worked example](writeup/main.md#why-subsets-are-needed), all four individual moves increase the time, yet moving both marks left attains the global minimum.

The motivating question is [Cassel, Mannor and Tennenholtz, Section 6.3](https://arxiv.org/pdf/2007.13232#page=11). **Partial resolution** reflects the restriction on the order of marks of unequal strengths. The general permutation question for an arbitrary multiset remains open here. See the [technical notes](writeup/main.md) for the model, prior work, proofs and limits on the claims. Novelty is unverified.

| Lean file | Main content in namespace `Drift` |
| --- | --- |
| [Passage](lean/Passage.lean) | Finite-horizon first-step recursion, convergence, `expected_cost` |
| [Blend](lean/Blend.lean) | `mixed_cost` and the span representation `representation` |
| [Curvature](lean/Curvature.lean) | Scalar transfer estimates, `shift_total`, `shift_rigid` |
| [Layers](lean/Layers.lean) | `local_iff` and quantitative `stability` |
| [Rigidity](lean/Rigidity.lean) | `existence`, `rigid_spans`, `chain`, `count_optima` |
| [Attainment](lean/Attainment.lean) | `residual`, `shifted_best`, `count_sharp` |
| [Main](lean/Main.lean) | `interlacing`, `extend_iff`, `growth`, `strict_growth`, `cut_criterion` |

## Reproduction

Use the versions in [metadata](metadata.json). Run from the repository root

```bash
python -B studies/walk-drift-placement/scripts/check.py
python -B tools/verify_study.py studies/walk-drift-placement
python -B tools/validate_repo.py --strict-clean
```

The [independent checks](scripts/check.py) use exact rational arithmetic, including direct linear systems for 1,914 layouts and exhaustive saturation checks on 5,279 layouts. The [audit](lean/Audit.lean) covers 89 theorems. See the [axiom output](verification/audit.txt), [kernel replay log](verification/verification.txt) and [checksums](verification/SHA256SUMS.txt).
