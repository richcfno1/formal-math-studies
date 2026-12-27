# Invisible discrete waves with prescribed signs and dynamic range

**Proved.** For a finite spacetime graph, fix two temporal neighbours and two real temporal coefficients at each site. The spatial weights may be any strictly positive symmetric weights on prescribed undirected edges. The on-site potential may vary freely. Which sign and zero patterns occur in a solution, and how large must the ratio of largest to smallest nonzero amplitude be?

A local sign test produces directed inequalities between site magnitudes. Multiplying the gains along each closed walk detects the remaining obstructions. A single finite elimination sweep then gives the **exact amplitude threshold**, including whether equality is possible. Minimizing over sign patterns that vanish at the sensors gives the exact onset of failure of uniform observability.

Every real threshold $R\ge1$ occurs on a period-four cylinder with just two spatial vertices. A single extra spatial edge changes the failure range from $[R,\infty)$ to $(R,\infty)$.

This is a self-posed problem on discrete waves, motivated by [Li, Gao, Geng and Yang, Theorem 1.4](https://arxiv.org/pdf/2407.17222) and [Goldberg and Berman, Rule 2](https://arxiv.org/pdf/1307.2198). See the [mathematical notes](writeup/main.md) for exact statements and proof.

## Scope

The recurrence is
$$
\alpha_i x_{L(i)}+\beta_i x_{R(i)}
 =b_i x_i+\sum_{j\sim i} w_{ij}x_j .
$$
The theorem includes cyclic time, missing temporal terms and signed coefficients. The standard time stencil takes $\alpha_i=\beta_i=1$. Spatial weights are independent across distinct spacetime edges, with $w_{ij}=w_{ji}>0$. There is no restriction on $b_i$. For each fixed admissible medium we compare two solutions in that same medium. Failure means there exists at least one admissible medium with a nonzero wave invisible at the sensors.

Enumeration of ternary patterns can be exponential. Lean proves the finite criteria with real-valued data using classical finite sets. No efficient executable algorithm or noise model is claimed.

## Lean map

All declarations use namespace `WaveGain`.

| Module | Main mathematical role |
|---|---|
| [Bracket](lean/Bracket.lean) | `bracket` interleaves open and closed endpoint tests |
| [Gains](lean/Gains.lean) | `sweep_ok` propagates multiplicative gain inequalities |
| [Eliminate](lean/Eliminate.lean) | `elimination` reconstructs a bounded assignment |
| [Threshold](lean/Threshold.lean) | `path_test`, `sharp` and `loop_criterion` |
| [Mix](lean/Mix.lean) | `cone_necessary` and `cone_sufficient` describe positive weighted sums |
| [Waves](lean/Waves.lean) | `compatible` constructs a symmetric medium |
| [Rows](lean/Rows.lean) | `row_iff` converts two-term inequalities into gain tests |
| [Pattern](lean/Pattern.lean) | `factorization` characterizes a prescribed field |
| [Visibility](lean/Visibility.lean) | `cycles`, `range_test`, `sensor_test` and `normalized` |
| [Aperture](lean/Aperture.lean) | `failures`, `min_frontier` and `unique_frontier` |
| [Clock](lean/Clock.lean) | `unavoidable` bounds every silent mode of the example |
| [Main](lean/Main.lean) | `sharp_cylinder` realizes both endpoint types for any threshold |

## Reproduction

From the repository root, use the pinned Lean and Mathlib versions in [metadata.json](metadata.json).

```sh
python -B studies/wave-sign-thresholds/scripts/checks.py
python -B tools/verify_study.py studies/wave-sign-thresholds
python -B tools/validate_repo.py --strict-clean
```

The first command is an independent finite stress test using Python's standard library. The proof does not use its output. [Audit.lean](lean/Audit.lean) prints definitions, checks statements and lists dependencies. The repository verifier performs strict compilation and Lean kernel replay. The separate [Nanoda record](verification/nanoda.json) gives the 131 export targets, tool and source hashes, allowed dependencies and export checksum. Nanoda checked 10,178 declarations in that export.

This is a technical study under Apache-2.0. The literature search recorded in the metadata is incomplete. No priority or peer-review claim is made.
