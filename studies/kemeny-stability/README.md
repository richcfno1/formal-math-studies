# Sharp stability of the minimum of Kemeny's constant

**Proved in Lean 4.** For a finite irreducible Markov chain, how close must its transitions be to a deterministic tour when its mean time to hit a stationary random target is almost minimal?

Use hitting time zero when the target is the start. Set $x=2K(P)-(n-1)$ on $n\ge2$ states. When $x<1$, there is a single directed Hamiltonian cycle $f$ with positive edge probabilities $p_i=P_{i,f(i)}$ such that

$$
\max_i (1-p_i)\le\frac{nx}{n-1+x},\qquad
\sum_i\frac{1-p_i}{p_i}\le\frac{nx}{(n-1)(1-x)}.
$$

The first loss is the largest row total variation distance from the cycle. The second limits the aggregate deviations across all rows. **Both bounds are optimal for each fixed $n$ and $x\in[0,1)$.** One row that sometimes skips the next vertex realizes both optima.

The equality cases differ. For three states, two oppositely oriented cycles can simultaneously attain the optimal sum of odds. This exception occurs exactly for $2/3\le x<1$. At its onset every off-diagonal entry is $1/2$. For every other size the two objectives have the same extremizers.

Read the [argument and examples](writeup/main.md) or the [guide to the determinant and hitting-time proofs](writeup/proof-guide.md). The [audit](verification/audit.txt) displays the actual Lean definitions and theorem types.

## Where to check the claims

All declarations below are in namespace `Kemeny`.

| Mathematical claim | Lean entry point |
| --- | --- |
| Joint bound for an expected hitting time defined by a convergent series | [Main](lean/Main.lean) · `random_target_stability` |
| Exact minimax values, with quantifiers over all irreducible transition matrices on $n$ states | [Envelope](lean/Envelope.lean) · `stability`, `minimax_tv`, `minimax_odds` |
| One witness for every level and the sharp threshold for recovering the tour by strict row majorities | [Profile](lean/Profile.lean) · `sharp_profile`, `majority_tour`, `majority_boundary` |
| Worst-row extremizers and odds extremizers outside dimension three | [Radius](lean/Radius.lean) · `worst_iff` and [Profile](lean/Profile.lean) · `tight_iff` |
| Labeled three-state classification, exceptional range and rigidity of the onset | [TriangleClass](lean/TriangleClass.lean) · `triangle_iff` and [TriangleThreshold](lean/TriangleThreshold.lean) · `triangle_threshold`, `triangle_range` |
| The endpoint $x=1$ without a supported tour, for $n\ge3$ | [EndpointClass](lean/EndpointClass.lean) · `endpoint_iff` |
| Recover a tour from a one-row redirect, charge the images once, retain a remainder | [Mutation](lean/Mutation.lean) · `change_inj`, [Charging](lean/Charging.lean) · `redirect_sum` and [Weighted](lean/Weighted.lean) · `weighted_stability`, `refined_stability` |
| Directed forest formula, trace identity and stationary-target expectation | [Forest](lean/Forest.lean) · `cut_det`, [ForestTrace](lean/ForestTrace.lean) · `constant_trace` and [ForestSurvival](lean/ForestSurvival.lean) · `random_target` |

## Sources and scope

[Steve Kirkland (2010), Theorems 2.6 and 2.13 and Remark 2.14](https://doi.org/10.1016/j.laa.2010.07.016) give a longest-cycle bound and characterize minimizers. The support threshold, the minimum itself and the endpoint classification here specialize that theory. [Kirkland (2025), Theorem 4.5](https://doi.org/10.4153/S0008439524000419) optimizes a completion with a prescribed row. [Pitman and Tang (2018), Corollary 1.4](https://doi.org/10.3150/16-BEJ916) use a positive return time on the diagonal, adding one to our constant.

The simultaneous quantitative questions are posed in this study. The search documented in [metadata.json](metadata.json) on 2026-12-26 found no equivalent joint stability and equality theorem. Priority remains unverified. This is an AI-assisted technical note without peer review.

Odds are evaluated only along positive tours. The strict range $x<1$ is essential. The endpoint result has an additional hypothesis excluding positive tours. Finite-time survival probabilities are given by first-step recursion. Lean proves convergence and the stationary-target identity directly from this recursion. The development does not construct a probability measure on infinite paths.

## Reproduction

Use Lean 4.37.1 and the Mathlib revision in the repository's `mathlib-pin.txt`. From the repository root run

```sh
python -B tools/verify_study.py studies/kemeny-stability
python -B tools/validate_repo.py --strict-clean
python -B studies/kemeny-stability/scripts/check.py
```

The first command compiles 31 proof modules with warnings as errors, audits 166 theorem declarations, and replays all modules in the Lean kernel. See the [verification log](verification/verification.txt) and [checksums](verification/SHA256SUMS.txt). The third command independently enumerates rational examples using integer principal minors. It supplies no proof input.

| States | Common denominator | Irreducible | $x<1$ | Odds equality | Two-tour exceptions | $x=1$ without a tour |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 12 | 144 | 78 | 23 | 0 | 0 |
| 3 | 6 | 16,767 | 1,883 | 45 | 13 | 15 |
| 4 | 2 | 2,325 | 150 | 30 | 0 | 12 |

The optional [Nanoda replay](verification/nanoda.json) independently checked the 166 audited targets and their dependencies, 21,477 declarations in total. To repeat it in a disposable checkout, put `leanexport` and `nanoda_bin` on the executable search path. Substitute the absolute paths to this checkout and the built Mathlib checkout below. Run strict validation before this optional check since it retains a local build directory.

```sh
python -B tools/verify_study.py studies/kemeny-stability --keep-build
cd /path/to/mathlib
lake env python -B /path/to/formal-math-studies/studies/kemeny-stability/scripts/replay.py
```
