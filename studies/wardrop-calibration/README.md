# Exact Wardrop efficiency and robust calibration across latency powers

**Resolved in the finite catalog model.** A resource has true latency $a x^d$ at load $x$ and perceived latency $q a x^d$. The coefficient $a$ is nonnegative, the degree $d$ is a natural number and $q$ varies over a closed interval of strictly positive multipliers for that degree. Every user sees the same resource costs. We ask how well a Wardrop equilibrium performs under the true costs and how to choose congestion charges when their implementation varies across resources.

For a catalog of endpoint pairs $(d_i,q_i)$ define

$$
H_d(w)=\inf_{z\ge0}\big[z^{d+1}+w(1-z)\big].
$$

The model includes an undistorted constant resource and allows multipliers in $(0,1]$ for other constants. For $d>0$ the infimum occurs at $(w/(d+1))^{1/d}$. The following number is the **largest** factor $\beta$ such that $\beta C(x)\le C(y)$ at every perceived equilibrium $x$ and every feasible comparison $y$, with $C$ denoting total true cost.

$$
\beta_*=\max_{0<p\le1}\ \min_i H_{d_i}(p q_i).
$$

* The maximizing multiplier $p$ is unique. Some network of two parallel links attains the bound, even if the catalog has many degrees.
* A decomposition into nonnegative terms controls deviations from equality. In inefficient equality cases each used positive-degree resource with positive coefficient has an endpoint multiplier.
* Acceptance regions at a fixed guarantee are convex for fixed degrees and a common undistorted constant. The proof combines two certificates by a harmonic mean.

## Calibrating a charge

For degree $d>0$, choose a gain $t\ge0$. The implemented multiplier can be anywhere in $[1+lt,1+ut]$ with $0<l<u$. Constant terms can have any multiplier in $[h,1]$ with $0<h\le1$. The robust optimum is the smaller of $h$ and the common value at the unique crossing

$$
H_d(1+lc)=H_d(1+uc),\qquad d/u<c<d/l .
$$

For affine latencies, $c=2/(l+u)$ and the optimal factor is $\min\{h,1-(u-l)^2/[4(l+u)^2]\}$. For many degrees with separate gains, the simultaneous optimum is the smallest of the constant cap and the individual crossing values. The formalization gives **every** optimal gain vector, including when there is a plateau.

The [technical notes](writeup/main.md) explain the model, proofs, quantitative estimates and an exact quadratic example.

## Proof map

The namespace is `Wardrop`.

| Claim | Modules and selected results |
| --- | --- |
| Scalar support and existence | [Modes](lean/Modes.lean), [Envelope](lean/Envelope.lean) · `dual_le`, `bracket_exists` |
| Universal bound and extremal network | [Routing](lean/Routing.lean), [Pairs](lean/Pairs.lean), [Duality](lean/Duality.lean) · `safe_exists`, `safe_iff`, `two_iff`, `multiplier_unique` |
| Stability and equality | [Remainder](lean/Remainder.lean), [Rigidity](lean/Rigidity.lean) · `edge_stability`, `total_control`, `tight_iff`, `active_extreme` |
| Robust gain | [Crossing](lean/Crossing.lean), [Gain](lean/Gain.lean), [Calibration](lean/Calibration.lean) · `minimax`, `gain_unique`, `plateau`, `gain_stability` |
| Acceptance regions and joint gains | [Region](lean/Region.lean), [Portfolio](lean/Portfolio.lean), [Bottleneck](lean/Bottleneck.lean) · `blend_safe`, `independent_gains`, `joint_optimum` |
| Closed forms and example | [Main](lean/Main.lean) · `affine_minimax`, `affine_plateau`, `quadratic_example` |

## Background and scope

[Meir and Parkes, Definition 4.3 and Theorem 4.4, p. 10 (2018)](https://arxiv.org/pdf/1411.1751#page=10) develop the biased smoothness framework. [Brown and Marden (2018)](https://doi.org/10.1109/TAC.2017.2768901) study robust incentive design with uncertain user sensitivities. Here the uncertainty is in the effective multipliers of individual resource terms. Equilibrium is defined by the variational inequality on a feasible set of nonnegative loads. The universal guarantee is conditional on equilibrium. The sharpness construction explicitly supplies one. We make no claim about individual users having different perceptions of the same resource.

We formulated the finite catalog and joint calibration questions in this study. A literature search on 2026-12-27 did not establish priority. The work is AI-assisted and has not undergone peer review.

## Verification

From the repository root with Lean 4.37.1 and the [pinned Mathlib](../../mathlib-pin.txt) configured per [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/wardrop-calibration
python -B tools/validate_repo.py --strict-clean
python -B studies/wardrop-calibration/scripts/check.py
```

The optional numerical checks cover 500 mixed catalogs and 36 calibration scenarios. No floating-point computation enters the proofs. See [Audit.lean](lean/Audit.lean), [replay log](verification/verification.txt), [axiom audit](verification/audit.txt), [Nanoda output](verification/nanoda.json) and [file hashes](verification/SHA256SUMS.txt).
