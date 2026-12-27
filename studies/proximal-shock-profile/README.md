# Sharp last-iterate bounds for proximal point iterations with additive input errors

**Verdict — proved for the model below.** For any prescribed steps and deterministic error radii, the largest final objective gap over all finite Euclidean dimensions is the value of a scalar weighted isotonic regression. It is attained by a sum of coordinate hinges. There are three-step schedules for which *no* one-dimensional objective attains this worst case.

## Problem and answer

Start at a minimizer $x_0$ of a real-valued convex function $F$. For $i=1,\ldots,N$ let

$$
x_i=\operatorname{prox}_{a_i F}(x_{i-1}+e_i),\qquad
a_i>0,\qquad \|e_i\|\le R_i.
$$

The first error may encode the whole initial displacement. All subsequent errors may depend on the history. No smoothness, strong convexity or independence is assumed.

Let $t$ be the nondecreasing weighted least-squares fit to $R_i/(2a_i)$ with weights $a_i$. Then

$$
\max \bigl(F(x_N)-F(x_0)\bigr)
=\sum_i a_i t_i^2
=\max_{0\le z_1\le\cdots\le z_N}\sum_i(R_i z_i-a_i z_i^2).
$$

In particular, a pooled block $B$ contributes $(\sum_{i\in B}R_i)^2/(4\sum_{i\in B}a_i)$. At unit steps, radii $(3,1)$ give $2$, while $(1,3)$ give $5/2$. For $(R,0,R)$ the maximum is $3R^2/8$ across dimensions and $R^2/3$ on the line.

A second result treats freely allocated quadratic error budgets. For given capacities $w_i\ge0$ and $C>0$, the uniform estimate

$$
4(F(x_N)-F(x_0))\le C\sum_{i:w_i>0}\frac{\|e_i\|^2}{w_i}
$$

with zero errors at zero capacity holds exactly when every suffix $B$ satisfies $\sum_{i\in B} w_i\le C\sum_{i\in B}a_i$. Lean uses the equivalent radius parametrization $R_i=w_i|q_i|$ and expenditure $\sum_iw_iq_i^2$. Positive total capacity gives an attaining allocation on a maximizing suffix.

## Proof map

| Module | Main statements | Role |
| --- | --- | --- |
| [Pooling](lean/Pooling.lean) | `calibrate`, `score_stability` | Prefix pooling and squared-distance control of competing fits |
| [Forward](lean/Forward.lean) | `proximal_iff` | Exact equivalence of a support and quadratic proximal minimization |
| [Backward](lean/Backward.lean) | `transfer`, `gap_with_loss`, `zero_loss` | Backward affine minorants, explicit defects and rigidity |
| [Witness](lean/Witness.lean) | `lift_run`, `build` | Construct a convex attaining objective in finite dimension |
| [Profile](lean/Profile.lean) | `exact_profile`, `alignment`, `step_iff`, `initial_only`, `separated_value`, `scalar_bound`, `scalar_attained` | Maxima, uniqueness of the fitted levels and dimension dependence |
| [Main](lean/Main.lean) | `gain_iff`, `energy_frontier`, `order_effect` | Sharp resource-allocation theorem and order sensitivity |

See [the proof guide](writeup/main.md) for the recurrence, equality conditions, scope and references. [The audit](lean/Audit.lean) covers every local theorem.

## Provenance and limits

The starting point is [Taylor, Hendrickx and Glineur, Theorem 4.1](https://arxiv.org/pdf/1512.07516v4#page=19), which already gives the sharp initial-distance-only bound. The arbitrary input-radii problem and the other refinements here are formulated in this study. [Barré, Taylor and Bach](https://arxiv.org/abs/2006.06041) treat performance estimation for inexact proximal operators. Our errors are input displacements with exact output subgradients. A tolerance on the output distance alone defines a different problem.

The proof permits zero radii, ties, and the empty schedule. It treats finite-valued functions. It does not establish sharpness for every fixed intermediate dimension, or for stochastic or relative errors. The novelty designation is provisional. These AI-assisted technical notes have no peer-review or priority claim.

## Reproduction

From the repository root with the pinned Lean and Mathlib toolchain available, run

```text
python -B studies/proximal-shock-profile/scripts/check_small.py
python -B tools/verify_study.py studies/proximal-shock-profile
python -B tools/validate_repo.py --strict-clean
```

The optional [rational checks](scripts/check_small.py) cover 1,555 schedules of lengths zero through four. They are independent of the Lean proof. The repository verifier compiles with warnings as errors and runs the axiom audit and kernel replay. Results are in [verification](verification/verification.txt) and [audit output](verification/audit.txt). Apache-2.0 applies throughout.
