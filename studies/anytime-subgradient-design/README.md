# Exact last-iterate design for projected subgradients on the line

**Verdict — proved in Lean.** Suppose a one-dimensional projected subgradient algorithm can stop after any of the first $N$ updates. It knows the deadline $N$, the initial radius $R>0$, and a Lipschitz bound normalized to one. Choose the steps before seeing the objective. What is the smallest $C$ for which the actual iterate after **each** update $t$ has objective gap at most $C/t$?

Start with $b_N=1/N$ and fill the vector backwards by

$$
b_i=\min\left\{\frac1i,\ 2\sqrt{\frac{\sum_{j=i+1}^{N} b_j}{N}}\right\},
\qquad W_N=\sum_{i=1}^{N} b_i.
$$

The answer is $C_* = R\sqrt{N/W_N}/2$. The **unique** optimal steps are $h_i=C_* b_i$. If a schedule attains budget $C$, every $h_i\le Cb_i$ and the sum of the deficits is at most $2(C-C_*)W_N$. Explicit error bounds in [the notes](writeup/main.md) give

$$
W_N=\tfrac12\log N+\tfrac12\log\log N+1+\tfrac12\log 2+o(1).
$$

The Lean result here is a two-sided finite inequality with vanishing remainders. The limit notation summarizes its elementary consequence. The schedule depends on $N$. A single horizon-free schedule is a different problem.

## One stopping time

With a **constant** step the smallest worst-case gap after $N\ge1$ updates is $R/(2\sqrt N)$, and the optimal step equals that number. With a **variable** schedule the smallest gap is $R/(2q_N)$ where $q_1=1$ and $q_{k+1}=\sqrt{q_k^2+2q_k}$. In particular $q_N=N-\tfrac12\log N+O(1)$. Both schedules are unique on their active indices.

The source question concerns numerical constants in [Beretta, Cesari, Colomboni and Paudice, arXiv:2607.15980v3, §6](https://arxiv.org/pdf/2607.15980v3#page=12). Their [equation (3)](https://arxiv.org/pdf/2607.15980v3#page=4) counts $n=N+1$ iterates and takes an infimum over positive **constant** steps. The constant-step theorem resolves the normalized $d=1$ case. This study poses the additional variable-step and finite-prefix questions. Larger dimensions remain outside its scope.

## What Lean checks

All names below are in namespace `Last`.

| Module | Theorems | Content |
| --- | --- | --- |
| [Excursion](lean/Excursion.lean) | `convex_objective`, `lipschitz`, `source`, `upper` | Admissible objectives and the two possible origins of the final error |
| [Witness](lean/Witness.lean) | `preimage`, `reduction`, `exact_cap` | Exact worst-case formula for any step vector using a single fixed oracle per instance |
| [Shape](lean/Shape.lean) | `grid_shape`, `descending`, `next_ratio`, `cross_chord` | Backwards construction and intermediate stopping times |
| [Design](lean/Design.lean) | `optimal_grid`, `attainable`, `stability`, `rigidity` | Optimal prefix budget, quantitative stability and uniqueness |
| [Envelope](lean/Envelope.lean) | `step_sandwich`, `three_terms` | Uniform step estimates and finite error bounds for $W_N$ |
| [Terminal](lean/Terminal.lean) | `constant_exact`, `best_constant`, `tight_constant`, `final_attainable`, `final_rigidity` | Exact fixed-terminal minimax values and rigidity |
| [Main](lean/Main.lean) | `q_identity`, `terminal_scale`, `two_steps` | Logarithmic correction at a single terminal time and a worked example |

## Scope and evidence

The function is globally convex and 1-Lipschitz, the feasible set is closed and convex, and a minimizer of value zero lies at the origin. Every update uses a **fixed map** selecting subgradients. Steps may vanish. The universal bound has matching unconstrained witnesses with clipped affine gradients, with no common curvature cap. The analysis determines a supremum and permits witnesses that approach it. It assumes neither stochastic noise nor feedback-dependent steps.

Literature was checked through 2026-12-27. See [the source comparison](writeup/main.md#prior-work-and-scope) and [metadata](metadata.json). The novelty assessment is unverified. These are AI-assisted technical notes with machine-checked proofs and no claim of peer review.

## Reproduction

From the repository root, with the pinned Lean and Mathlib available, run

```sh
python -B studies/anytime-subgradient-design/scripts/check.py
python -B tools/verify_study.py studies/anytime-subgradient-design
python -B tools/validate_repo.py --strict-clean
```

The first command runs independent tests outside the proof. The other commands rebuild the study, replay its Lean declarations and check the repository layout. The [audit](lean/Audit.lean) prints the definitions, theorem types and axiom dependencies.
