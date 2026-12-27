# Optimal writing and exact discrimination of finite play memories

Suppose one actuator controls several backlash elements. We may want to set each element inside a tolerance band. We may instead want to choose an input that separates two sensors that weight these elements differently. Both tasks allow a prescribed amplitude window and a different speed limit in each direction at each time. The limits may drop to zero.

For the first task, one list of at most $n$ turning commands works for every feasible speed calendar, even when future limits are unknown. Any successful input contains the prescribed movements in order, possibly with detours. The excess distance bounds the error in *every* terminal component relative to the canonical solution. For the second task, with integral data, one can search a finite alphabet of words of length at most $n$, independently of the horizon. The actual test signal is obtained by following the selected word on the calendar.

## Problem

The discrete play update is the projection of the old value $p_i$ onto $[z-r_i,z+r_i]$ at command $z$. The finite set of $n$ radii is nonnegative, with ties allowed. For writing we start at $x$ with $|p_i-x|\le r_i$ and $|p_i-p_j|\le |r_i-r_j|$. The target is $l_i\le p_i^{\rm end}\le u_i$. Travel counts the initial move from $x$.

The discrimination objective is

$$
\left|\sum_i(g_i-h_i)p_i^{\rm end}\right|-c\operatorname{travel},\qquad c\ge0.
$$

The two weight vectors may be signed real vectors. The integer data restriction in this part concerns the radii, initial state and input, target bounds, amplitude window and speed limits. The inputs being optimized are real. A hard travel cap is allowed in the writing theorem. It can break the discrimination reduction, even for two slots.

## Formal results

Names below are relative to `Memory`. See the [technical note](writeup/main.md) for the proof and the [audit](lean/Audit.lean) for the full list.

| Result | Lean declarations | Files |
|---|---|---|
| Interval consistency and sharp write length | `Bank.tighten_iff`, `Bank.writable`, `Witness.sharp_count` | Tightening, Routing, Compulsory, Sharp |
| Mandatory ordered excursions and universal toll optimality | `Bank.Tube.compulsory`, `Toll.optimal`, `Bank.Tube.unique`, `Bank.Tube.all_costs` | Contact, Barriers, Compulsory, Cost |
| Sharp stability of the terminal state | `Bank.detour`, `Bank.shadow`, `Bank.Tube.error_bound`, `Witness.sharp_stability` | Stability, NearOptimal, Boundary |
| Exact speed and travel feasibility, causal realization | `Clock.deadline`, `Clock.causal`, `Clock.tracks`, `Bank.feasible_iff` | Calendar, Earliest, Tracking, Feasible |
| Joint rounding and preservation of optimal faces | `Grid.prescribed`, `Grid.Setup.mean_score`, `Grid.Setup.face_iff`, `Grid.Setup.no_hidden_ties` | Grid, Quadrature, Rounding, Search, Faces |
| Finite distinguishing tests and cap obstruction | `Grid.Setup.same_outputs`, `Grid.Setup.short_test`, `Witness.hard_budget` | Discrimination, ShortTests, Main |

## Context and reproduction

The primary model comes from [Brokate, Dreßler and Krejčí, Sections 3–4](https://users.math.cas.cz/~krejci/b19.pdf#page=12). The two constrained inverse problems are posed here. Priority for the results is unverified. We make no claim about continuous time, the computational complexity of finding the best test, or optimal discrimination without advance knowledge of the calendar.

Run at repository root with the pinned Lean and mathlib environment.

```sh
python -B studies/play-memory-routing/scripts/routes.py
python -B studies/play-memory-routing/scripts/scores.py
python -B tools/verify_study.py studies/play-memory-routing
python -B tools/validate_repo.py --strict-clean
```

The first two commands independently enumerate integer trajectories and compare integer and half-grid optima. They are regression checks. The proof uses neither script. Lean compilation, kernel replay and an independent Nanoda check are recorded under [verification](verification/).
