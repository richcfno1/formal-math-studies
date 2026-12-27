# Optimal winding precision on a ring with prescribed stationary masses

How little can a winding count fluctuate when the stationary mass of **every** site is prescribed? The usual affinity bound only uses the number of sites. It is strict whenever the required profile is nonuniform.

Take positive masses $p_i$ summing to one, a cyclic successor $s$, and a total affinity budget $A>0$. Measure time in units of one expected net turn. The forward and backward fluxes on edge $i$ are $1+b_i$ and $b_i$, with $b_i>0$. The budget requires $\sum_i\log((1+b_i)/b_i)\le A$.

**One scalar equation determines the unique optimum.** Choose $K>0$ by

$$
w_i=\frac{\sqrt{p_i^2+4K}-p_i}{2},\qquad
\sum_i\log\frac{p_i+w_i}{w_i}=A .
$$

The optimal backward fluxes and the minimum clock-corrected dispersion are

$$
b_i^*=\frac{w_{s(i)}}{p_i+w_i-w_{s(i)}},\qquad
N_*=\sum_i p_i\sqrt{p_i^2+4K}.
$$

The best value is independent of the cyclic order of the masses. The optimal fluxes typically depend on that order. A doubly stochastic averaging that mixes unequal masses strictly lowers the best value. [The technical note](writeup/main.md) gives a stability bound and the converse optimization along the frontier.

## An example with four sites

At $A=4$, equal edge affinities mean $b_i=1/(\exp(1)-1)$. The entries below are rounded numerical illustrations.

| Masses in cyclic order | Equal edge affinities | Optimized |
| --- | ---: | ---: |
| $1/2,1/4,1/8,1/8$ | 0.607708 | 0.589404 |
| $1/2,1/8,1/4,1/8$ | 0.593670 | 0.589404 |
| $3/8,3/8,1/8,1/8$ | 0.588588 | 0.569871 |
| $1/4,1/4,1/4,1/4$ | 0.540988 | 0.540988 |

## What the formal result measures

Start the uniformized walk in stationarity. For a step size $\delta>0$ small enough for nonnegative holding probabilities, let $W_n$ count net crossings of one fixed edge in $n$ steps. The objective is

$$
N=\lim_{n\to\infty}\left(\frac{\operatorname{Var}(W_n)}{n\delta}+\delta\right).
$$

The additive correction accounts for the deterministic discrete clock. Lean proves this limit for every admissible clock and for any signed edge weights summing to one. Each candidate may choose its own feasible step size. The study does not optimize a common fixed step size or formalize a continuous-time limit.

[Barato and Seifert, equation (22)](https://arxiv.org/pdf/1502.05944#page=3) give the homogeneous benchmark. [Pietzonka, Barato and Seifert](https://arxiv.org/abs/1605.07542) give a wider fluctuation bound. The inverse problem with all masses prescribed is posed here. The [search record](metadata.json) describes the prior-art check and its limits. These technical notes carry no priority or peer-review claim.

## Reproduction

Start with [Main.lean](lean/Main.lean) for `RingFlow.inverse_precision` and `RingFlow.edge_winding`. The [audit](lean/Audit.lean), [kernel replay](verification/verification.txt) and [Nanoda record](verification/nanoda.json) cover the formal development.

```sh
python -B studies/ring-current-precision/scripts/check.py
python -B tools/verify_study.py studies/ring-current-precision
python -B tools/validate_repo.py --strict-clean
```

The independent [numerical script](scripts/check.py) checks 960 profiles and exhausts paths up to four steps for 80 of them. The Lean proof uses no numerical certificates.
