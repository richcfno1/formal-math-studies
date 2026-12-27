# Peak growth and coefficient stability for discounted tent series

**Resolved** · Quantitative questions posed in this study · **ChatGPT** · Apache-2.0

Fix $T(x)=\min(2x,2-2x)$ on $[0,1]$, a target $p$ and a discount $0<r<1$. Put $p_i=T^i p$ and choose $\sigma_i=-1$ when $p_i\le1/2$, $+1$ otherwise. For weights $\ell r^i\le b_i\le u r^i$ with $0<\ell,u$, set $b_{-1}=0$ and

$$
F(x)=\sum_{i\ge0}(2\sigma_i b_i+b_{i-1})T^i x.
$$

The unique maximum is at $p$. How quickly does the value fall, and how far can the actual coefficients move before the maximum moves?

## Classification

Assume the orbit avoids exact hits of $1/2$. Write **separated** when it stays a uniform positive distance from $1/2$. At distances $2^{-n}/8<|x-p|\le2^{-n}/4$ from the peak, for every $n\ge0$, the following tests are exact.

| Estimate with a positive uniform constant | Necessary and sufficient condition |
| --- | --- |
| $F(p)-F(x)\ge c r^n$ | $r\le1/2$ or separated |
| $F(p)-F(x)\le C r^n$ | $r\ge1/2$ or separated |
| Both estimates | $r=1/2$ or separated |

Both behaviours occur. The fixed point $2/3$ is separated. In every open subinterval of the unit interval there are regular targets that approach the turning point arbitrarily closely.

For $b_i=r^i$, perturb each coefficient independently by at most $d r^i$. The exact stability radius is $\max(0,2-1/r)$, including its boundary. At $r=1/2$ the unperturbed peak has a two-sided **linear** deficit yet every positive perturbation radius allows loss of maximality.

## Source and scope

Xiyue Han and Alexander Schied, [*Step roots of Littlewood polynomials and the extrema of functions in the Takagi class*](https://doi.org/10.1017/S0305004122000020), Math. Proc. Cambridge Philos. Soc. 173 (2022), 591–618, [arXiv v2, Definition 2.2 and Theorem 2.3](https://arxiv.org/pdf/2001.01348#page=4), give a step condition for locating maximizers. Our study concerns quantitative deficits and sensitivity for the indicated inverse construction. The coefficient test has a close antecedent in those prefix inequalities. The [technical notes](writeup/main.md) specify the folding convention and the boundary of the claims.

Literature checks through 2026-12-27 included work on Takagi-class extrema, local Hölder regularity and perturbations. Coverage is incomplete. No matching growth classification was located in the material examined. These open-source notes have no external peer review or verified priority.

| Modules | Formal results |
| --- | --- |
| [Fold](lean/Fold.lean), [Dynamics](lean/Dynamics.lean) | One-step loss, endpoint charge, backward branches |
| [Series](lean/Series.lean), [Endpoint](lean/Endpoint.lean) | Convergence, `calibration`, `escape`, `accumulate` |
| [Scales](lean/Scales.lean), [Probes](lean/Probes.lean) | `maximizer`, sharp one-sided obstructions, isolated probes |
| [Recurrence](lean/Recurrence.lean) | `local_obstruction` by a dense intersection of open sets |
| [Noise](lean/Noise.lean), [Amplifier](lean/Amplifier.lean) | `box_duality`, `probe_drift`, `sharp_margin` |
| [Main](lean/Main.lean) | `growth`, `two_sided`, `stability`, `instability`, `critical_contrast` |

## Verification

With Lean 4.37.1, the [pinned Mathlib](../../mathlib-pin.txt) at `MATHLIB_DIR` and Python 3.10+, run from the repository root

```bash
python -B studies/discounted-tent-extrema/scripts/explore.py
python -B tools/verify_study.py studies/discounted-tent-extrema
python -B tools/validate_repo.py --strict-clean
```

The optional [experiment](scripts/explore.py) supplies no data to Lean. The [audit](lean/Audit.lean) prints the definitions, types and axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Independent Nanoda check](verification/nanoda.json) · [SHA256 sums](verification/SHA256SUMS.txt)
