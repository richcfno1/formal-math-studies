# Mode selection in smoothed sharpness-aware dynamics with negative momentum

What can the first two iterates tell us about an eventual oscillation? In the oscillatory window below, two independent projections onto a repeated leading eigenspace guarantee selection of that eigenspace when every $r_n>0$, even if $r_n$ tends to zero. The test determines the amplitude and the eigenspace. The direction within that space can depend on the trajectory. When $hL\ge1$ in the same window, a pair of signs also suffices, including for a simple leading eigenvalue.

For a positive definite self-adjoint $H$, write $L$ for its largest eigenvalue. Set $R(x)=\sqrt{\mu^2+\|Hx\|^2}$ with $\mu>0$. The raw update is

$$
(1+r_n)x_{n+2}=x_{n+1}-hH\left(x_{n+1}+
\frac{c}{h}\frac{Hx_{n+1}}{R(x_{n+1})}\right)+r_nx_n .
$$

Here $h,c>0$ and $r_n$ is any nonnegative, nonincreasing sequence. The effective step is $h/(1+r_n)$ and the momentum coefficient is $-r_n/(1+r_n)$.

| Parameter range | Behavior for arbitrary initial pairs in finite dimension |
|---|---|
| $hL+cL^2/\mu\le 2$ | All trajectories converge to zero. |
| $hL<2<hL+cL^2/\mu$ | Every trajectory has $x_n=(-1)^n u+o(1)$. Nonzero two-cycles exist, and the initial data matter. |
| $hL\ge2$ | Some initial pair escapes at least linearly, even at equality. |

[Technical note](writeup/main.md) · [Core definitions](lean/Dynamics.lean) · [Rank test](lean/Selection.lean) · [Signed criterion](lean/Basin.lean) · [Audit](lean/Audit.lean)

The question extends the quadratic setting of [Bartlett, Long and Bousquet (2023)](https://jmlr.org/papers/v24/23-043.html). It concerns strictly positive smoothing, deterministic initial data and a two-step update. Priority of the combined classification is unverified.

## Reproduction

From the repository root run

```sh
python -B studies/sam-mode-selection/scripts/trajectories.py
python -B tools/verify_study.py studies/sam-mode-selection
python -B tools/validate_repo.py --strict-clean
```

Only the Lean proof establishes the results. The optional trajectory experiment uses double precision and a fixed seed. It tests energy decay, the area identity, selected amplitudes and escape at the threshold.
