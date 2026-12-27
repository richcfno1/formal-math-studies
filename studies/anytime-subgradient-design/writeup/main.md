# From one-dimensional trajectories to optimal last-iterate schedules

## The three questions

Consider projected subgradient updates on the real line

$$
x_t=P_S(x_{t-1}-h_t g(x_{t-1})),\qquad |x_0|\le R,\quad x_0\in S.
$$

Here $S$ is closed and convex, $0\in S$, $f(0)=\min_S f=0$, and $f$ is convex and globally 1-Lipschitz. The map $g(x)\in\partial f(x)$ is fixed throughout the run. The freedom to choose its value at a kink makes the lower bound delicate. Revisiting one point cannot trigger a different oracle reply.

Fix $R>0$. Write $E_t(h)$ for the supremum of $f(x_t)$ over all these instances and starts. The steps are predetermined nonnegative reals. For a positive integer $N$ we study three design criteria.

| Available steps | Criterion | Sharp minimum |
| --- | --- | --- |
| Constant | $E_N$ | $R/(2\sqrt N)$ |
| Arbitrary | $E_N$ | $R/(2q_N)$ |
| Arbitrary, stop anywhere from $1$ to $N$ | $\max_{1\le t\le N}t E_t$ | $R\sqrt{N/W_N}/2$ |

The quantities $q_N$ and $W_N$ come from different backwards constructions. For example, with $N=2$ and $R=1$ the three minima are $1/(2\sqrt2)$, $1/(2\sqrt3)$ and $1/\sqrt3$. The last number is a budget on time times the error. The first two numbers are errors.

The Lean type `Instance` supplies the projection as a map satisfying membership and the variational inequality $(P_S(y)-y)(P_S(y)-z)\le0$ for every $z\in S$. This characterizes the ordinary Euclidean projection. A globally supporting map bounded by one implies convexity and the Lipschitz estimate, as proved in `convex_objective` and `lipschitz`. Conversely, every global subgradient of a convex 1-Lipschitz objective has magnitude at most one, by testing the supporting inequality to the left and right. The universal predicate `Cap h R t r` expresses $E_t(h)\le r$. Our arguments use all upper bounds $r$, so no assumption that a worst trajectory attains its supremum is needed.

## Exact calculation for any fixed schedule

Put $A_t=\sum_{j=1}^t h_j$ and

$$
\Phi(d,s)=\max_{0\le u\le 1}u(d-us).
$$

For $d,s\ge0$, a maximizing slope is $1$ if $s=0$ and $\min(1,d/(2s))$ otherwise. The theorem `exact_cap` gives the following formula in the equivalent form of inequalities for every slope.

$$
E_t(h)=\max\left(\Phi(R,A_t),\ \max_{1\le i\le t}\Phi(h_i,A_t-A_i)\right).
$$

At $t=0$ only the first term occurs. The two origins are the initial radius and a step whose size could account for the entire distance just after it.

### Pulling a secant back through the steps

Take a nonzero terminal point $y=x_t$ and let $u=f(y)/|y|$. This slope lies in $[0,1]$. Going backwards, suppose $y$ is obtained from $x$ with step $\eta$ and $u|y|\le f(y)$. If $|y|\le\eta$, stop. Otherwise projection and $|g(x)|\le1$ force $x,y$ to have the same sign. For example, if $y>\eta$, the projection inequality with $z=0$ gives $x-\eta g(x)\ge y$, hence $x>0$. The support at $x$ and optimality at zero give $g(x)\ge0$, so $x\ge y$. The support at $y$ now gives $g(y)\ge u$, $f(x)\ge ux$, and therefore $g(x)\ge u$. The negative side follows by reversing signs. Thus

$$
|y|+\eta u\le |x|,\qquad u|x|\le f(x).
$$

Repeated application of `retreat` yields `source`. Each successful backward step pays $\eta u$ in distance. Multiplying the resulting estimate by $u$ proves the upper bound. A terminal point at zero costs nothing.

### Placing an excursion at a prescribed step

To show necessity, use $S=\mathbb R$ and

$$
f_{\varepsilon,u}(x)=
\max_{-1\le v\le u}\{vx-\varepsilon v^2/2\},
\qquad
g_{\varepsilon,u}(x)=\max(-1,\min(u,x/\varepsilon)).
$$

For $\varepsilon>0$, the displayed $g$ is the maximizing $v$ and supplies the same supporting map for the entire trajectory. The theorem `quadratic_upper` bounds the gap above the supporting line by $(y-x)^2/(2\varepsilon)$. There is no shared curvature bound across $\varepsilon$. Since $g\le u$, starting at $R$ gives $x_t\ge R-uA_t$. Testing $v=u$ in the objective loses at most $\varepsilon/2$ from the first quadratic.

For the term indexed by $i$ fix $u>0$. Choose $\varepsilon<R$ so small that every positive step satisfies $h_j u\ge2\varepsilon$. On the central interval where $g(z)=z/\varepsilon$, the map at step $j$ is multiplication by $1-h_j/\varepsilon$. Every target $|y|\le\varepsilon$ has a preimage in $[-\varepsilon,\varepsilon]$. Use $z=y$ for a zero step. Otherwise choose

$$
z=\frac{-\varepsilon y}{h_j-\varepsilon}.
$$

Indeed $|z|\le u\varepsilon$ since $u(h_j-\varepsilon)\ge\varepsilon$. This also verifies that $z$ lies in the linear part of the gradient. Applying `preimage` to step $i-1$ produces a valid initial point with $x_{i-1}=-\varepsilon$. Then $g(x_{i-1})=-1$ and $x_i=h_i-\varepsilon$. Using $g\le u$ on the suffix yields

$$
f(x_t)\ge u\big(h_i-u(A_t-A_i)\big)-u\varepsilon-\varepsilon u^2/2.
$$

If the quadratic test failed, one could choose $\varepsilon$ below half the strict violation and get a contradiction. Slope zero is automatic. The theorem `reduction` states that checking just this two-parameter family is equivalent to checking the full projected problem. These witnesses work with unique gradients. They require an arbitrarily small core and permit a start chosen for the test being witnessed.

## Simultaneous guarantees through a deadline

Define $b_N=1/N$, $T_i=\sum_{j=i+1}^N b_j$, and, in decreasing order of $i$,

$$
b_i=\min(1/i,2\sqrt{T_i/N})\quad(1\le i<N),\qquad
W_N=\sum_{i=1}^N b_i.
$$

The construction uses linear time and a running suffix sum. In Lean `prep` counts backwards from $N$ and `prep_tail` identifies that sum with the difference of two cumulative sums. All active indices are positive.

### Two constraints force the full schedule

Assume $E_t(h)\le C/t$ for all $1\le t\le N$. This forces $C\ge0$ and $h_i\le C/i$ by the last term at time $i$. At the deadline, a bound $u(d-us)\le C/N$ for all $u\in[0,1]$ implies, for every $A\ge1/N$,

$$
d+\frac{CA-s}{N\sqrt{A/N}}\le 2C\sqrt{A/N}.
\tag{1}
$$

This is the test at $u=1/(N\sqrt{A/N})$. The restriction $A\ge1/N$ keeps $u$ feasible. In particular $T_i\ge1/N$ whenever $i<N$, because the last step is $1/N$.

Work backwards. The last coordinate satisfies $h_N\le Cb_N$. If all subsequent coordinates satisfy their bounds, the actual suffix $s$ is at most $CT_i$. With $d=h_i$ and $A=T_i$, (1) proves the second bound $h_i\le 2C\sqrt{T_i/N}$. This proves the full coordinatewise domination `step_dominance`.

Apply (1) once more with $d=R$, $A=W_N$, $s=A_N$. The nonnegative deficit gives

$$
C\ge C_*=\frac R{2\sqrt{W_N/N}},\qquad
\sum_{i=1}^{N}|Cb_i-h_i|=CW_N-A_N\le2(C-C_*)W_N.
$$

The final bound is `stability`. At $C=C_*$ every active step is prescribed.

### Why intermediate stopping times add no further cost

Use $h_i=Cb_i$ and $R\le2C\sqrt{W_N/N}$. The recurrence gives $1/N\le b_i\le1/i$ and

$$
b_{i+1}\le b_i\le2b_{i+1}.
$$

For the upper ratio, the case $b_{i+1}=1/(i+1)$ follows from $1/i\le2/(i+1)$. Otherwise $T_{i+1}\ge1/N$ gives $\sqrt{T_{i+1}/N}\le T_{i+1}$. Thus $T_i\le3T_{i+1}$, which suffices for the ratio. Monotonicity follows from the increase of both candidate bounds as one moves backwards, with the endpoint covered separately.

Write $B_t=\sum_{j=1}^t b_j$. Since the increments decrease, $B_t$ lies above every chord. In particular $B_t\ge tW_N/N$. For $i<t$, the crucial chord is

$$
B_t-B_i\ge t b_i^2/4.
$$

At $t=N$ this is the square-root constraint defining $b_i$. At $t=i+1$ it follows by multiplying $(i+1)b_i\le2$ by $b_i\le2b_{i+1}$. These two endpoints suffice, by `cross_chord`.

For $d\le2Ca$, $s\ge Ca^2 t$ and $u\ge0$, the square $(atu-1)^2\ge0$ gives $u(d-us)\le C/t$. Take $a=\sqrt{W_N/N}$ for the initial radius and $a=b_i/2$ for each earlier crossing. For a crossing at time $t$ itself use $h_t\le C/t$. This proves every upper bound, completing `attainable` and `rigidity`.

## Size of the optimal budget

Write $W=W_N$ and $H=\frac12\log N$. For $H>3$ put $P=H+1+\log2+\tfrac12\log H$. The theorem `three_terms` gives the following finite bound.

$$
-\frac{3}{2(H-3)}-2\sqrt{\frac{H-3}{N}}
\ \le\ W-P\ \le\
\frac{1+\log2+\tfrac12\log H}{2H-1}.
$$

In particular $W=\tfrac12\log N+\tfrac12\log\log N+1+\tfrac12\log2+o(1)$. This last line uses the usual limits of the displayed remainders. The finite bound is what Lean checks.

The proof depends on controlling the prefix mass where the square-root constraint is active. If $b_i<1/i$, the lower bound $T_i\ge1/N$ gives $2i<N$. Then $T_i\ge(N-i)/N\ge1/2$. Every step is at most $2\sqrt{W/N}$, so $B_i\le2i\sqrt{W/N}$, whereas $2i\sqrt{T_i/N}<1$. Combining gives $B_i^2T_i\le W=B_i+T_i$, hence $B_i\le3$. Therefore for $W\ge3$

$$
\min(1/i,2\sqrt{(W-3)/N})\le b_i\le\min(1/i,2\sqrt{W/N}).
$$

For $a>0$ one has

$$
1+\log((N+1)a)-a \le\sum_{i=1}^N\min(1/i,a)\le1+\log(Na)
$$

with $Na\ge1$ needed only on the right. The proofs `harmonic_lower` and `harmonic_upper` induct on $N$, applying $\log z\le z-1$ to ratios on the reciprocal branch. On the transition step $ka<1\le(k+1)a$ of the upper estimate, use $(1-ka)((k+1)a-1)\ge0$.

First $b_i\ge\min(1/i,1/\sqrt N)$ by the same $T_i\ge1/2$ calculation for the strict branch. Thus $W\ge H$. The upper comparison now gives $W\le1+\log2+H+\tfrac12\log W$. Use $\log(W/H)\le W/H-1$ and rearrange. For the lower comparison use $a=2\sqrt{(H-3)/N}$ and $\log(H/(H-3))\le3/(H-3)$.

## One terminal time

For constant step $\eta\ge0$, all crossing terms are bounded by $\eta$, which the last term achieves. Thus

$$
E_N=\max\{\eta,\Phi(R,N\eta)\}.
$$

Putting $u=1/\sqrt N$ gives $E_N\ge R/\sqrt N-\eta$. Balancing the bounds forces $\eta=R/(2\sqrt N)$ at optimality. The square argument proves attainability. In the source normalization with Lipschitz bound $L>0$, dividing $f$ by $L$ converts the original step to $L\eta$. Translation by a nearest minimizer and subtraction of the minimum give the normalized problem. A nearest minimizer exists because the minimizer set is closed, convex and nonempty. Thus the original optimal step and error are $R/(2L\sqrt{n-1})$ and $LR/(2\sqrt{n-1})$ for $n\ge2$. This rescaling and indexing translation are explanatory, while Lean proves the normalized statements.

For variable steps at one terminal time, normalize the cap to one. Begin at the last step with $d_N=1$ and put $d_i=2\sqrt{\sum_{j>i}d_j}$. This time there are no earlier deadline constraints $1/i$. Formula (1) with the budget denominator set to one shows backwards that $h_i\le C d_i$ under error cap $C$. The initial-radius test and the same square argument give $C_{\min}=R/(2\sqrt{\sum d_j})$. Equality forces all steps, by `final_rigidity`.

Let $q_k$ be the square root of the last $k$ normalized steps' total. Then $q_1=1$ and $q_{k+1}^2=q_k^2+2q_k$. Lean's `q n` represents $q_{n+1}$. For adjacent values $x=q_k$, $y=q_{k+1}$ one has $x+1/2\le y\le x+1$ and

$$
|2(1+x-y)-(\log y-\log x)|\le1/x-1/y.
$$

Both $2(1+x-y)$ and $\log y-\log x$ lie between $1-x/y$ and $y/x-1$, and the length of this interval is $(y-x)^2/(xy)$. Summing telescopes, and $N/2\le q_N\le N$ yields `terminal_scale`,

$$
|2(N-q_N)-\log N|\le1+\log2.
$$

Thus optimizing for a single deadline gives error of order $1/N$ in one dimension. Requiring every earlier stopping time to satisfy the same inverse-time target incurs the growing budget quantified above.

## Independent checks and edge conventions

[The Python script](../scripts/check.py) uses exact fractions for 13,824 projected trajectories with asymmetric gradient clipping and 3,072 backwards constructions of a delayed crossing. It includes zero steps. A separate calculation with 50-digit decimals maximizes over all origin quadratics at each prefix for deadlines $1$ through $40$, $80$ and $256$. Its tolerance is $10^{-40}$. It also checks the mass expansion at $500$, $1{,}000$, $10{,}000$ and $100{,}000$. These calculations are outside the Lean proof.

For $R=1$, the computed prefix budgets, rounded to nine decimal places, are

| $N$ | $1$ | $2$ | $8$ | $32$ | $80$ | $256$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $C_*$ | 0.500000000 | 0.577350269 | 0.869624213 | 1.475059237 | 2.151086282 | 3.545619875 |

The radius is positive for necessity, since the witness may start anywhere inside a small interval. At $R=0$ the first update starts at an optimizer and the same core argument need not apply. The schedule is only constrained on indices $1,\dots,N$. Natural subtractions occur in backwards indices with explicit bounds. All work differences are real subtractions. Divisions by an index in the schedule matter only at positive indices. At $N=1$ both designs use the single step $R/2$.

## Prior work and scope

- [Beretta, Cesari, Colomboni and Paudice, arXiv:2607.15980v3](https://arxiv.org/abs/2607.15980v3), Assumptions 1 and 2, Definition 2, equation (3), Theorems 3 and 4, and the [open numerical constants question in §6](https://arxiv.org/pdf/2607.15980v3#page=12), provide the source problem. The present constant-step result concerns dimension one. The broader finite-dimensional question remains open here.
- [Zamani and Glineur](https://doi.org/10.1137/24M1717762) study exact last-iterate guarantees across dimensions and optimal decreasing steps. Their dimension-independent lower bounds allow the adversary to choose the dimension.
- [Dewasurendra, Anytime Last Iterates in Fixed Dimension](https://andotheror.github.io/p/anytime-last-iterates-in-fixed-dimension.pdf) develops suffix bounds and horizon-free schedules for fixed dimension. Here `Anytime` is explicitly a **finite** set of inequalities at a known deadline, and the time multiplier is $t$.
- [Zoll and Grimmer](https://arxiv.org/abs/2607.19240) characterize optimal fixed-step methods for the dimension-independent problem, allowing general matrices of coefficients.

The deadline formulation, scalar reduction, witness construction and finite design questions were developed for this study. The search through 2026-12-27 did not establish priority. No claim is made for higher dimensions, adaptive schedules, noisy gradients, a shared smoothness constant, or optimization over arbitrary first-order algorithms. The one-dimensional formulas depend on the ordering of points on a line.
