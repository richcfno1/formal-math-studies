# Fixed-profile precision on a cycle

## What is being optimized?

Let $s$ be a cyclic permutation of a finite nonempty set, with predecessor $r=s^{-1}$. Fix $p_i>0$ with sum one. On the oriented edge $i\to s(i)$ choose stationary forward and backward fluxes $1+b_i$ and $b_i$, with all $b_i>0$. Dividing each by the stationary mass at the **departure** site gives the corresponding rate. The affinity is

$$
A(b)=\sum_i\log\frac{1+b_i}{b_i}.
$$

In the sum of log rate ratios the additional terms $\log p_{s(i)}-\log p_i$ cancel. The unit difference normalizes time. On an ordinary nearest-neighbor ring with at least three sites, stationarity makes net current constant across edges. Choosing the positive orientation and scaling that current to one yields this parametrization for strictly positive rates and nonzero current. For one or two sites the formal model keeps the jump labels distinct, even when destinations coincide.

Work in discrete time. For $\delta>0$, a step from $i$ goes forward with probability $\delta(1+b_i)/p_i$, backward with probability $\delta b_{r(i)}/p_i$, and otherwise holds. Choose any $\delta$ making all three probabilities nonnegative. The minimum of $p_i/(1+b_i+b_{r(i)})$ works. Each incoming mass equals the outgoing mass at stationarity.

Let $e_i$ be real weights summing to one. A forward crossing of edge $i$ adds $e_i$ and a backward crossing subtracts it. A single weight one and the rest zero record net turns through a chosen seam. Write $W_n(e)$ for the accumulated current after $n$ steps, starting from $p$.

We minimize

$$
N(b)=\lim_{n\to\infty}\left(\frac{\operatorname{Var}W_n(e)}{n\delta}+\delta\right)
\quad\text{under}\quad A(b)\le A,\qquad A>0.
$$

The limit is independent of both $e$ and the feasible clock. The raw variance-to-mean ratio tends to $N(b)-\delta$. The distinction matters when clocks differ. [Chiuchiù and Pigolotti, equations (17) and (20)](https://arxiv.org/pdf/1711.00615#page=3) give the background for the clock correction. All path calculations below are discrete. An exponential holding-time construction is outside the formal theorem.

## Inverting the current correction

Choose $v$ to solve

$$
(1+b_i)v_{s(i)}-b_i v_i=b_i p_i,\qquad d_i=p_i+v_i-v_{s(i)}.
$$

The homogeneous system has only zero solutions. At an index with maximal absolute entry, the predecessor equation bounds that entry by the strict factor $b_{r(i)}/(1+b_{r(i)})$ times the maximum. Finite-dimensional linear algebra gives existence and uniqueness. The equation at the predecessor of a minimum entry shows that minimum is positive. Thus

$$
b_i d_i=v_{s(i)},\qquad (1+b_i)d_i=p_i+v_i,\qquad d_i>0,\qquad\sum_i d_i=1.
$$

Conversely every positive $v$ with positive $d$ yields exactly one legal flux vector by $b_i=v_{s(i)}/d_i$. The algebra in this section works for permutations with several cycles as well.

### Identifying the long-run variance

The corrected edge weights $d$ give conditional mean $\delta$ at every site. Indeed the two weighted fluxes at $i$ differ by $(p_i+v_i)-v_i=p_i$. Center each step by subtracting $\delta$. Cross terms with the previous centered sum vanish. Stationarity then gives the exact identity

$$
E(W_n(d)-n\delta)^2=n\left[\delta\sum_i(1+2b_i)d_i^2-\delta^2\right].
$$

To transfer the identity to a unit observable $e$, use that $e_i-d_i=g_{s(i)}-g_i$. For a fixed site $a$ the linear operator $g\mapsto(g_{s(i)}-g_i+g_a)_i$ is invertible. Summing a homogeneous equation first forces $g_a=0$, then one cycle forces $g=0$. For the right side $e-d$ the sum is zero, giving $g_a=0$ again. This is where the one-cycle hypothesis matters.

The correction telescopes to the difference $q$ of endpoint potentials. Both endpoints have law $p$, so the mean is unchanged. Choose $R$ bounding every squared difference of potentials. For $u>0$,

$$
|(x+q)^2-x^2|\le x^2/u+(u+1)R.
$$

With $x=W_n(d)-n\delta$ and $u=\sqrt n$, the difference in variances divided by $n$ tends to zero. This is a quantitative second-moment argument for gradient invariance. See [Wachtel, Vollmer and Altaner](https://arxiv.org/abs/1407.2065) for a broader invariance principle.

Lean evaluates the complete finite path tree by recursion. The terminal test observes the starting site, ending site and centered sum. At each recursion the three outcomes are weighted by their transition probabilities. This representation proves positivity, normalization and both endpoint laws directly, without any independence assumption on successive steps.

## The separable optimization

Put $H(x,v)=\log((x+v)/v)$ and $c(x,v)=x(x+2v)$. Squaring the two weighted flux identities and taking their difference, then summing, gives

$$
N(b)=\sum_i(1+2b_i)d_i^2=\sum_i c(p_i,v_i).
$$

The terms $v_i^2-v_{s(i)}^2$ telescope. Similarly $A(b)=\sum_i H(p_i,v_i)$. Only the positivity constraints on $d$ still couple neighboring coordinates.

For a multiplier $K>0$ define $w(x)=(\sqrt{x^2+4K}-x)/2$. It satisfies $w(x)(x+w(x))=K$. Every candidate $w_i=w(p_i)$ is feasible since

$$
w_j<\sqrt K<p_i+w_i
$$

for every pair. Thus relaxing the neighboring constraints loses nothing at the optimum.

The sum $D(K)=\sum_i H(p_i,w_i)$ decreases continuously and strictly. To find $K$ for a budget $A$, first take constant backward flux $1/(\exp(A/m)-1)$ with $m$ sites. Compute its $v$. At the smallest and largest values of $v_i(p_i+v_i)$ the demands bracket $A$, since the inverse formula holds coordinatewise. This proves existence without any boundary conventions, and gives an interval for bisection.

### Quantitative optimality and the reverse problem

The elementary inequality $\log y\le y-1$ with $y=(x+w)v/[w(x+v)]$ yields, for $x,v,w>0$,

$$
c(x,v)-c(x,w)+2w(x+w)[H(x,v)-H(x,w)]
\ \ge\ \frac{2x(v-w)^2}{x+v}.
$$

Substitute the common $K=w_i(p_i+w_i)$. Let $F(K)=\sum_i p_i\sqrt{p_i^2+4K}$. Summation gives the joint bound

$$
N(b)-F(K)+2K[A(b)-D(K)]\ge
\Delta=\sum_i\frac{2p_i(v_i-w_i)^2}{p_i+v_i}.
$$

The deficit vanishes exactly at the designed flux vector. Thus under $A(b)\le D(K)$ the minimum is $F(K)$ and the loss is at least $\Delta$. Under $N(b)\le F(K)$ the minimum affinity is $D(K)$ and the excess is at least $\Delta/(2K)$. Both optima are unique in the normalized flux coordinates. The remainder controls the transformed coordinates, with no claim of a uniform quadratic distance bound for the raw rates.

## Dependence on the stationary profile

At fixed $K$ the dual value separates as $F(K)+2KD(K)=\sum_i \phi_K(p_i)$, where

$$
\phi_K(x)=x\sqrt{x^2+4K}+2K H(x,w(x)).
$$

Using $w(x)(x+w(x))=K$ gives $\phi_K'(x)=2\sqrt{x^2+4K}$. This is strictly increasing for $x>0$. The supporting-line estimate at any positive mass is therefore strict away from contact.

Let $q_i=\sum_j T_{ij}p_j$ for a nonnegative matrix whose rows and columns sum to one. At the $K$ calibrated to $q$ and $A$, rowwise supporting lines and the column sums imply

$$
N_p(b)-F_q(K)\ge
\Delta_p+\sum_j\phi_K(p_j)-\sum_i\phi_K(q_i)
$$

whenever $A(b)\le A$. The dual difference is nonnegative. It is positive if any $T_{ij}>0$ connects unequal $p_j$ and $q_i$. This proves strict improvement without differentiating the calibrating multiplier with respect to the profile.

Changing the successor permutation while keeping the masses attached to the same labels leaves $F,D$ unchanged. This explains why a cyclic rearrangement can change the optimizing fluxes while preserving the best attainable value. Uniform mixing gives the classical comparison

$$
N(b)\ge \frac{1}{m}\left(1+\frac{2}{\exp(A(b)/m)-1}\right),
$$

strict for nonuniform masses. The homogeneous expression agrees with [Barato and Seifert, equation (22)](https://arxiv.org/pdf/1502.05944#page=3). No novelty is claimed for that expression. The target here is the sharp profile-dependent value and its inverse construction.

## Lean guide

All declarations are in `RingFlow`. The [entry module](../lean/Main.lean) joins the optimization and probability arguments.

| Module group | Selected results |
| --- | --- |
| Flow, Coordinates | `correct_exists`, `recover_potential`, `potential_inj`, `affinity_eq`, `noise_eq` |
| Scalar, Design, Optimum | `tangent`, `calibrate`, `design_noise`, `robust`, `dual_gap`, `pareto`, `optimal` |
| Duality, Mixing, Uniform | `dual_deriv`, `strict_mixing`, `reordered`, `comparison` |
| Walk, Moments | `clock_exists`, `path_mono`, `final_law`, `drift`, `second` |
| Gradient, Deviation, Limit | `gradient`, `telescope`, `unit_mean`, `deviation`, `long_run`, `dispersion` |
| Main | `identifies`, `inverse_precision`, `edge_winding` |

The [numerical checks](../scripts/check.py) solve the cyclic equations by composing scalar affine maps, compute the optimizer by bisection and compare profiles. The short path enumerations test the exact corrected second moment. They are independent sanity checks. All proofs use real arithmetic and arbitrary finite sizes.
