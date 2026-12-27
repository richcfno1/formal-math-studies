# Comparing periodic orbits by the arrangement of two carrying capacities

## 1. Question and scope

Fix a real growth factor $R>1$, two positive capacities $L<H$ and integers $1\le m\le n$. Take a periodic list of $n$ carrying capacities, exactly $m$ of them high. The mathematical model is

$$
x_{d+1}=\frac{R K_d x_d}{K_d+(R-1)x_d},\qquad K_d\in\{L,H\},\qquad x_0>0.
$$

A *pulse* is a high update. Index the pulses in reverse time by $i\in\mathbb Z/m$. The positive integer $g_i$ counts updates from just after pulse $i+1$ through pulse $i$, hence $\sum_i g_i=n$. Every such list determines a periodic capacity sequence up to the choice of origin. No assumption of least period is made. Let $M(g)$ be the arithmetic mean of stock and $W(g)$ the mean squared deviation of **reciprocal stock** on the attracting orbit, both over all $n$ states.

Here is the comparison proposed and proved in this study. Suppose the integer gap vectors $g,h$ are related by

$$
g_i=\sum_{j\in\mathbb Z/m}c_j h_{i-j},\qquad c_j\ge0,\qquad \sum_j c_j=1.
\tag{1}
$$

Call this cyclic smoothing. Then

$$
M(h)-M(g)\ \ge\ L^3\big(W(h)-W(g)\big)\ \ge\ 0.
\tag{2}
$$

Equality of either statistic across the schedules occurs exactly for rotations. For each fixed strict pair satisfying (1) and each fixed $R$, no constant larger than one multiplying the middle term works uniformly in the two capacities. Sections 4–7 prove this, give quantitative estimates in terms of the gaps, and apply them under arbitrary minimum spacing constraints.

The restriction to rotations has content. For $R=3/2$, $L=1/4$, $H=1$, the gaps $(2,1,4)$ and $(2,4,1)$ have equal sums of squared reciprocal stocks $109225/2059$. Their arithmetic means lie in $(0.37933,0.37934)$ and $(0.38016,0.38017)$ respectively. This [rational computation](../scripts/check.py) rules out extending (2) to all permutations of the gaps, since then each vector would smooth the other. This illustration is separate from the formal proof.

### Earlier results and overlaps

* The recurrence is [Bohner and Streipert, *The Beverton–Holt Equation with Periodic Growth Rate*, equation (1.1), pp. 1–2](https://web.mst.edu/bohner/papers/tbhewpgr.pdf#page=2). Their equations (1.2)–(1.3) give the reciprocal transformation. Theorems 1.1–1.2 recall the Cushing–Henson conclusions of attraction and the comparison with average carrying capacity for a nonconstant environment. We compare **two orderings with the same capacities**.
* [Al-Ghassani and AlSharawi, *The effect of maps permutation on the global attractor of a periodic Beverton–Holt model*, abstract](https://doi.org/10.1016/j.amc.2019.124905) consider permuted additive harvesting quotas and the geometric mean. Both the map and objective differ here.
* At $R=2$, the state $z$ in Section 2 is a common multiple of the integer represented by the last $n$ binary inputs, most recent first. As time varies these integers run over the base-two cyclic shifts with multiplicity. The majorization results of [Jenkinson, *Balanced words and majorization*, Section 2](https://doi.org/10.1142/S179383090900035X) and [Vesti, *The most unbalanced words and majorization*, Theorem 2.3](https://arxiv.org/pdf/1501.00871v2#page=6) therefore imply the balanced minimum and the unconstrained clustered maximum for sums of convex functions of $z$ at this radix. Indeed $x=1/(A-z)$ and $(A-z)^2$ are convex on the admissible interval. The balanced binary word has the successive distances of the floor construction in Section 5. This prior minimum at $R=2$ holds at all contrasts.
* Section 5 reduces the second moment to a periodic pair interaction with cost $r^d$ at distance $d$. The qualitative balanced spacing principle also belongs to the theory of one-dimensional convex repulsive interactions. See [Jędrzejewski and Miękisz, introduction and abstract](https://arxiv.org/abs/cond-mat/9903163). We supply an elementary finite proof and an explicit integer defect, then use it to transfer separation to a nonlinear observable.

The specific research target is the uniform sharp comparison (2) under (1), together with its spacing and stability consequences. No priority claim is made for the classical reductions or for the special cases just described.

## 2. Normalization and dynamics

Put $r=1/R\in(0,1)$ and $U=1/(1-r)$. Use stock units in which $L=1/A$, $H=1/(A-U)$ for some $A>U$. Every positive pair is obtained by multiplying such stocks and both capacities by $B>0$. For a given physical pair take $A=UH/(H-L)$ and $B=AL$. The recurrence scales by $B$, the reciprocal variance by $1/B^2$, and both differences in (2) by $B$. The formal comparisons use normalized units. The scaling identities are `all_capacities` and `scale_step`.

Write $x=S(z)=1/(A-z)$. A low update acts by $z\mapsto rz$, a high update by $z\mapsto rz+1$. The whole interval $z<A$ is invariant. In particular the post-pulse vector satisfies

$$
p_i=1+r^{g_i}p_{i+1}.
$$

For the prefix length $d_{ik}=\sum_{j=0}^{k-1}g_{i+j}$ we have $d_{i0}=0$ and $d_{im}=n$. Iterating the affine maps gives

$$
p_i=\frac{\sum_{k=0}^{m-1}r^{d_{ik}}}{1-r^n},\qquad 1\le p_i\le U.
\tag{3}
$$

The upper bound follows by taking a maximum in the recurrence and using $g_i\ge1$. Starting at phase $i$ with any $z<A$, the normalized coordinate after $k$ periods is $p_i+(r^n)^k(z-p_i)$. Thus each positive initial stock converges at the return phase to $S(p_i)$ and the periodic response is unique. The return map in [Dynamics](../lean/Dynamics.lean) is defined by composing the original stock updates. [Pulse](../lean/Pulse.lean) proves (3), positivity, uniqueness and each update formula.

For an observable $f$ of the normalized coordinate let

$$
C_g(f)=\sum_i\sum_{k=0}^{g_i-1} f(r^k p_{i+1}).
$$

Here $p$ always belongs to $g$. These are exactly the $n$ states, each segment starting just after one pulse and ending just before the next. Summing consecutive differences and using the recurrence gives the main identity of [Census](../lean/Census.lean),

$$
C_g(f)-C_g(z\mapsto f(rz))=\sum_i\big(f(p_i)-f(p_i-1)\big).
\tag{4}
$$

Set $V_g=\sum_i p_i$ and $Q_g=C_g(z\mapsto z^2)$. For the first two powers, (4) yields

$$
C_g(z\mapsto z)=mU,\qquad (1-r^2)Q_g=2V_g-m.
\tag{5}
$$

In particular the sum of reciprocal stocks is $nA-mU$, the sum of their squares is $nA^2-2AmU+Q_g$, and $nW(g)=Q_g-(mU)^2/n$. All formal variance comparisons are written with $Q_g$ or with the sum of squared reciprocal stocks. These affine identities justify the variance terminology.

## 3. Two sources of dispersion

Use the constants

$$
\kappa=\frac{(1-r)^2r^n}{2},\qquad
D=(1-r^n)(1-r^2),\qquad \lambda=\frac{2\kappa}{D}.
$$

For integers $0\le a,b\le n$ and $e(b,a)=(b-a)(b-a-1)$, [Discount](../lean/Discount.lean) proves

$$
r^b\ \ge\ r^a+(r^{a+1}-r^a)(b-a)+\kappa e(b,a).
\tag{6}
$$

Indeed the forward differences of $r^j-\kappa j^2$ increase through the required range since the second difference is $(1-r)^2r^j-2\kappa$. Summing the slope inequality to the right or left gives (6). The defect $e$ is nonnegative on integers and vanishes at precisely $a,a+1$.

If $b$ is averaged using weights $c_j$ and its mean is the integer $a$, the correction in (6) averages to $\kappa$ times the variance. Apply this to $d_{ik}$ under (1) for each $k$. By linearity of prefixes and (3),

$$
p_i(g)\le\sum_j c_j p_{i-j}(h).
\tag{7}
$$

Let $F(g)=\sum_i g_i^2$. Sum the inequalities for powers over $i,k$ and retain the correction at $k=1$. The result in [Mix](../lean/Mix.lean) is

$$
(1-r^n)(V_h-V_g)\ \ge\ \kappa(F(h)-F(g)),\qquad
F(h)-F(g)=\sum_{i,j}c_j(h_{i-j}-g_i)^2.
\tag{8}
$$

For $m=1$ both sides vanish directly. For general $m$ equality $F(g)=F(h)$ forces any shift of positive weight to give $g$ identically. Combining (5) and (8) yields $Q_h-Q_g\ge\lambda(F(h)-F(g))$. The second source of dispersion, departure from balanced integer windows, is treated in Section 5 without assuming (1).

## 4. From pulse values to stock on the whole cycle

The pulse vector has $m$ entries, while the stock mean contains $n$. A comparison of pulses alone misses the changing lengths of the segments between them. To bridge the two, introduce a scale $0\le t\le1$ and a family of observables

$$
J_g(t)=C_g(z\mapsto S(tz)),\qquad
G_t(x)=S(tx)-S(t(x-1)).
$$

Equation (4) says $J_g(t)-J_g(rt)=\sum_iG_t(p_i)$. We seek a lower bound for the increase in this sum from $g$ to $h$.

Let $\gamma_t(x)=t(S(tx)^2-S(t(x-1))^2)$. The elementary identity

$$
S(ty)-S(tx)-tS(tx)^2(y-x)
=t^2(y-x)^2S(ty)S(tx)^2
$$

implies, for $x,y\in[1,U]$,

$$
G_t(y)\ge G_t(x)+\gamma_t(x)(y-x),\qquad
\gamma_t(x)\ge 2t^2/A^3.
\tag{9}
$$

For the first inequality subtract the identity at $x-1,y-1$. The remainder is nonnegative by monotonicity of $S$ on $z<A$. For the second, factor the difference of squares using $G_t(x)=tS(tx)S(t(x-1))$ and both reciprocal terms at least $1/A$.

Average the tangent inequality at fixed $x=p_i(g)$ over $y=p_{i-j}(h)$. The mean of $y-x$ is nonnegative by (7), so the lower slope bound in (9) applies **after averaging**. Sum in $i$. [Potential](../lean/Potential.lean) obtains

$$
[J_h(t)-J_h(rt)]-[J_g(t)-J_g(rt)]\ge\frac{2t^2}{A^3}(V_h-V_g).
$$

By (5) the right side equals the drop between $t$ and $rt$ of $t^2(Q_h-Q_g)/A^3$. Thus

$$
J_h(t)-J_g(t)-t^2(Q_h-Q_g)/A^3
$$

does not increase when $t$ is replaced by $rt$. Starting at $t=1$ and iterating, the expression tends to zero since both rewards tend to $n/A$. This is the telescoping argument in [Comparison](../lean/Comparison.lean). With (8) it proves

$$
A^3 n(M(h)-M(g))\ \ge\ Q_h-Q_g\ \ge\ \lambda(F(h)-F(g)).
\tag{10}
$$

The first inequality is (2) in normalized units. By (8) a zero difference in mean or reciprocal variance forces a rotation. A rotation satisfies (1) in both directions, giving the converse. [Rigidity](../lean/Rigidity.lean) formalizes these equivalences.

## 5. Balanced schedules and a uniform quantitative gap

Define the mechanical schedule $b$ and the total window defect $E$ by

$$
b_i=\left\lfloor\frac{(i+1)n}{m}\right\rfloor-
       \left\lfloor\frac{in}{m}\right\rfloor,\qquad
E(g)=\sum_{k=0}^{m-1}\sum_i e(d_{ik},\lfloor kn/m\rfloor).
$$

Shifting an index by $m$ increases both floors by $n$. Thus these are periodic gaps, all positive and summing to $n$. A length-$k$ window of $b$ has value $\lfloor kn/m\rfloor$ or one more. When $kn/m$ is integral, any collection of windows with these two allowed values must take only the first value, since the sum over starts is $kn$.

For any schedule, sum (6) over a window length using $a=\lfloor kn/m\rfloor$. The affine part has a fixed total by $\sum_i d_{ik}=kn$. The schedule $b$ realizes that total exactly. Summing over $k$ and using (3) and (5), [Even](../lean/Even.lean) and [Rigidity](../lean/Rigidity.lean) give

$$
Q_g-Q_b\ge\lambda E(g).
\tag{11}
$$

The vanishing condition identifies the entire cyclic word. Extend the discrepancy $D_j=m d_{0j}-jn$ periodically to nonnegative integers $j$. It really is periodic since $d_{0,j+m}=n+d_{0j}$. At any maximizing phase $i$, $D_{i+k}-D_i=m d_{ik}-kn\le0$. If $E(g)=0$, this forces $d_{ik}=\lfloor kn/m\rfloor$ for every $0\le k\le m$, including the endpoints. Taking differences recovers $b$ from this phase. The converse follows from the mechanical window property. See [Timings](../lean/Timings.lean) and [Balance](../lean/Balance.lean).

Consequently $W$ has a unique minimizer up to rotation for every density. A nonzero term of $E$ is at least two by integrality. Every other schedule is therefore separated by $Q_g-Q_b\ge2\lambda$. We do not assert that this separation constant is optimal.

## 6. Extremizers with a minimum spacing

Write $n=ma+s$ with $a\ge1$, $s\ge0$, and impose $g_i\ge a$. Let $h_0=a+s$ and $h_i=a$ elsewhere. This schedule is feasible. If $s>0$, then $c_j=(g_j-a)/s$ gives (1) exactly. If $s=0$ all schedules coincide. Hence (10) and rigidity prove the unique maximum up to rotation of **both** statistics for every $r$ and every capacity contrast. Substituting this $h$ into (10) gives the explicit stability control

$$
F(h)-F(g)=s^2-\sum_i(g_i-a)^2.
$$

The balanced minimum of $W$ remains feasible because $\lfloor n/m\rfloor\ge a$. Moreover if $m$ divides $n$, uniform weights $c_j=1/m$ turn any schedule into the balanced one. Thus (10) and rigidity give the unique minimum for $M$ as well. [Spacing](../lean/Spacing.lean) proves these specializations. The schedule with $a=1$ has consecutive high seasons and one gap containing all low seasons.

## 7. Sharpness and the arithmetic minimum at weak contrast

We now compare arbitrary schedules at fixed $m,n,r$ without assuming (1). For $0\le z\le U<A$,

$$
A^3 S(z)=A^2+Az+z^2+z^3S(z),\qquad
0\le z^3S(z)\le z\frac{U^2}{A-U}.
$$

Using (5), the sum of the last terms for any schedule is in the interval $[0,T]$ where $T=mU^3/(A-U)$. Thus [Expansion](../lean/Expansion.lean) gives

$$
\left|A^3 n(M(h)-M(g))-(Q_h-Q_g)\right|\le T.
\tag{12}
$$

There is no factor of two because the two remainders lie in a common one-sided interval. Let $A$ tend to infinity. Along any strict pair in (1) the difference $Q_h-Q_g$ is fixed and positive. Combining (10) and (12), the ratio of the first and second terms in (10) is at least one and converges to one. This proves optimality of the coefficient for every such pair. The formal statement `comparison_sharp` is an equivalence quantifying over all $A>U$.

For a schedule outside the rotations of $b$, (11)–(12) give

$$
A^3 n(M(g)-M(b))\ge 2\lambda-T.
$$

In particular the balanced arithmetic minimum is unique up to rotation at every density provided

$$
\frac{mU^3}{A-U}<2\lambda,\qquad
\text{equivalently}\qquad
\frac{H}{L}-1<\frac{2\lambda}{mU^2}.
$$

The condition is sufficient. We draw no general conclusion from its failure at nonintegral spacing. The last expression uses $H/L=A/(A-U)$ and is independent of stock units. [Main](../lean/Main.lean) proves the separation, the arithmetic minimum in this regime and its occurrence for all sufficiently large $A$. It also constructs strict pairs at every $m\ge2$ and integer average gap at least two, so sharpness has nontrivial instances at unbounded periods.

## 8. Checks and limitations

* The Lean types use `ZMod m` with `NeZero m`. A timing has positive gaps of total $n$, forcing $n\ge m>0$. The model includes one pulse and the all-high schedule. No zero population or zero pulse count is used. Powers with integer exponents are natural powers. Differences in real estimates are in the reals, including the potentially negative arguments of $e$.
* The telescoping formulas use the same phase conventions as the composed stock maps. In particular $g_i=1$ gives zero low updates, followed immediately by a high update. The return map calculation checks attraction under the actual recurrence even for $z<0$.
* [The independent tests](../scripts/check.py) use exact fractions. They compose the stock maps as fractional linear transformations and solve for the nonzero fixed point. They cover every ordered composition of $1\le n\le9$, four values of $r$ and two contrasts. There are 4,088 cycles, 2,044 in the certified weak regime, 5,696 extremal comparisons and 2,016 strict midpoint comparisons. The reversal example is a separate test. No Python output or lookup table enters the Lean proof.
* [The audit](../lean/Audit.lean) prints the definitions and the main statements, and checks all 145 named proofs. The [verification log](../verification/verification.txt) and [independent replay](../verification/nanoda.json) cover the formalization. These checks establish the Lean statements within the specified trust base. They do not establish literature priority.
* The search through 2026-12-27 covered all 178 records at the base revision, concurrent topics, and web and arXiv searches on periodic maps, cyclic word majorization, lattice interactions and multimodular scheduling. Targeted searches for Google Scholar, zbMATH, MathSciNet, OEIS, Erdős Problems and formalization repositories had uneven coverage. No equivalent arbitrary-decay sharp comparison under (1) was located. The status is unverified novelty.
* This is a mathematical study of a deterministic recurrence. The results concern periodic trajectories under the stated equations and have no empirical interpretation assumed here. No external review is claimed.
