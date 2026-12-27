# Latent prevalence from interval reports

## A population question

Let $I$ be a finite set of tests, $H$ a latent binary class with $\Pr(H=1)=p\in(0,1)$, and $Y_i$ their binary results. The conditional positive rates are $r_i$ in class zero and $s_i$ in class one, with $0\le r_i<s_i\le1$. Conditional on $H$ the tests are independent. The observed information consists of

- one mean band $a_i\le \mathbb E Y_i\le b_i$ per test, with $0\le a_i\le b_i\le1$, $a_i<1$ and $b_i>0$,
- any finite collection of positive **lower** and **upper** bounds on off-diagonal covariances. Either side, or both sides, may be absent for any pair.

Pair reports are symmetric. A full mean band $[0,1]$ gives no restriction. Repeated reports are allowed and conflicting bounds can lead to rejection. Consistent orientation is substantive. It excludes tests with zero discrimination and fixes the label symmetry. The task is to identify the possible values of $p$ from the bands alone. A joint sampling confidence region would be a different input.

The off-diagonal rank-one structure is classical. See [Jaffe, Nadler and Kluger, AISTATS 2015, Section 3, Lemma 1](https://proceedings.mlr.press/v38/jaffe15.pdf#page=3), where binary outputs are coded by two signs. They study recovery with known imbalance and estimation with additional information, including third moments. Here no third moments are available, even the means may be uncertain, and the pair graph can be disconnected. [Ma et al.](https://arxiv.org/abs/1706.06660) analyze sparse rank-one completion for worker accuracies in crowdsourcing. The question below concerns prevalence with two unknown rates per test.

## Reduction to standardized loadings

For a response pattern $y\in\{0,1\}^I$, write $P_t(y)$ for the product of the Bernoulli masses with parameters $t_i$. The observed pattern probabilities are

$$
P(y)=(1-p)P_r(y)+pP_s(y).
$$

[Responses.lean](../lean/Responses.lean) proves that these are nonnegative and sum to one. For every subset $S$, the probability that all tests in $S$ are positive is $(1-p)\prod_{i\in S}r_i+p\prod_{i\in S}s_i$. This yields the mean and covariance identities, including the restriction $i\ne j$ on the second one.

$$
\begin{aligned}
d_i&=s_i-r_i,\qquad \sigma=\sqrt{p(1-p)},\qquad x_i=\sigma d_i,\\
m_i&=r_i+pd_i,\qquad \operatorname{Cov}(Y_i,Y_j)=x_i x_j.
\end{aligned}
$$

For a prescribed $d_i>0$, some conditional rates realize the mean band exactly when

$$
d_i\le1,\qquad pd_i\le b_i,\qquad (1-p)d_i\le 1-a_i.
$$

Necessity follows from the two probability bounds. For sufficiency take $r_i=\max(0,a_i-pd_i)$ and $s_i=r_i+d_i$. The last inequality makes $s_i\le1$ in the branch $r_i>0$. The other branch uses $d_i\le1$. In particular [`Panel.loading_iff`](../lean/Scale.lean) lifts **any** vector satisfying the pair reports and

$$
0<x_i\le C_i(p),\qquad
C_i(p)=\sigma\min\left(1,\frac{b_i}{p},\frac{1-a_i}{1-p}\right). \tag{1}
$$

No hidden compatibility problem remains among the chosen means. This independence of the lifts matters when different tests attain different sides of their bands.

## Graph computed before choosing a prevalence

There are two vertices $+i,-i$ for each test. Put $u_i=\log x_i$ and assign signed potentials $u(+i)=u_i$, $u(-i)=-u_i$. An arc $A\to B$ of length $c$ requires $u(B)\le u(A)+c$.

| Report | Arc | Length |
| --- | --- | --- |
| $x_i x_j\ge L$ | $+i\to -j$ | $-\log L$ |
| $x_i x_j\le U$ | $-i\to +j$ | $\log U$ |

Include both orders of the pair. The arc set is invariant under reversing an arc and changing both endpoint signs. Add zero-length loops. Compute path closure on these arcs alone. Reject if a diagonal has negative length. For every finite path length $c$ from $+i$ to $-j$, set $w=\exp(-c)$. The remaining tests are precisely

$$
w\le C_i(p) C_j(p). \tag{2}
$$

The endpoints $i,j$ may coincide even though the original reports were off-diagonal. It suffices to use the shortest length for each ordered endpoint pair, since that length gives the largest $w$.

### Sufficiency of the path test

The formal closure uses a list of all intermediate vertices. At each vertex $v$ keep old lengths and add all sums of previously available lengths into and out of $v$. This is finite even in a cyclic network. [`Panel.splice`](../lean/Routes.lean) proves that in the absence of negative diagonal entries, walks through an already processed vertex can be combined for at most the sum of their lengths. The induction handles the case where both walks visit the newest pivot by deleting the intervening nonnegative loop. Taking the minimum at each step gives the usual cubic-time distance calculation. Lean retains all finite lengths to simplify the proof.

For the converse direction in [`Panel.signed_iff`](../lean/Closure.lean), start unsigned potentials at $v(+i)=\log C_i(p)$, $v(-i)=M$. Choose $M$ large enough that $M+c\ge-\log C_j(p)$ for every retained path from a negative vertex to $-j$. Finiteness guarantees such a number even with isolated tests. Define

$$
y(B)=\min_{A\to B}\{v(A)+c(A,B)\}.
$$

The loop gives $y(+i)\le\log C_i(p)$. By (2) and the choice of $M$, $y(-i)\ge-\log C_i(p)$. The splice lemma proves every arc inequality for $y$. Average $y$ with its negative sign-reflection to obtain

$$
u_i=(y(+i)-y(-i))/2.
$$

This preserves all arc inequalities by the paired structure. Exponentiating gives (1) and the pair reports. Necessity follows by composing the original potential inequalities along each path. Signed difference constraints are a standard tool in [Miné's octagon domain](https://doi.org/10.1007/s10990-006-8609-1). The additional projection here is that of the nonlinear, prevalence-dependent boundary (1).

## Closed formulas and failure certificates

Put $e_i=1-a_i$. The product in (2) is the minimum of nine products. After cancellation the nine entries are

$$
\begin{pmatrix}
p(1-p)& b_j(1-p)&e_jp\\
b_i(1-p)&b_i b_j(1-p)/p&b_i e_j\\
e_i p&b_j e_i&e_i e_jp/(1-p)
\end{pmatrix}.
$$

Every entry must be at least $w$. Thus first require

$$
w\le1/4,\qquad w\le b_i e_j,\qquad w\le b_j e_i.
$$

The remaining test, including the quadratic restriction, is $L_{ij}(w)\le p\le U_{ij}(w)$, where

$$
\begin{aligned}
L_{ij}(w)&=\max\left\{\frac{1-\sqrt{1-4w}}2,\frac{w}{w+e_i e_j},
                 \frac{w}{e_i},\frac{w}{e_j}\right\},\\
U_{ij}(w)&=\min\left\{\frac{1+\sqrt{1-4w}}2,\frac{b_i b_j}{w+b_i b_j},
                 1-\frac{w}{b_i},1-\frac{w}{b_j}\right\}.
\end{aligned} \tag{3}
$$

All divisions in the probability formulas have positive denominators. [`Panel.nine_iff`](../lean/Nine.lean) also guards the square root by the data-only test. In particular Lean's total real square root for negative inputs cannot turn an impossible report into an admissible one.

Take $L$ as the largest lower endpoint, with baseline zero, and $U$ as the smallest upper endpoint, with baseline one. Then [`Panel.identified`](../lean/Intervals.lean) and [`Panel.rejection_iff`](../lean/Failure.lean) give the following complete classification.

1. A negative closed walk, a failed data-only path test, or **two paths** with disjoint ordered endpoint requirements certify rejection. Every rejection has one of these forms. Each path can involve several reports.
2. If there is no lower covariance report, every $0<p<1$ is possible. One can shrink all discriminations to meet arbitrary positive upper bounds. The two excluded endpoints are part of the latent model convention.
3. Otherwise the feasible set, if nonempty, is exactly $[L,U]\subset(0,1)$. A direct lower report gives a positive-to-negative path and forces strict separation from zero and one. Both endpoints have active paths and actual finite probability laws. The same construction realizes each intervening prevalence.

## Combining calibrations

The second result concerns the joint feasible profiles $(p,x)$, where $x$ is the full standardized loading vector. The three models in the following operation may have different prevalences.

**Median law.** Taking coordinatewise medians of three feasible profiles gives another feasible profile. To check any upper product bound, each of its two median coordinates is bounded above by at least two of the three candidate coordinates. Those two majorities intersect, giving a single original product bounding the new one. Lower product bounds follow by the reverse inequalities.

For the caps, the condition $t\le C_i(p)$ for $t>0$ is equivalent to $t^2\le C_i(p)^2$. Apply (3) with $i=j$ to see that its prevalence set is an interval. For $t$ equal to the median loading, at least two original prevalences belong to that interval. Their three-way median belongs to it as well. This proves cap feasibility. [`Panel.median_law`](../lean/Consensus.lean) then constructs conditional rates for the median profile. Taking medians of the conditional rates themselves is unnecessary.

A request consists of a closed interval for prevalence and a closed interval for each loading. Unconstrained coordinates can use $[0,1]$. The [two-request theorem](../lean/Consensus.lean) says that a finite batch is feasible exactly when every subbatch of at most two is feasible. For three or more requests, choose three different ones. By induction obtain a witness after deleting each one in turn. Every request is honored by at least two of these witnesses, so their median profile honors all requests. Including the empty subbatch handles incompatible original data. This is the usual majority argument once the median law has been established.

### Fixed-prevalence band test

For a numerical test of extra loading bands $0<l_i\le x_i\le h_i$ at a fixed $p$, use the same graph. Put

$$
b(+i)=\min(\log C_i(p),\log h_i),\qquad b(-i)=-\log l_i.
$$

For **every** retained path $A\to B$ of length $c$, require $-b(\bar B)\le b(A)+c$, where the bar exchanges the signs. Along with the diagonal test this is necessary and sufficient by [`Panel.calibration_iff`](../lean/Bands.lean). Apply the previous shortest-path construction with both initial signs specified by $b$. Zero lower limits are allowed by the abstract two-request theorem. This logarithmic band test is stated for strictly positive endpoints. The [interval theorem](../lean/Bands.lean) also shows that two feasible calibrated prevalences admit every intermediate prevalence. Take an unconstrained law at that intermediate value and form a median with the two calibrated laws.

## Three reports that force a point

Take four tests with completely unspecified means. The only reports are

$$
x_0x_1\ge a,\qquad x_1x_2\le c,\qquad x_2x_3\ge b,\qquad a,b,c>0.
$$

Writing $V=p(1-p)$, [`Panel.chain_iff`](../lean/Main.lean) gives the exact criterion

$$
V\ge \max(a,b,ab/c).
$$

The indirect term comes from multiplying the two outer inequalities and using $x_0x_3\le V$. It also comes from the path $+0\to-1\to+2\to-3$. Sufficiency is attained by $x_0=x_3=\sqrt V$, $x_1=a/\sqrt V$, $x_2=b/\sqrt V$. With $a=b=t\in(0,1/4)$ the transition at $c=4t^2$ separates impossibility from a nonempty interval. At equality only $p=1/2$ is possible, proved in `Panel.chain_pin`. For example $t=1/8$ and $c=1/16$ give a point despite every test's vacuous mean band.

## Reproducibility and claim boundary

The [rational script](../scripts/check.py) exponentiates lengths instead of approximating logarithms. It uses multiplicative Floyd closure and tests (3) with the quadratic inequality left unsquared. The independent oracle eliminates positive squared loadings directly from monomial inequalities, pairing positive and negative exponents by integer powers. It uses neither signed paths nor (3). The script makes 960 comparisons, reconstructs 451 witnesses in rational fourth powers, checks 640 median profiles and tests 351 instances of the four-test family. These checks are separate from the Lean proof. The complexity statement concerns the compact distance algorithm. Enumerating all retained paths can be much more expensive.

This study formulates the interval problem as a new question motivated by the cited population identities. It does not claim to resolve the source authors' estimation problems. The underlying factorization, path methods and majority argument are prior ideas. The precise contributions under consideration are the sparse interval projection with full lifts, certificates, varying-prevalence median closure and calibration consequences. [Search notes](../metadata.json) record the limits of the literature review.
