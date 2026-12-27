# A forward solution of the two-moment martingale consistency problem

## 1. Inverse problem and scope

Fix a finite initial law $p_0$ on $[-1,1]$. Given a finite sequence of real pairs $(a_i,A_i)$, decide whether there is a martingale with these successive absolute first and ordinary second moments. Can each intermediate law be chosen using only records up to that date, without sacrificing any feasible continuation? How much support is needed? What fails if only pairs of records are checked?

[Leskelä and Vihola](https://arxiv.org/abs/1404.0999) discuss the convex order criterion for martingale couplings of given marginals. In this problem the marginal laws after time zero are unknown. [Beiglböck and Nutz, Theorem 5.1](https://arxiv.org/pdf/1401.4698#page=18) give a finite representation theorem for martingale expectations. For a fixed deterministic start one can take their full-measure set to be the bounded path cube and take the $2n$ observables in the question as coordinates of their test function. A finite path law can then be made Markov by recording the conditional distribution of the next state given the current state at each date. These observations give external context. The formal development starts directly with finite laws.

In [Base](../lean/Base.lean), a law is represented by integration on all real-valued functions, a real linear map. It must have unit mass, be positive on functions nonnegative on the unit ball and depend on only finitely many points. Restrict a finite support to the unit ball and apply the functional to point indicators to obtain ordinary nonnegative weights. A link has a probability kernel with conditional mean equal to the input at every state in the unit ball. In particular every link preserves the signed mean, even though the observable pair omits it. A finite chain of such links defines a martingale by multiplying the successive transition probabilities. Each update needs only rows at the current support points.

## 2. The continuation invariant

Write $R=|X|$ for the current magnitude. For a law $p$, put

$$
a(p)=E_p R,\quad A(p)=E_p R^2,\quad Q_p(y)=E_p[(R-y)_+^2].
$$

Order these potentials by pointwise comparison for $y\ge0$. The value at zero gives the quadratic moment. Conditional Jensen inequalities for the absolute value and the squared hinges show that every martingale transition increases $a$ and all the $Q(y)$. [Potentials](../lean/Potentials.lean) proves the hinge inequality with a supporting affine function, so the kernel argument is elementary.

The induction maintains a reachable law $p$ at the current record such that $Q_p\le Q_q$ for every other reachable law $q$ at that record. Both have the same absolute first moment. If an alternative history can reach a new law $v$ with moments $(b,B)$ one step later, then $Q_p\le Q_q\le Q_v$. Since $(R-y)_+^2\le(R-y)^2$, a necessary test is

$$
a(p)\le b,\qquad B\le b,\qquad
B\ge Q_p(y)+2yb-y^2\quad\text{for all }y\ge0. \tag{1}
$$

Taking $y=b-a(p)$ and using $Q_p(y)\ge A(p)-2ya(p)$ gives

$$
B\ge A(p)+(b-a(p))^2.
$$

This deals with the stationary second moment. The main task is to build a successor of $p$ satisfying the same continuation invariant whenever (1) holds.

## 3. From infinitely many inequalities to one cutoff

Abbreviate $a=a(p), A=A(p), d=b-a$. For $B>A$ define

$$
F(t)=E_p[R\max(R,t)]+td.
$$

This continuous piecewise linear function starts at $A$ and ends at $b$ on the unit interval. There is exactly one $t$ in $(0,1]$ with $F(t)=B$. To see uniqueness, $(F(t)-A)/t$ is nondecreasing for positive $t$, as each term $R(1-R/t)_+$ has this property. Two distinct roots above the starting value would contradict this. [Curve](../lean/Curve.lean) proves the corresponding secant inequality without division.

Let $C=E_p[(t-R)_+]$. A direct split at $R=t$ gives

$$
Q_p(t)+2tb-t^2=F(t)+t(d-C).
$$

Consequently (1) implies $d\le C$. This test at a single cutoff suffices. Set $\alpha=d/C$ when $C>0$, and zero when $C=0$. Then $\alpha\in[0,1]$ and $\alpha C=d$. Leave every input $x$ of magnitude at least $t$ fixed. Otherwise put $w=|x|+\alpha(t-|x|)$ and use the row

| Output | $-t$ | $0$ | $t$ |
| --- | --- | --- | --- |
| Probability | $(w-x)/(2t)$ | $(t-w)/t$ | $(w+x)/(2t)$ |

All three probabilities are nonnegative as $|x|\le w\le t$. Their sum is one and their signed mean is $x$. The absolute moments of the row are $w,tw$. The resulting law $p'$ has moments $a+\alpha C=b$ and $F(t)=B$. A stationary record instead gives the identity link.

This proves one-step sufficiency. Conversely a link implies (1) by Section 2. [Gate](../lean/Gate.lean), [Kernel](../lean/Kernel.lean) and [Update](../lean/Update.lean) formalize the equivalence, including the zero-capacity case. In Lean the cutoff uses classical choice of the unique root in the active case. Its fallback value outside that case does not authorize any failed record.

## 4. Simultaneous optimality at all thresholds

For $y\ge t$ the update preserves the potential exactly. Thus $Q_{p'}(y)=Q_p(y)\le Q_v(y)$. For $0\le y\le t$ the following interpolation inequality is decisive. For every $r\ge0$,

$$
t^2(r-y)_+^2\ \ge\
(t^2-y^2)r^2-2yt(t-y)r+y^2(r-t)_+^2. \tag{2}
$$

There is equality at zero and everywhere on $[t,\infty)$. On $[y,t]$ the slack is $y^2(t-r)^2$. On $[0,y]$ it is $(t-y)r(2yt-(t+y)r)\ge0$. The updated magnitude lies in the equality set. Integrating at $p'$ yields

$$
t^2 Q_{p'}(y)=(t^2-y^2)B-2yt(t-y)b+y^2 Q_p(t).
$$

Integrating at any competing $v$ with the same two moments gives the opposite bound on this expression because $Q_v(t)\ge Q_p(t)$. Hence $Q_{p'}(y)\le Q_v(y)$ everywhere. This establishes the continuation invariant. For the stationary case it follows from $p'=p$. See [Envelope](../lean/Envelope.lean).

[Trace](../lean/Trace.lean) proves the full induction with two different starting laws of equal first absolute moment and ordered potentials. At a common start it follows that acceptance is equivalent to existence. For any prefix and suffix the concatenation is feasible exactly when the prefix passes and the suffix is feasible from the particular output law of that prefix. This argument never assumes that comparison of the squared hinges suffices for a martingale coupling of two fixed laws.

## 5. Endpoints, support and rigidity

For any requested $a\le b\le1$ choose $s\in[0,1]$ satisfying $E_p\max(R,s)=b$. Continuity gives such a level. With $U=\max(R,s)$ one has
$$
E_p U^2=Q_p(s)+2sb-s^2.
$$
For every $y\ge0$ one also has $Q_p(y)\le E_p(U-y)^2$. Thus the strongest lower bound in (1) is exactly $E_p U^2$, and all values from there up to $b$ are attainable. This turns the induction into an exact prediction interval at any accepted prefix. See [Range](../lean/Range.lean) and [next_interval](../lean/Main.lean).

If a support cover already contains zero, each update can add at most two new points, $-t,t$. After $k$ steps from the origin the law therefore uses at most $1+2k$ states. [Support](../lean/Support.lean) proves this bound for every prefix. A count of entire paths would be different.

Suppose two finite laws have identical potentials. If there is any discrepancy in mass at a positive magnitude, take the largest such magnitude $r$ in the union of the two support sets. Choose $y<r$ above or equal to every smaller support magnitude and at least zero. Common masses above $r$ cancel. The potential difference is the discrepancy at $r$ multiplied by $(r-y)^2$, a contradiction. Normalization fixes the mass at zero. [Identify](../lean/Identify.lean) implements this finite separation. It yields the exact characterization in [universal](../lean/Main.lean). A reachable terminal law minimizes all squared hinges simultaneously if and only if its entire absolute-value distribution agrees with that of the scan. This assertion leaves room for different signs and transitions.

## 6. Failure of pairwise tests

Use a zero start and records $(1/4,1/4),(1/2,3/8),(9/16,99/256)$. After the first record the magnitudes are zero and one with masses $3/4,1/4$. From there, the second record uses cutoff $1/2$, and jumping directly to the third uses $7/16$. When the second record is first, its cutoff is $3/4$ and the transition to the third uses $3/16$. These choices certify all three pairs.

Processing both earlier records gives masses $1/4,1/2,1/4$ at magnitudes $0,1/2,1$. At $y=1/4$ the right side of (1) for the third mean is $25/64$, exceeding the requested $99/256$ by $1/256$. This lower bound is attainable because raising the zero atom to $1/4$ gives precisely the requested mean magnitude. [Pairs](../lean/Pairs.lean) checks the cutoff witnesses and the violation. [pair_obstruction](../lean/Main.lean) states the result directly in terms of existence of martingale chains.

## 7. Rational implementation

[The Python scan](../scripts/check.py) sorts current magnitudes. Within one interval of the sorted list let $L$ be the atoms below the candidate threshold, with masses $w_r$. The affine equation gives

$$
t=\frac{B-A+\sum_{r\in L}w_r r^2}{d+\sum_{r\in L}w_r r}.
$$

Skip a zero denominator and grow $L$ until the candidate is no larger than the next breakpoint. The scripted implementation uses rational arithmetic throughout. The Lean proof establishes the unique real cutoff and the transition rule. The particular sorting loop in Python is an independent implementation.

For 14,338 candidate inputs including interval endpoints, a separate calculation solves the level equation from Section 5. Its interval agrees with the update test in every case, with 2,465 acceptances. The script also generates 120 histories of eight dates each from randomly chosen two-atom starts. At each transition it compares the canonical magnitude law to the simulated one. The potential difference is quadratic between successive support magnitudes, so checking endpoints and interior minima tests the full continuum of thresholds. These experiments check the interpretation independently of the formal proofs.

The [search record](../metadata.json) describes the literature and repository checks. This study does not optimize total path count or treat additional prescribed signed moments beyond the mean. The earlier drawdown project constrains running extrema, which do not appear in the data or objective here.
