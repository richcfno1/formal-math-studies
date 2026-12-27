# Sharp robust sampling and stability for convex Lipschitz recovery

## 1. Problem and antecedents

A nonadaptive experiment places finitely many sensors on $[0,1]$. The unknown real function $f$ is convex and $1$-Lipschitz, with arbitrary vertical translation. Sensor $i$ occupies $x_i$ and has a known nonnegative noise bound $\delta_i$. Its reading $y_i$ satisfies $|y_i-f(x_i)|\le\delta_i$, with two exceptions.

* Up to $u$ readings are erased. Their locations are reported.
* Up to $v$ readings are arbitrarily replaced. Their locations are hidden.

There is no independence assumption. Repeated locations correspond to separate sensors subject to the same fault counts. A recovery rule receives the erasure set and readings, and for every record that can occur it must output a convex $1$-Lipschitz function. We ask whether its uniform error on $[0,1]$ can be bounded by $E$ against every admissible function and observation. We also ask for all feasible designs at common noise, their optimal values under minimum spacing, and the exact cost of moving a near-optimal design to an optimal one.

[Bonito, Cohen, Dahmen, DeVore, Petrova and Siegel (2026)](https://arxiv.org/abs/2606.04190) study convex function sampling and reconstruction. Their [equation (1.24)](https://arxiv.org/pdf/2606.04190#page=4) additionally imposes $|f|\le1$. Their [Theorem 2.2(iii)](https://arxiv.org/pdf/2606.04190#page=8) gives the noiseless one-dimensional uniform-error rate of order $1/m$. Their [Section 6, equations (6.4)–(6.9) and Lemma 6.1](https://arxiv.org/pdf/2606.04190#page=36), uses closure under suprema to reconstruct a convex function. These ideas motivate our model and upper bound. See also [Ettehad and Foucart (2021), Section 1](https://doi.org/10.1137/20M1328476), on optimal recovery with bounded observation errors. The finite robust questions in this section are formulated here. In particular, the impossibility of finite error with too few functioning sensors uses the absence of a height bound.

[Shape.lean](../lean/Shape.lean) uses functions on the real line, with requirements only on $[0,1]$. The chord condition for $l<t<r$ is

$$(f(t)-f(l))(r-t)\le(f(r)-f(t))(t-l),$$

equivalent to lying below every chord. The directed Lipschitz inequality is required for both orders of every pair. Sensor labels are natural numbers in a finite set $S$. Arrays extend beyond $S$ without constraints. Guarantees hold for all completions of unavailable data, including erased entries and unused labels. Counts of faults are upper bounds, so extraneous labels can be discarded.

## 2. Exact ambiguity and a shape-preserving rule

For fixed observed data, let $\mathcal F$ be the set of compatible functions. This family may be nonconvex because the hidden replacement set can vary. A necessary condition for recovery with error $E$ is

$$\tag{1} f(t)-g(t)\le 2E\quad (f,g\in\mathcal F,\ 0\le t\le1).$$

It is sufficient as well. For any nonempty family the supremum at each $t$ is finite by comparison with one member. The rule

$$A(t)=\sup_{f\in\mathcal F} f(t)-E$$

lies within $E$ of every compatible value. It is convex and $1$-Lipschitz, since passing to suprema preserves the two inequalities and constant shifts preserve them. Its output need not be a member of $\mathcal F$. We place no requirements on records that cannot occur. The formalization in [Ambiguity.lean](../lean/Ambiguity.lean) gives the actual rule and proves `recover_iff`.

Define for $t,a\in[0,1]$

$$H_i(t,a)=
\delta_i+\frac{|x_i-t|-(2a-1)(x_i-t)}{2}
=\begin{cases}
\delta_i+a(t-x_i)&x_i\le t,\\
\delta_i+(1-a)(x_i-t)&x_i\ge t.
\end{cases}$$

**Directional test.** A rule with error $E$ exists if and only if

$$\tag{2}
\forall D\subseteq S,\ |D|\le u+2v,\quad
\forall t,a\in[0,1],\quad \exists i\in S\setminus D,\ H_i(t,a)\le E.$$

For sufficiency, take two compatible functions $f,g$. Remove the common erasures and both possible sets of replacements. At the remaining sensors $|f(x_i)-g(x_i)|\le2\delta_i$. Function $f$ has a supporting line through $(t,f(t))$ with slope $2a-1\in[-1,1]$. Specifically, take the supremum of $-1$ and all left secant slopes at $t$. The chord condition bounds these by every right secant slope, and the Lipschitz condition bounds their absolute values by one. This also works at the endpoints. The supporting line for $f$ and Lipschitz upper bound for $g$ imply

$$f(t)-g(t)\le 2H_i(t,a)$$

at every remaining sensor. Hence (2) gives (1).

Conversely, if (2) fails, choose $z>E$ with $z\le H_i(t,a)$ on all remaining sensors. Finiteness makes this possible, even when none remain. Put

$$g(w)=|w-t|,\qquad f(w)=\max\{g(w),\,2z+(2a-1)(w-t)\}.$$

Both functions have the required shape. At common good sensors they differ by at most $2\delta_i$, so the midpoint of their values is a legal reading for both. Split $D$ into a common erased set of size at most $u$ and two disjoint sets of size at most $v$ each. On either replacement set, report the function value of the candidate whose reading there is good. Now both candidates are compatible, yet $f(t)-g(t)\ge2z>2E$. This proves the exact reduction in `recovery` and explains the factor two for hidden faults.

A finite error bound exists exactly for $|S|>u+2v$. Indeed any surviving sensor has $H_i(t,a)\le1+\max_i\delta_i$. The minimum error is attained. If (2) failed at the infimum, the same strict margin would exclude an interval above it. See `threshold` and `optimal` in [Main.lean](../lean/Main.lean).

## 3. A finite heterogeneous test with sharp certificates

Fix a deletion $D$ from (2). Set $w_i=E-\delta_i$, and call a surviving site active when $w_i\ge0$. Other sites cannot help. The two endpoint requirements are

$$\exists i,\ x_i\le w_i,\qquad \exists j,\ 1-x_j\le w_j,$$

with witnesses among surviving sites. They follow by taking $(t,a)=(0,0)$ and $(1,1)$. For $0<a<1$ each active site covers

$$[x_i-w_i/(1-a),\ x_i+w_i/a].$$

Consider every partition of the active sites into nonempty $L,U$ with $x_i<x_j$ for all $i\in L,j\in U$. Thus a cut never splits a tied group. For each pair $p=(i,j)\in L\times U$ write

$$G_p(a)=(x_j-x_i)a(1-a)-w_i(1-a)-w_j a.$$

The exact additional test at this cut is that for every $a\in[0,1]$ some crossing pair has $G_p(a)\le0$. If all gaps were positive at some $a$, it would be interior. The furthest right reach from $L$ would be strictly below the furthest left reach from $U$. Their midpoint would be uncovered. Conversely an uncovered $t$ partitions the active sites at $t$. The endpoint requirements ensure both sides are present, and every crossing gap is positive. This is `covered_iff` in [Cuts.lean](../lean/Cuts.lean).

For each pair put $D_p=x_j-x_i>0$, $Z_p=D_p+w_i-w_j$ and $\Delta_p=Z_p^2-4D_pw_i$. Define

$$l_p=\max\left(0,\frac{Z_p-\sqrt{\max(0,\Delta_p)}}{2D_p}\right),\qquad
r_p=\min\left(1,\frac{Z_p+\sqrt{\max(0,\Delta_p)}}{2D_p}\right).$$

The positive set of $G_p$ on $[0,1]$ is the open interval $(l_p,r_p)$, empty when $l_p\ge r_p$. Lean's real square root gives zero on negative arguments. Completing the square proves this convention includes all degeneracies.

**Three-site certificate.** The cut passes exactly when there are pairs $p,q$ sharing their left or right endpoint with $r_p\le l_q$. A single pair can play both roles.

Indeed, absence of a common positive direction yields a pair $p$ minimizing $r_p$ and a pair $q$ maximizing $l_q$ with $r_p\le l_q$. Suppose no certificate sharing a site exists. Every interval must be nonempty. At $a=r_p$ the two gaps $G_p,G_q$ are nonpositive. Each of the two pairs formed by switching the right endpoints shares a site with each original pair. Its lower endpoint must lie strictly below $r_p$, and its upper endpoint strictly above $l_q$. Thus both switched gaps are positive at $a$. Their sum equals $G_p(a)+G_q(a)$ by cancellation, a contradiction.

[Certificates.lean](../lean/Certificates.lean) proves the shortening argument. [ThreeSites.lean](../lean/ThreeSites.lean) proves `finite_deletions`, which tests finitely many subsets, cuts and pairs with elementary arithmetic and square roots.

Three sites are sometimes essential. Take $x=(0,175,401)/401$, $\delta=(0,75,0)/401$, $E=100/401$ and no faults. For the cut after the second site, using indices $0,1,2$, pair $(0,2)$ works up to $a=9/20$ and pair $(1,2)$ works from there onward. The first pair fails at $1/2$, and the second fails at $1/3$. Pair $(0,1)$ works across the other cut. The exact verification `triple_sharp` shows that no single pair suffices on the second cut. This is sharpness for the specified per-cut certificate.

## 4. Equal noise and the stride condition

Now sort $m$ slots as $0\le x_0\le\cdots\le x_{m-1}\le1$ and let all $\delta_i=r\ge0$. Put

$$h=u+2v+1,\qquad m=qh+w,\qquad 0\le w<h.$$

Henceforth $m\ge h$, so $q\ge1$. Write $E=r+R$. The exact criterion is

$$\tag{3}
x_{h-1}\le R,\qquad 1-x_{m-h}\le R,\qquad
x_{i+h}-x_i\le4R\quad(0\le i<m-h).$$

For necessity, delete the first or last $h-1$ indices to obtain the endpoint bounds. For a stride gap delete its $h-1$ interior indices. Take $t$ at the midpoint of the gap and $a=1/2$. Every surviving reading has $H_i$ at least $r$ plus one quarter of the gap.

For sufficiency, after any allowed deletion every block of $h$ indices contains a survivor. The first and last survivors give the exterior bounds. If a point were uncovered, the nearest survivors to its left and right would bracket it, with index difference at most $h$. Their separation is at most $4R$ by (3), using the right endpoint bound if a full step to the right no longer fits. For bracketing sites $x_i,x_j$, the two strict failures would give

$$R<a(1-a)(x_j-x_i)\le(x_j-x_i)/4,$$

a contradiction. See `stride` in [Stride.lean](../lean/Stride.lean). In particular the worst error for a fixed array is $r$ plus the maximum of the two endpoint quantities and all quarter-strides.

## 5. Optimal separated designs

Impose $x_j-x_i\ge(j-i)\tau$ for $i\le j$. Assume $0\le\tau\le1$ and $(m-1)\tau\le1$. These restrictions include the unconstrained case $\tau=0$. Write $P_\tau(R)$ for the set of sorted, separated designs satisfying (3). Its minimum feasible excess is

$$\tag{4}
R_*=\max\left\{(h-1)\tau,\ \frac{h\tau}{4},\
\frac{1+(h-w-1)\tau}{4q-2}\right\}.$$

The first bound comes from packing $h$ sensors at either end. The second follows by taking a stride when available. At $m=h\ge2$ it follows from the first, and for $m=h=1$ from the two endpoint constraints and $\tau\le1$.

For a stronger version of the third bound let $w\le j<h$ and $0\le k<q$. Repeated stride inequalities starting at $j$ give an upper bound at $j+kh$. Running back from $j+(q-1)h\ge m-h$ gives a lower bound. Together they say

$$\tag{5}
0\le R-(h-1-j)\tau+4kR-x_{j+kh}
\le (4q-2)R-1-(h-w-1)\tau.$$

The right side must be nonnegative. When it vanishes, $h-w$ consecutive slots per full block are pinned. See `pinned` and `lower` in [Bounds.lean](../lean/Bounds.lean).

For attainment put

$$L=1-(m-1)\tau,\quad A=R-(h-1)\tau,\quad B=4R-h\tau.$$

The transformed sequence $x_i-i\tau$ must be nondecreasing in $[0,L]$, with stride increments at most $B$, first block at most $A$ and last block at least $L-A$. At $R\ge R_*$, both $A,B$ are nonnegative and $L\le2A+(q-1)B$. Therefore

$$\tag{6} U_i(R)=i\tau+\min\{L,A+\lfloor i/h\rfloor B\}$$

is feasible. It is coordinatewise greatest by the stride bounds and the rightmost location limit. Reflection gives the coordinatewise least design $V_i(R)=1-U_{m-1-i}(R)$. These constructions are certified in [Design.lean](../lean/Design.lean) and [Envelope.lean](../lean/Envelope.lean). The main theorem `separated` links `Plan` to the original recovery rule and gives the least total error $r+R_*$.

### Repeated versus distinct sites

At $\tau=0$ write $\rho=1/(4q-2)$. The minimum total error is $r+\rho$. Every optimizer satisfies

$$x_{j+kh}=(1+4k)\rho\qquad(w\le j<h,\ 0\le k<q).$$

Thus if $h-w>1$ every optimizer has collisions. If $h=w+1$, small positive $\tau$ leaves (4) equal to $\rho$ and supplies distinct optimizers. For every $R>\rho$ small positive $\tau$ gives a strictly increasing feasible grid regardless of the remainder. [Free.lean](../lean/Free.lean) proves the exact strict feasibility criterion `distinct_iff`.

For example, one hidden replacement and no erasures give $h=3$. With seven slots $\rho=1/6$ and both levels $1/6,5/6$ require at least two copies. With eight slots the same error is possible at spacing $1/12$, using $(0,1,2,8,9,10,11,12)/12$.

## 6. Exact completion and repair

For arbitrary interval requirements $l_i\le x_i\le c_i$ an additional pair test is necessary. Define

$$N_{ij}=\left\lceil\frac{\max(i-j,0)}h\right\rceil,\qquad
F_{ij}(R)=(i-j)\tau+N_{ij}B.$$

All feasible designs satisfy $x_i-x_j\le F_{ij}(R)$. For $i\le j$ this is spacing. For $j<i$ take full strides backwards and one shorter step if needed. A short final step ending at index $i'\ge h$ is bounded by a full preceding stride in the transformed coordinates. If $i'<h$, the first block gives the bound $A\le B$ since then $h\ge2$ and $R\ge(h-1)\tau$. The proof `Plan.increment` explicitly treats this case. Also $F_{ij}\le F_{ik}+F_{kj}$ by subadditivity of the ceiling and $B\ge0$.

Assume $R\ge R_*$. The exact completion conditions are

$$\tag{7}
V_i(R)\le c_i,\qquad l_i\le U_i(R),\qquad l_i\le c_j+F_{ij}(R)\quad\text{for all } i,j.$$

For sufficiency define

$$X_i=\min_j\{\min(c_j,U_j(R))+F_{ij}(R)\}.$$

The term $j=i$ gives both upper bounds. The pair test, the lower requirements on $U_i$, and the increment inequalities for $U$ give $l_i\le X_i$. Applying the increment inequalities for $V$ yields $V_i\le X_i$. The triangle inequality for $F$ gives all increments for $X$. Taking reverse pairs recovers separation, and taking forward strides recovers (3) together with the endpoint bounds. Any other completion is bounded above by $X$. See `completion_iff`, `BoxTest.completion` and `Plan.le_roof` in [Completion.lean](../lean/Completion.lean).

Given an arbitrary vector $y$, use $l_i=y_i-\varepsilon$, $c_i=y_i+\varepsilon$. The least uniform adjustment to a feasible design is therefore

$$\tag{8}
\max\left\{
\max_i(V_i-y_i),\quad\max_i(y_i-U_i),\quad
\frac12\max_{i,j}(y_i-y_j-F_{ij})
\right\}.$$

The diagonal ensures nonnegativity. This derives `repair_iff` from (7).

## 7. Global stability and sharp constants

An exact bound for every ordered difference on $P_\tau(R)$ is

$$S_{ij}(R)=\min\{F_{ij}(R),\,U_i(R)-V_j(R)\}.$$

It is attained by $x_k=\min\{U_k(R),V_j(R)+F_{kj}(R)\}$, which pins $x_j=V_j(R)$. [Distance.lean](../lean/Distance.lean) proves attainment and the upper bound. Taking the worst cases in (8) gives the directed uniform distance from $P_\tau(R)$ to $P_\tau(T)$ for arbitrary $R,T\ge R_*$,

$$\tag{9}
\max\left\{\max_i (U_i(R)-U_i(T)),\quad
\frac12\max_{i,j}(S_{ij}(R)-F_{ij}(T))\right\}.$$

Reflection accounts for the other endpoint term. At $R\ge T$, nesting makes this the Hausdorff distance as well. `near_iff` expresses (9) as an equivalence for every candidate tolerance.

With free spacing and $T=\rho$, the pair term can be eliminated completely. For $R\ge\rho$ the exact distance from the feasible designs to the optimizers is

$$\tag{10}
\boxed{\displaystyle\max_{0\le k<q}
\min\left\{1-(1+4k)\rho,\ (1+4k)(R-\rho)\right\}.}$$

The first term of (9) equals (10) by (6). Beyond the full blocks, both upper envelopes are clipped at one. To see that the second term cannot increase the maximum, put $n=N_{ij}$. If $n\ge q$, then $4n\rho>1$ while $S_{ij}(R)\le1$. Otherwise

$$\frac12(S_{ij}(R)-4n\rho)
\le\min\{(1-4n\rho)/2,\,2n(R-\rho)\}.$$

Both right-hand terms are bounded by the corresponding terms at $k=n$ in (10), since $(4n+2)\rho\le1$. This proves the reduction.

For $(4q-3)(R-\rho)\le\rho$, the distance is exactly $(4q-3)(R-\rho)$. For $q=2$, writing $d=R-\rho$, it is $\max\{\min(5/6,d),\min(1/6,5d)\}$, with an initial slope five, then a plateau before linear growth resumes. [Stability.lean](../lean/Stability.lean) proves `stability` and `sharp_constant`. The theorem `uniform_stability` in [Main.lean](../lean/Main.lean) states (10) directly in terms of the original recovery guarantee.

## 8. Verification, experiments and scope

[Audit.lean](../lean/Audit.lean) records the formal definitions and checks every statement. [Independent rational checks](../scripts/check.py) compare the two-edge certificate with all edge pairs on 4,992 heterogeneous cuts, including 72 requiring two edges. On 200 additional pointwise queries the script constructs two indistinguishable candidates and matches their separation to upper bounds obtained directly from Lipschitz and chord inequalities. The checks also test the stride formula by direct deletion on 4,620 grid and fault-count combinations, check 364 constrained optima and repairs, and verify 9,828 anchored extremizers. The experiments supply no proof inputs.

This study is limited to one-dimensional convex Lipschitz recovery with predetermined locations. The heterogeneous test decides feasibility for fixed sites. The closed-form optimal design and stability formulas use a common noise bound. The supremum rule is an existence construction, and no running-time bound for computing it is asserted. Literature coverage and the unverified priority status are recorded in [metadata.json](../metadata.json). This work has no peer review.
