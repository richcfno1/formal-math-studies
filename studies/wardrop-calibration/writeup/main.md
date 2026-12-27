# Efficiency certificates for uncertain Wardrop costs

AI-assisted technical notes for the [Lean development](../lean/Main.lean). This document has not undergone peer review.

## 1. The guarantee

Fix a finite catalog of pairs $(d_i,q_i)$ with integer $d_i\ge0$ and real $q_i>0$. Require $q_i\le1$ for $d_i=0$ and include $(0,1)$. A resource of degree $d$ may use **any** multiplier $q$ between two catalog multipliers at that degree, including either endpoint. Resource choices are independent. These are `Catalog` and `Allowed` in [Envelope](../lean/Envelope.lean) and [Routing](../lean/Routing.lean).

A finite set of resources has nonnegative coefficients $a_e$, degrees $d_e$, and allowed multipliers $q_e$. At nonnegative load $x_e$ the true latency is $a_e x_e^{d_e}$. The perceived latency is

$$
g_e(x)=q_e a_e x_e^{d_e}.
$$

Degree zero gives a constant even at zero load. True total cost is $C(x)=\sum_e a_e x_e^{d_e+1}$. A feasible set $F$ may be any subset of the nonnegative orthant. In particular, polynomial link costs are represented by copying the load on each constituent power and requiring the copies to have equal load. A feasible $x$ is an equilibrium when

$$
V(x,y)=\sum_e g_e(x)(y_e-x_e)\ge0\quad(y\in F).
$$

This is the variational form of Wardrop equilibrium. On parallel links with fixed demand it means every used link has minimum perceived cost, as can be seen by moving load between two links. Every user sees the same perceived costs. We do not assume equilibrium existence for arbitrary $F$.

Call $\beta$ safe if $\beta C(x)\le C(y)$ for every such problem, equilibrium and feasible comparison. This avoids any division by costs that could vanish. The reciprocal of the greatest safe factor is the worst ratio of equilibrium cost to optimal cost on instances with positive attained optimum.

[Meir and Parkes, *Playing the Wrong Game*, arXiv:1411.1751v6, Definition 4.3, equation (4) and Theorem 4.4, p. 10](https://arxiv.org/pdf/1411.1751#page=10) give the biased smoothness bound for common perceived costs, with the theorem credited there to Bonifaci et al. In the notation of their inequality, taking $p=1/\lambda$ and $\beta=(1-\mu)/\lambda$ for $\lambda>0$ recovers the per-resource condition used below. The converse for our catalog, equality analysis and simultaneous calibration problem are the questions of this study. Prior art also includes [Brown and Marden's robust mechanism design under uncertain user sensitivity](https://doi.org/10.1109/TAC.2017.2768901). We allow the implemented coefficient of each latency term to vary. The literature review did not establish priority for the combined results.

## 2. Reduction to a scalar multiplier

For $w\ge0$ let

$$
f_d(w,z)=z^{d+1}+w(1-z),\qquad
H_d(w)=f_d(w,z_d(w)),\qquad
z_d(w)=
\begin{cases}
0 & d=0,\\
(w/(d+1))^{1/d}&d>0 .
\end{cases}
$$

For constants require $w\le1$, so $H_0(w)=w$ is the minimum over $z\ge0$. For powers of positive degree, the displayed point is the unique minimizer. This follows without differentiation. Define the tangent remainder

$$
D_d(y,v)=y^{d+1}-v^{d+1}-(d+1)v^d(y-v).
$$

One has $D_0=0$ and $D_{d+1}=vD_d+(y-v)(y^{d+1}-v^{d+1})$. For nonnegative arguments it follows inductively that $D_d\ge0$, strictly for $d>0$ and $y\ne v$. With $v=z_d(w)$, $d>0$, this remainder equals $f_d(w,y)-H_d(w)$. See `line_gap` and `dual_le` in [Modes](../lean/Modes.lean).

The theorem proved by `safe_iff` in [Duality](../lean/Duality.lean) is

$$
\beta\text{ safe}\quad\Longleftrightarrow\quad
\exists\, 0<p\le1,\qquad \beta\le H_{d_i}(p q_i)\quad\text{for every catalog index }i. \tag{1}
$$

To see sufficiency, use the right side to bound $f_d(pq,z)$ below by $\beta$ for all catalog pairs. The function is affine in $q$, so the same inequalities hold between catalog multipliers of one degree. For a single resource write

$$
G=a y^{d+1}-\beta a x^{d+1}-p q a x^d(y-x).
$$

If $x>0$, this equals $a x^{d+1}(f_d(pq,y/x)-\beta)$ and is nonnegative. If $x=0$, the term is $a y^{d+1}$ for $d>0$ and $a y(1-pq)$ for $d=0$, also nonnegative. Thus

$$
C(y)-\beta C(x)=p V(x,y)+\sum_e G_e\ge0. \tag{2}
$$

## 3. Why two links suffice

To prove necessity we construct a supporting pair $(p,\beta)$ and a parallel example attaining it. At a given $p$ call the indices minimizing $H_{d_i}(p q_i)$ active. Put $z_i=z_{d_i}(p q_i)$.

On $[0,1]$ let $L$ be the set of $p$ with some active $z_i\le1$, and $U$ the set with some active $z_j\ge1$. These closed sets cover the interval. Indeed each is a finite union of closed comparison conditions on continuous scalar functions. All $z_i$ vanish at zero, hence $0\in L\setminus U$. If $1\in L$, take $p=1$. Otherwise connectedness gives a point $p\in L\cap U$ with $0<p<1$. This is the content of `bracket_exists`.

Let $\beta$ be the active value. It is positive since for at least one active index $z_i\le1$ and $p q_i>0$. The constant pair $(0,1)$ gives $\beta\le p$. Call an index with $z_i\le1$ low, one with $z_i\ge1$ high. In the interior case, both inequalities are strict at the respective active indices because $z_i=1$ would give $\beta=1>p$.

Now choose coefficients so each link has perceived cost one at $x$. For a positive equilibrium load $x_i$ use $a_i=1/(q_i x_i^{d_i})$ and set $y_i=z_i x_i$.

* If $p=1$, use one active low index with $x_i=1$. Send the remaining comparison flow $1-z_i$ over a second link with true and perceived constant cost one, unused at equilibrium.
* If $0<p<1$, choose active low and high indices $i,j$. Set $x_i=z_j-1$ and $x_j=1-z_i$. Both are positive, and $z_i x_i+z_j x_j=x_i+x_j$.

For both choices the feasible set is the simplex of nonnegative loads with the indicated total demand. Every comparison ties in the perceived variational inequality, and each resource has $G_e=0$ for the displayed $y$. Consequently $C(y)=\beta C(x)$ with $C(x)>0$. By (2), $y$ is socially optimal. The construction is `bracket_witness` in [Pairs](../lean/Pairs.lean). Theorems `safe_exists` and `two_iff` yield (1) for every target, including thresholds below the optimum.

The multiplier at the optimum is unique. If $u$ supports a factor $\gamma$, testing at an active $z_i$ for $p$ gives

$$
\gamma\le \beta+(u-p)q_i(1-z_i).
$$

For $\gamma=\beta$ an active low index forces $u\ge p$ unless $z_i=1$. In that case $1=\beta\le u\le1$ already. An active high index forces $u\le p$ in the interior case. At the boundary $u\le1=p$ is automatic. This is `multiplier_unique`.

## 4. Stability and the equality cases

For positive degree take $z=z_d(pq)$ and $v=xz$. Equation (2) has the exact local term

$$
G=a x^{d+1}(H_d(pq)-\beta)+aD_d(y,v).
$$

Each summand is nonnegative. Keeping only the last product in the recursion for $D_d$ gives

$$
D_d(y,v)\ge (y-v)(y^d-v^d)
\ge (y-v)^2\max(y,v)^{d-1}.
$$

The last inequality follows by factoring out the larger base to power $d-1$ in the difference estimate. Thus the full cost deficit controls the change in comparison load from its prescribed value even at zero equilibrium load. For constants the corresponding decomposition is $G=a x(pq-\beta)+a y(1-pq)$. See [Remainder](../lean/Remainder.lean), especially `edge_stability` and `total_control`.

Equality in (2) requires and suffices for $V(x,y)=0$ and zero local terms throughout. Resources with $a=0$ are unrestricted. When $a>0$, the complete rules in [Rigidity](../lean/Rigidity.lean) are as follows.

* Positive degree requires $y=xz$, and if $x>0$ also $H_d(pq)=\beta$.
* Degree zero requires $pq=\beta$ wherever $x>0$ and $pq=1$ wherever $y>0$.

For every catalog endpoint $q_i$ of the same degree the inequality

$$
p(q-q_i)(1-z)\le H_d(pq)-\beta
$$

holds by testing its supporting line at $z$. In the active case with $\beta<1$ we have $z\ne1$. Thus if $z<1$ the multiplier is the smallest allowed at its degree, while $z>1$ forces the largest. This is a converse to using endpoints in the construction.

## 5. Convexity of the safe region

Fix degrees and an undistorted constant index. Suppose two multiplier vectors $q^0,q^1$ are safe at the same target and are certified by $p_0,p_1$. Their convex combination $q^t=(1-t)q^0+tq^1$ is certified by the harmonic mean

$$
p_t=\frac{p_0p_1}{(1-t)p_1+t p_0}.
$$

Indeed, $p_t q_i^t$ is a convex combination of $p_0 q_i^0$ and $p_1 q_i^1$ with weights proportional to $(1-t)p_1,t p_0$. Every supporting-line inequality is affine in these effective multipliers. This proves `blend_safe` in [Region](../lean/Region.lean). Formally the theorem assumes the blended catalog still meets the catalog conventions, which the shared constant index ensures.

## 6. Choosing a robust gain

Suppose $d>0$ is fixed. Each resource has either degree zero with multiplier in $[h,1]$, $0<h\le1$, or degree $d$ with multiplier in $[1+lt,1+ut]$, where $0<l<u$ and the controller chooses $t\ge0$. For example, a charge proportional to the power part of latency is implemented with a resource-specific factor between $l$ and $u$. The charges determine the choices, and the objective counts true latency.

By `robust_iff` in [Gain](../lean/Gain.lean), a target $\beta$ is possible at gain $t$ exactly when some $0<p\le1$ gives

$$
\beta\le ph,\quad
\beta\le H_d(p(1+lt)),\quad
\beta\le H_d(p(1+ut)).
$$

The safe gains at a given target form an interval by convexity. For optimizing over $t$, define $c$ by

$$
d/u<c<d/l,\qquad H_d(1+lc)=H_d(1+uc)=B.
$$

Existence follows from continuity. At either boundary of that interval one term reaches one at its ideal input $d+1$, while the other is strictly lower. The function $H_d$ increases strictly below the ideal input and decreases strictly above. For example, for $0\le x<y<d+1$, test the line for $x$ at $z_d(y)<1$ to obtain $H_d(x)<H_d(y)$. The reverse proof uses $z_d(x)>1$ above the ideal. Hence the crossing is unique. See [Crossing](../lean/Crossing.lean) and `cross_unique`.

At $t=c$, choosing $p=1$ gives $\min(h,B)$. No gain can exceed $h$. To reach $B$ one needs $p(1+lt)\ge1+lc$ and $p(1+ut)\le1+uc$ by strict monotonicity on the two sides. Multiply the first inequality by $u$ and the second by $l$ and subtract. This forces $p\ge1$, hence $p=1$ and $t=c$. If $h\ge B$, $c$ is the unique optimizer. If $h\le B$, attaining $h$ already forces $p=1$. The optimal gains are exactly those nonnegative $t$ with both $H_d(1+lt)$ and $H_d(1+ut)$ at least $h$.

The [calibration bounds](../lean/Calibration.lean) also quantify the price of a misplaced gain. Write $v=1-z_d(1+lc)>0$, $w=z_d(1+uc)-1>0$ and $\Delta=B-\beta$. For every safe pair $(t,\beta)$,

$$
vl(c-t)\le\Delta,\qquad
vw(u-l)(t-c)\le [w(1+ut)+v(1+lt)]\Delta.
$$

For the first bound test at the lower crossing minimizer and use $p\le1$. For the second use both minimizers and multiply their inequalities by $w(1+ut)$ and $v(1+lt)$ respectively, eliminating $p$. When the constant cap binds strictly, $\Delta$ is measured from the uncapped crossing value.

## 7. Several independently calibrated powers

Let $j$ range over a finite family with degrees $d_j>0$ and bands $0<l_j<u_j$. The controller chooses all gains $t_j$ at once. Define $c_j,B_j$ by the individual crossing construction. With the same constant cap, the exact simultaneous optimum is

$$
\beta_*=\min\big(\{h\}\cup\{B_j\}_j\big).
$$

The upper bound follows by retaining each pair of endpoint tests separately. All crossings together attain it since the same $p=1$ works for every term. In fact every optimal vector satisfies

$$
t_j\ge0,\qquad
H_{d_j}(1+l_jt_j)\ge\beta_*,\qquad
H_{d_j}(1+u_jt_j)\ge\beta_* \quad\text{for every }j .
$$

To prove necessity, choose a binding term. If it is constant, $p=1$ follows from the cap. A binding positive degree forces $p=1$ by the preceding crossing argument. Conversely these separate tests at one are sufficient. Thus the optimal set factors into a product of scalar intervals, even though a target below the optimum generally requires searching for a common multiplier. See [Portfolio](../lean/Portfolio.lean) and `joint_optimum` in [Bottleneck](../lean/Bottleneck.lean). If degrees repeat, the formal model permits the full hull of their endpoint multipliers at that degree. The linear test gives the same certificate as testing each pair. An empty family leaves the constant cap alone.

## 8. Examples and checks

For affine latency, $H_1(x)=1-(x-2)^2/4$. The crossing is $c=2/(l+u)$ with $B=1-(u-l)^2/[4(l+u)^2]$. In the cap regime the exact gain interval is described by both $(lt-1)^2\le4(1-h)$ and $(ut-1)^2\le4(1-h)$ with $t\ge0$.

For $d=2$, $h=1$, $l=47/196$, $u=194/49$, the crossing is at gain one. Its two minimizing arguments are $9/14$ and $9/7$, and the common value is $243/343$. [Main](../lean/Main.lean) proves the affine formulas, this quadratic optimum and the uniqueness of its gain.

The [numerical test](../scripts/check.py) searches the lower envelope by bisection, reconstructs parallel examples and tests independent feasible comparisons. It also checks gain perturbations over a range of positive degrees, including narrow uncertainty bands and binding caps. Floating-point tests play no role in the Lean proof. The [README](../README.md#verification) points to exact replay and audit records.
