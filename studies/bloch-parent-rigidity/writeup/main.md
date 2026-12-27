# What do three pair correlations determine about a joint measurement?

## 1. Problem and conventions

Let $E$ be a real inner product space. On the unit ball, a labelled outcome has probability $p+\langle y,u\rangle$ at state $u$. This is nonnegative throughout the ball exactly when $\|y\|\le p$. For necessity take $u=-y/\|y\|$ if $y\ne0$ and $u=0$ otherwise. A table is normalized when its scalar coefficients sum to one and its vector coefficients sum to zero. This also bounds each probability by one. For $E=\mathbb R^3$ these are qubit effects in Bloch coordinates, using $pI+y\cdot\sigma$ and states $(I+u\cdot\sigma)/2$. The Lean model begins with affine probabilities on the ball.

Three binary readings have outcomes in $\{-1,1\}$. Their desired means are $\langle a_j,u\rangle$ for $j=1,2,3$. The other data are the correlations of readings $(2,3),(1,3),(1,2)$ at $u=0$. We ask for existence, uniqueness of the eight labelled probabilities as functions of state, and sensitivity to reducing all three marginal vectors by the same factor at fixed correlations.

Group the signs into antipodal pairs. Choose representatives in this order

$$
s_0=(+,+,+),\quad s_1=(+,-,-),\quad s_2=(-,+,-),\quad s_3=(-,-,+).
$$

Write $H$ for the matrix with these columns. Let the two outcomes in pair $i$ have coefficients $(p_i,y_i)$ and $(q_i,z_i)$, respectively. Set

$$
r_i=p_i+q_i,\quad t_i=p_i-q_i,\qquad
d_i=y_i-z_i,\quad b_i=y_i+z_i .
$$

On either member of a pair the three products of readings equal $s_i$. Thus the prescribed correlation vector is $k=Hr$ with $\sum_i r_i=1$. It determines $r$ uniquely by $r_i=(1+s_i\cdot k)/4$. Negative entries preclude a table. We work with normalized nonnegative $r$. [`Calibrated` and `calibrated_iff`](../lean/Main.lean) impose and recover exactly these constraints. In particular, no vector coefficient for a product of two readings is fixed.

## 2. Reduction to four balls

The marginal constraints are $Ht=0$ and $Hd=a$. The kernel of $H$ consists of constant arrays. Consequently $t_i=t$ is common to all pairs and $d_i=v_i-x$ for a single $x\in E$, where $Hv=a$. We can take $v_i=\frac14\sum_j s_{ij}a_j$, writing $s_{ij}$ for component $j$ of $s_i$. Translating all $v_i$ changes only the origin for $x$. In the code, `contrast` multiplies by $H$ and `vertices` supplies this choice of $v$.

The entire set of parents is given by

$$
\sum_i b_i=0,\qquad
\|v_i-x+b_i\|\le r_i+t,\qquad
\|v_i-x-b_i\|\le r_i-t.
\tag{1}
$$

Indeed the first vector inside a norm is $2y_i$ and the second is $-2z_i$. The [coordinate changes](../lean/Effects.lean) are mutually inverse. Adding the two inequalities gives $\|v_i-x\|\le r_i$. Conversely, given such an $x$, choosing $t=0$ and all $b_i=0$ works. The feasible centers form the intersection of four closed balls. This particular symmetric choice suffices for existence. Keeping the remaining coordinates in (1) is essential for uniqueness.

## 3. A quadratic dual and a visibility test

For a probability vector $w$ on the four labels write

$$
m_w=\sum_i w_i v_i,\qquad
C(w)=\sum_i w_i r_i^2,\qquad
V(w)=\sum_i w_i\|v_i\|^2-\|m_w\|^2,\qquad
F(w)=V(w)-C(w).
$$

**Feasibility test.** A parent exists exactly when $F(w)\le0$ for every $w$. At any maximizer $w$, the center $m_w$ then works. In fact

$$
\min_x\max_i(\|v_i-x\|^2-r_i^2)=\max_w F(w).
$$

The proof is direct. The weighted sum of the four residuals at $x$ equals $F(w)+\|m_w-x\|^2$. For the reverse bound take a maximizer on the compact simplex and move towards its $i$th vertex by a fraction $h$. The score changes by

$$
h\big(\|v_i-m_w\|^2-r_i^2-F(w)-h\|v_i-m_w\|^2\big).
$$

A positive linear coefficient $u$ would improve the score at $h=u/(u+\|v_i-m_w\|^2)$. Thus all four residuals at $m_w$ are at most $F(w)$. [`parallel_axis`, `move_score` and `recover`](../lean/Certificate.lean) prove both inequalities. Only the weights require a compact domain, so even completeness of $E$ is unnecessary.

For positive $r_i$, $C(w)>0$. Maximize $V(w)/C(w)$ once. For every scalar $s$ the scaled marginals are feasible exactly when $s^2 V(w)\le C(w)$ at that same maximizer. This includes the case of four identical centers. See [`visibility`](../lean/Boundary.lean).

The independent rational script enumerates the 15 nonempty supports. On each, it solves
$2\langle v_i,m_w\rangle+\lambda=\|v_i\|^2-r_i^2$ together with $\sum_i w_i=1$. It accepts a candidate only after checking all four residuals. A singular support can be skipped. On an affinely dependent maximizing support one can move the weights with fixed sum and fixed mean until a coordinate vanishes. The remaining score is affine on that line and constant at an interior maximum. This is a justification of the finite implementation. Lean proves the dual and recovery without relying on enumeration.

## 4. Exact rigidity

A **contact certificate** at $x$ is a probability vector $w$ with $m_w=x$, all balls containing $x$, and $\|v_i-x\|=r_i$ whenever $w_i>0$. The weighted identity forces $F(w)=0$ and makes $x$ the only possible center. Conversely, whenever some center is feasible, either it has such a certificate or the score maximum is negative and the recovered center is strictly inside every ball. This is [`alternative`](../lean/Boundary.lean).

**Positive masses.** The entire table is unique exactly when some certified $x$ lies on all four spheres and

$$
U=\sum_i u_i\ne0,\qquad u_i=(v_i-x)/r_i.
$$

Here the sum is unweighted. The balancing equation of the contact certificate is $\sum_i w_i r_i u_i=0$, which can hold even if $U\ne0$.

To see why every sphere matters, suppose ball $j$ has slack $\delta>0$. Take $t=\min(\min_i r_i,\delta/6)$ and $b_i=t u_i$ for $i\ne j$. Set $b_j=t(u_j-\sum_i u_i)$. Since $\|u_i\|\le1$, the correction has norm at most $5t$, so (1) holds also at $j$. This gives a second table. The argument covers the strictly feasible alternative as well.

At a tight ball, (1) forces $b_i=t u_i$. Section 5 proves a quantitative version of this implication. If all balls are tight, the entire fiber at that center is therefore

$$
|t|\le\min_i r_i,\qquad tU=0,\qquad b_i=t u_i .
$$

This proves necessity and sufficiency, including a line of distinct solutions when $U=0$ at a certified all-tight center. See [`radial_iff`](../lean/Rays.lean) and [`rigidity`](../lean/Rigidity.lean).

**A missing pair.** Suppose $r_j=0$. Then $x=v_j$ and $t=0$. With $E$ nontrivial, uniqueness is equivalent to feasibility at that center and at most one strict inequality $\|v_i-v_j\|<r_i$. Tight indices force $b_i=0$ by the parallelogram law. A lone slack index is then pinned by the sum constraint. On two slack indices we may put opposite vectors of any sufficiently small positive length. Multiple zero masses are allowed. The exceptional zero-dimensional space would have no such perturbation. See [`pinned_rigidity`](../lean/Pinned.lean).

## 5. Two stability rates

Assume $r_i>0$ and an all-tight contact certificate $(x,w)$ as above. For a parent of the scaled data $sv$ with $0\le s\le1$, write $x'$ for its center, $d'_i=sv_i-x'$ and $\ell_i=r_i-\langle d'_i,u_i\rangle$. Two estimates from [Noise](../lean/Noise.lean) are

$$
\|x'-sx\|^2\le(1-s^2)C(w),\qquad
\sum_i w_i r_i\ell_i=(1-s)C(w).
\tag{2}
$$

The first follows from the dual gap and $F(w)=0$ at the reference data. For the second, expand $\ell_i=(1-s)r_i+\langle x'-sx,u_i\rangle$ and use the balancing equation. Every $\ell_i$ is nonnegative.

For a single pair write $d=d'_i$, $b=b_i$, $u=u_i$ and $r=r_i$. For each sign let $y=d\pm b$ and $R=r\pm t$. Since $\|y\|\le R$, we have $\|y-Ru\|^2\le 2R(R-\langle y,u\rangle)$. Add the two estimates, use $R\le 2r$ and drop the nonnegative contribution of $d-ru$. This gives the [local estimate](../lean/Rays.lean)

$$
\|b_i-t u_i\|^2\le 4r_i\ell_i.
$$

Since $\sum b_i=0$, Cauchy–Schwarz yields $\|tU\|^2\le16\sum_i r_i\ell_i$. If $w_i\ge\mu>0$ for every $i$, (2) gives

$$
\mu\|tU\|^2\le 16(1-s)C(w).
$$

Without this hypothesis, $\sum_i r_i\ell_i\le(1-s)+\|x'-sx\|$. Using $C(w)\le1$ and squaring once more gives

$$
\|tU\|^4\le1536(1-s).
$$

For a unique positive-mass table $U\ne0$, so these estimates bound $|t|$, the difference between each pair's two probabilities at the center. The total parity expectation at that state is $4t$. Constants for $t$ deteriorate as $\|U\|$ tends to zero. No best numerical constant is claimed.

## 6. Sharpness in the Bloch ball

The following coordinates are in the first two dimensions with third coordinate zero. Use $r_i=1/4$, reference center zero and $v_i=u_i/4$. The displayed $u_i$ need not sum to zero since a shared translation has no effect on the marginals. Let $0\le z\le1/2$ and $t=z/8$.

**Fourth root.** Take unit directions $(1,0),(-1,0),(3/5,4/5),(-3/5,4/5)$. Weights $(1/2,1/2,0,0)$ certify contact. The sum of directions is $(0,8/5)$ and any contact weights on the last two directions must be zero. At $s=1-z^4$ use $x'=(0,z^2/4)$ and take $b_i$ equal to $t$ times

$$
(1,0),\quad (-1,0),\quad (5/3,0),\quad (-5/3,0).
$$

**Square root.** Take directions $(0,-1),(0,-1),(3/5,4/5),(-3/5,4/5)$ with weights $(2/9,2/9,5/18,5/18)$. The unweighted sum is $(0,-2/5)$. At $s=1-z^2$ keep $x'=0$ and take $b_i$ equal to $t$ times

$$
(0,-1),\quad (0,-1),\quad (1/3,1),\quad (-1/3,1).
$$

[Plane](../lean/Plane.lean) verifies contact and uniqueness data in dimension three. [Sharp](../lean/Sharp.lean) substitutes both curves into (1) and proves all squared inequalities over the entire parameter interval, including the signs needed before squaring. Thus $8|t|=(1-s)^{1/4}$ and $8|t|=(1-s)^{1/2}$ respectively. The formulas exclude larger uniform exponents in the corresponding classes. They do not classify the optimal exponent separately for every degenerate certificate.

## 7. Relation to previous work

[Yu and Oh, Theorem 4 and supplemental equations (s.21)–(s.22)](https://arxiv.org/pdf/1312.6470#page=8) use the joint expansion for the ordinary unbiased triple problem. Their Fermat–Torricelli sum condition has the freedom to allocate scalar mass across the four pairs. For fixed correlations the four individual budgets must be respected simultaneously. [Grinko and Uola, Theorems 1 and 2](https://arxiv.org/pdf/2407.07711) use Fourier coefficients for general families of binary qubit measurements. [Heinosaari and Kuramochi](https://arxiv.org/abs/1808.10222) study minimality under post-processing. Here uniqueness is literal equality of labelled affine effects, including how probability varies with state.

This study poses the calibrated inverse and noise questions. The literature search is documented in [metadata](../metadata.json). Some indexes could only be searched indirectly. No claim of verified priority or peer review is made.
