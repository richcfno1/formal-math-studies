# Prescribing a node in an open positive moment model

## 1. Question and answer

Fix $n\ge1$ and $0\le L<U$. An admissible observation vector has the form

$$
m_k=\sum_{i=1}^n a_i x_i^k,\qquad 0\le k<2n,\qquad
L<x_1<\cdots<x_n<U,\qquad a_i>0.
$$

Call the ordered pair $(x,a)$ a rule for $m$. The zeroth moment records total mass. There is no normalization. The Lean type `Rule` uses indices starting at zero, and all comparisons of observations stop before $2n$ even though the underlying sequences are infinite.

Suppose an independent measurement requires the support to contain $z$. Among all admissible $p$ having that node, minimize

$$
\max_{0\le k<2n}\frac{|p_k-m_k|}{t^k},\qquad t>0.
$$

The target may occupy **any** ordered position. More generally, let $d_k\ge0$ with at least one positive entry, and ask for the least $e\ge0$ such that $|p_k-m_k|\le e d_k$. A zero width fixes that observation exactly. `Hit` asserts feasibility at a specified budget. `Best` requires a witness at the budget and a lower bound against every other feasible budget. This distinction matters because the parameter domain is open.

For the geometric choice $d_k=t^k$, put

$$
\ell_i(u)=\prod_{j\ne i}\frac{u-x_j}{x_i-x_j},
\qquad R(z)=(t+z)\sum_i\frac{\ell_i(-t)^2}{(x_i-z)a_i}.
$$

**Attainment theorem.** Let $m$ have an admissible rule. Away from its support, the minimum exists if and only if

$$
 R(z)<R(U)\quad\text{or}\quad R(L)<R(z).
$$

When it exists the minimum is $|1/R(z)|$, the unique optimal rule has observations

$$
 p_k=m_k+\frac{(-t)^k}{R(z)},
$$

and all measured errors saturate. Here $R(U)<0<R(L)$ for $t>0$. At an original node the unperturbed rule already gives the minimum zero. The formula away from the nodes avoids both division at a pole and inversion of a zero response.

**Gap theorem.** On each $(x_i,x_{i+1})$ the two equations

$$
R(l)=R(U),\qquad R(r)=R(L)
$$

have unique solutions with $x_i<l<r<x_{i+1}$. Every target in the gap is feasible for some finite budget. Exactly the targets in $[l,r]$ have no minimizer. In particular even a target at an endpoint of this smaller interval has no best fit.

See [Attainment](../lean/Attainment.lean), [Gaps](../lean/Gaps.lean) and [Main](../lean/Main.lean). Sections 2–5 below establish these results. Sections 6–7 relate them to simultaneous uncertainty and sensitivity.

## 2. Which data admit a rule?

Write $H(q)_{ij}=q_{i+j}$ for $0\le i,j<n$ and set

$$
H_0=H(m),\qquad H_1=H((m_{k+1})_k),\qquad A_z=H_1-zH_0.
$$

The exact certificate is $A_L\succ0$ and $-A_U\succ0$. Necessity follows by evaluating the corresponding quadratic forms on polynomials $v$ of degree less than $n$. For instance $v^\top A_L v=\sum_i(x_i-L)a_i v(x_i)^2$. Interpolation detects any nonzero $v$.

Conversely, adding the two forms gives $(U-L)H_0\succ0$. Use $H_0$ as the inner product matrix. An orthonormal eigenbasis $v_i$ of the symmetric operator $H_0^{-1}H_1$ gives dual vectors $u_i=H_0 v_i$ and eigenvalues $x_i$ with

$$
 H_0=\sum_i u_i u_i^\top,\qquad H_1=\sum_i x_i u_i u_i^\top.
$$

The shift of Hankel rows gives $u_i(k+1)=x_i u_i(k)$. Duality $v_i^\top u_j=\delta_{ij}$ rules out both a zero first coordinate and a repeated eigenvalue. The localizing inequalities evaluated at $v_i$ place $x_i$ strictly inside the interval. Taking $a_i=u_i(0)^2$ gives the required rule. The second expansion covers the last observation of degree $2n-1$. This construction also works in dimension one.

The region is convex by positivity on segments. Every admissible vector has a full neighborhood of admissible data, as follows quantitatively from Section 6. To see continuity of the inverse, normalize the masses by $m_0$ and take the compact parameter space $[L,U]^n\times[0,1]^n$. In the graph closure, weak ordering and the exact moment identities survive. Strict positivity of both forms forces the evaluation map to be injective and hence onto. Testing with coordinate vectors in its image forces distinct nodes and positive values of both $(x_i-L)a_i$ and $(U-x_i)a_i$. Thus the limiting rule is still interior. Uniqueness, proved next, and the closed graph with compact target give continuity. The formal argument in [RangeContinuity](../lean/RangeContinuity.lean) handles arbitrary topological parameter spaces.

## 3. Alternating order, rigidity and tail weights

Write $m\preceq p$ if $(-1)^k(m_k-p_k)\ge0$ on the observed indices. For any positive $r_1,\ldots,r_d$ with $d<2n$, the difference functional of the two rules is nonnegative on $\prod_j(r_j-u)$. Equality forces agreement on the first $d+1$ observations. This follows by multiplying one factor at a time in the basis $(-u)^k$. All coefficients through degree $d$ are positive.

Let the two rules be $(x,a)$ and $(y,b)$. If $x_i\ge y_i$, test the difference on

$$
 (x_i-u)\prod_{j<i}(x_j-u)^2\prod_{j>i}(y_j-u)^2.
$$

All surviving terms have the opposite weak sign. This proves equality of the observed data. In case of a strict reversal, take the first such index. Then $x_j\le y_j<y_i$ for $j<i$, so the contribution at $y_i$ is strictly adverse. This proves $x_i\le y_i$ always, strictly at every index if the observations differ. Equal observations give equal nodes by comparison both ways, and then equal masses by cardinal tests.

For distinct comparable vectors we get more. Test on the product of all factors from both lists except the factor for $x_i$. It is strictly positive under the difference functional. Hence no shared node is possible. At two successive $x$ nodes the product of the $y$ factors must have opposite signs, since the product of the remaining $x$ factors changes sign. There must be a $y$ node between them. Counting in order, using $x_i<y_i$, gives

$$
 x_1<y_1<x_2<y_2<\cdots<x_n<y_n.
$$

In particular, two comparable rules sharing even one node agree on **all** observations and parameters. This holds even when we do not know the node's index in either rule.

For distinct comparable observation vectors, define $T_i(a)=\sum_{j\ge i}a_j$. The cumulative weights satisfy

$$
 \sum_{j>i}a_j<T_i(b)\le T_i(a),
$$

with the second inequality strict for $i>1$. At $i=1$ it compares the two total masses. To prove the assertion, split the combined signed list $(x,a),(y,-b)$ into a lower block $A$ and upper block $B$. The signed mass of a proper nonempty upper block has sign $(-1)^{|A|}$. For the induction, pick a lower point $u$ and upper point $v$. Multiply each weight at $w$ by $u-w$ or $v-w$ and delete the corresponding zero. These operations preserve the shorter alternating moment test, including at least one strict inequality. Adding the two shortened signed tail identities multiplies the original signed tail by $v-u>0$. The base case uses the zeroth moment. Taking cuts just before $y_i$ and just before $x_i$ proves the two claims. See [Suffix.cut](../lean/Suffix.lean).

## 4. Why the minimum forces a corner

This step works with any center $m$, including one with no admissible rule. Let the box of radius $e$ have opposite corners

$$
 c^-_k=m_k+(-1)^k e d_k,\qquad
 c^+_k=m_k-(-1)^k e d_k.
$$

The superscripts refer to node order. The box consists precisely of $p$ with $c^-\preceq p\preceq c^+$.

Suppose an admissible $p$ contains $z=x_i$ and lies at neither corner. For sufficiently small $0<\lambda\le1$, both

$$
 p^-=(1-\lambda)p+\lambda c^-,\qquad
 p^+=(1-\lambda)p+\lambda c^+
$$

are admissible by openness. Their $i$th nodes strictly bracket $z$. By convexity and continuity, the same node equals $z$ somewhere on the open segment $(1-\theta)p^-+\theta p^+$, $0<\theta<1$. Every coordinate error there is bounded by

$$
 \big(1-\lambda+\lambda |1-2\theta|\big)e d_k.
$$

This contracts the budget strictly when $e>0$. It also preserves all zero-width constraints. At $e=0$ the two corners coincide.

Conversely, if an admissible corner contains $z$, every competing rule within the same budget is comparable to it. Shared-node rigidity forces identical observations, positions and masses. A strictly smaller budget would violate saturation at a coordinate with positive width. This proves [best_iff_corner](../lean/Optimal.lean) and [best_unique](../lean/Main.lean). Only the two short movements from $p$ require a neighborhood. The original box can contain infeasible data.

## 5. Deciding whether an admissible corner exists

For geometric widths, a corner takes the form $m(s)_k=m_k+s(-t)^k$ with $s=\pm e$. This is an algebraic point evaluation at $-t$. Its sign is unrestricted. We still require the reconstructed rule to have positive masses at interior nodes.

Let $V_{ij}=x_i^j$ for $0\le j<n$, and let $w_i=\ell_i(-t)$. Polynomial interpolation gives $V^\top w=(1,-t,\ldots,(-t)^{n-1})^\top$. The pencil for the changed data at $z$ is

$$
 V^\top\left[\operatorname{diag}((x_i-z)a_i)-s(t+z)ww^\top\right]V.
$$

The matrix determinant lemma gives a factor $1-sR(z)$ relative to the original determinant whenever $z$ avoids the original nodes. For an admissible rule, the pencil determinant equals $\det H_0$ times the product of the node differences from $z$. Consequently the **only** possible signed step for an optimal fit is $s=1/R(z)$. A zero response excludes every finite step on this line.

It remains to check the whole rule. For a positive diagonal $D$, the form $D-cww^\top$ is positive definite exactly when $c\, w^\top D^{-1}w<1$. Nonpositive $c$ is harmless. For positive $c$, weighted Cauchy–Schwarz suffices and the vector $D^{-1}w$ detects equality or failure. In [Radius](../lean/Radius.lean) the proof constructs the attaining polynomial in cardinal coordinates. Applying this twice, with the sign reversed for the upper localizer, gives

$$
 sR(L)<1,\qquad sR(U)<1.
$$

For $R(z)\ne0$, substituting $s=1/R(z)$ gives exactly the disjunction in Section 1. Equality at either endpoint fails strict positivity. This is where the open support restriction enters the classification.

For two points $u<v$ in one gap, the difference of the $i$th rational factors is

$$
 \frac{t+v}{x_i-v}-\frac{t+u}{x_i-u}
 =\frac{(v-u)(t+x_i)}{(x_i-u)(x_i-v)}>0.
$$

All weights $\ell_i(-t)^2/a_i$ are strictly positive. For any real level $c$, multiply $R(z)-c$ by $(z-x_i)(x_{i+1}-z)$ and cancel the two endpoint poles. The extension is continuous with a negative left value and a positive right value. The intermediate value theorem and strict increase give exactly one crossing. For any target inside $(L,U)$, the equally spaced nodes $z+j(U-z)/n$, $0\le j<n$, with unit masses give a finite-cost witness when $t>0$. Thus the failure set inside each gap is a genuine interval of nonattainment. Its infimal costs are not evaluated here.

### Worked example

Take $n=2$, $x=(1,3)$, $a=(1,1)$, $(L,U)=(0,4)$ and $t=1$. We have $w=(2,-1)$ and

$$
 R(z)=\frac{(1+z)(13-5z)}{(1-z)(3-z)},\qquad
 R(0)=13/3,\qquad R(4)=-35/3.
$$

| Target in the gap | Response | Consequence |
| --- | ---: | --- |
| $9/5$ | $-35/3$ | Left endpoint of the failure interval |
| $13/5$ | $0$ | No signed step makes the pencil singular |
| $19/7$ | $13/3$ | Right endpoint of the failure interval |
| $14/5$ | $95/9$ | Unique best observation vector at cost $9/95$ |

The full-box threshold is $3/35$. The last row has a best fit strictly beyond that threshold. This shows why a proof confined to fully feasible boxes would miss part of the answer.

## 6. Independent uncertainties and exact ranges

Let $d_k$ now be the actual half-widths, with $e=1$. A box is **robust** if every observation vector in it has an admissible rule. Given an admissible center, the entire test reduces to

$$
 A_L(c^-)\succ0,\qquad -A_U(c^+)\succ0.
$$

To see sufficiency, consider either center localizer $G$ and its adverse corner $Q$. An intermediate matrix $P$ satisfies the entrywise bound

$$
 |G_{ij}-P_{ij}|\le (-1)^{i+j}(G_{ij}-Q_{ij}).
$$

This uses both $L\ge0$ and $U>0$. Express the polynomial $v$ in the basis $\prod_{j\ne i}(x_j-u)$ and replace the expansion coefficients by their absolute values to obtain $w$. At each center node only one basis element survives, so $G(v)=G(w)$ in quadratic form notation. The alternating signs of the basis give $|v_j|\le(-1)^j w_j$ in monomial coordinates. Hence

$$
 G(v)-P(v)\le G(w)-Q(w),\qquad P(v)\ge Q(w).
$$

The cardinal expansion is invertible, so $w$ is nonzero whenever $v$ is. This proves strict positivity. Necessity follows by inspecting the two corners. If no center rule is given, existence of both complete corner rules first gives the center by convexity. For $d_k=e t^k$ one recovers the strict full-box conditions $eR(L)<1$ and $-eR(U)<1$.

Let the two corner rules be $(x^-,a^-)$ and $(x^+,a^+)$. The exact projections of the compatible rules are

$$
 x_i\in[x^-_i,x^+_i],\qquad T_i(a)\in[T_i(a^+),T_i(a^-)].
$$

Comparison bounds every observation. Continuity fills each interval on the same corner segment. Different interior values need not be jointly attainable. Node intervals are pairwise disjoint by interlacing. Therefore

$$
 z\text{ belongs to some compatible support}
 \iff \det A_z(c^-)\det A_z(c^+)\le0.
$$

Indeed at most one pair of factors $(x_i^--z)(x_i^+-z)$ can be nonpositive. This includes zero widths and exact endpoints. In a robust geometric box the test away from the original nodes simplifies to $e|R(z)|\ge1$.

## 7. First-order comparison

Write $P_i^x(u)=\prod_{j\ne i}(x_j-u)$. For another rule $(y,b)$ with observations $p$, test $p-m$ on $(u-x_i)P_i^x(u)P_i^y(u)$. The result is exactly $(y_i-x_i)b_iP_i^x(y_i)P_i^y(y_i)$. Taking the difference quotient along a path with moment derivatives $D_k$ and using inverse continuity gives

$$
 \dot x_i=\frac{D[(u-x_i)(P_i^x(u))^2]}{a_i(P_i^x(x_i))^2},
 \qquad D[u^k]=D_k.
$$

For $|D_k|\le t^k$, the absolute value is bounded by $(t+x_i)\ell_i(-t)^2/a_i$. The directions $D_k=(-t)^k$ and $D_k=-(-t)^k$ realize the negative and positive extremes simultaneously for every index. The two-sided paths $m+sD$ exist locally by the strict robustness test. This connects the linear functional with genuine perturbations of admissible rules. See [Sensitivity](../lean/Sensitivity.lean) and [Condition](../lean/Condition.lean).

## Relation to earlier results

The global fixed-node question is formulated in this study. It is motivated by the structured moment pencil in [Beckermann, Golub and Labahn, equation (1) and Theorem 2.1](https://cs.uwaterloo.ca/~glabahn/Papers/numerische-mathematik.pdf#page=6). Their sensitivity calculation is a direct antecedent of Section 7. The use of generalized eigenvalues for Gaussian nodes is classical, as reviewed by [Blekherman et al., p. 1329](https://www.numdam.org/item/10.5802/ahl.62.pdf#page=3). For the positive semidefinite localizers in the closed Hausdorff problem see [Fritzsche, Kirstein and Mädler, Definition 4.2 and Theorem 4.3](https://arxiv.org/pdf/1701.04246v2#page=9).

For positive widths, divide the observations by $z^k$ for an interior target $z$. The model then has one constant term and $n-1$ free exponentials in $k$. This links Section 4 to classical nonlinear Chebyshev alternation. See [Conn and Li, Theorem 15](https://cs.uwaterloo.ca/research/tr/1988/CS-88-39.pdf#page=10) and Dunham on [exponential-polynomial sums](https://doi.org/10.1016/0771-050X(79)90027-5) and [interpolation constraints](https://doi.org/10.1080/00207168208803314). We prove the needed finite alternation statement directly, including frozen observations.

Variation diminution and order intervals of matrices provide another route to several intermediate results. See [Pinkus, Chapter 3](https://doi.org/10.1017/CBO9780511691713.004) and [Choudhury, Kannan and Khare, Theorem B](https://arxiv.org/pdf/2007.09999v4#page=3). The checkerboard argument is closely related to [Hartman and Hladík, Sections 2.2–2.4](https://arxiv.org/pdf/1806.09988#page=6). The positive signed step at an exterior point is a Uvarov modification, studied for example by [Huertas, Marcellán and Rafaeli, Theorem 3](https://arxiv.org/pdf/1005.0336v3#page=8).

These precedents motivate the narrower contribution claimed here. The study combines the two signs of the fixed-node perturbation with positive interior feasibility to give an exact scalar attainment test and the resulting closed intervals of nonattainment. The search described in [metadata.json](../metadata.json) did not locate that combined classification. No assertion of priority or peer review is made.
