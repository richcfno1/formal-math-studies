# Proof notes on robust one-sided differentiation

## 1. The order of decisions

Choose a nominal grid for $N=n+1$ sampling points, with $n\ge1$, a fixed left anchor $L>0$, a displacement parameter $0<q\le1$ and an integer order $0\le k\le n$. The admissible grids satisfy

$$
 x_0=L,\qquad L\le x_i\le 1,\qquad x_i<q x_j \quad(i<j).
$$

The intervals $[q x_i,x_i]$ are disjoint. An adversary selects $m\in[q,1]^N$, giving the actual sampling positions $u_i=m_i x_i$. The adversary can also select any real polynomial $P$ of degree at most $n$ and observations $y$ with $|y_i-P(u_i)|\le1$. The rule $A(m,y)$ returns an estimate for

$$
 T_k P=\frac{P^{(k)}(0)}{k!}.
$$

The order $k=0$ gives extrapolation of the value at zero. For the unnormalized derivative one multiplies both the output and the error bound by $k!$. The unit error budget is deterministic at each coordinate. There is no upper bound on the coefficients. The rule knows the realized positions exactly, since it knows both $x$ and $m$. No regularity or linearity is required of the rule.

For a given $x$, call $R$ attainable if some such rule has $|A(m,y)-T_kP|\le R$ for every permitted triple $(m,P,y)$. We seek the smallest attainable bound $W(x)$ and then its minimum over $x$. The questions concern the locations of all worst displacements, the existence and uniqueness of a best design, and how much a competitor can move a node while staying near the optimum.

**Result.** Feasibility is equivalent to $L<q^n$. When feasible, the unique optimal grid $x^*$ uses the entire nominal span, so $x^*_n=1$. For every feasible grid $x$ and every attainable $R$ on it,

$$
 W(x^*)+\frac{q^4L^2}{4}(x^*_j-x_j)^2\le R
 \qquad (0\le j\le n).
 \tag{1}
$$

The attaining rule interpolates at the realized points. Every position vector maximizing the optimal error for a realized grid has multipliers $m_0=1$, $m_n=q$, and $m_i\in\{q,1\}$ at the interior indices. Thus $W(x)$ admits a finite computation even though the displacement box is continuous.

## 2. Recovery at a realized grid

For a positive increasing grid $u$ bounded by $1$, let

$$
 d_{ij}(u)=|u_i-u_j|,\qquad D_i(u)=\prod_{j\ne i}d_{ij}(u).
$$

Let $\mathcal S_i$ consist of the subsets of $\{0,\ldots,n\}\setminus\{i\}$ of size $n-k$. Write

$$
 B_{i,s}(u)=\frac{\prod_{j\in s}u_j}{D_i(u)},\qquad
 A_i(u)=\sum_{s\in\mathcal S_i}B_{i,s}(u),\qquad
 C(u)=\sum_i A_i(u).
$$

These sums are positive. In particular when $k=n$ the unique subset is empty and its numerator is $1$. Positivity of the locations ensures that the terms contributing to the derivative of a single Lagrange basis polynomial all have the same sign. Expanding its numerator $\prod_{j\ne i}(X-u_j)$ gives the signed weight

$$
 w_i(u)=\frac{(-1)^{n-k}\sum_{s\in\mathcal S_i}\prod_{j\in s}u_j}
                   {\prod_{j\ne i}(u_i-u_j)}.
$$

Hence $|w_i(u)|=A_i(u)$ and $T_kP=\sum_i w_i(u)P(u_i)$. The rule $\sum_i w_i(u)y_i$ has error at most $C(u)$.

For necessity, interpolate the signs of these weights by a polynomial $H$ of degree at most $n$. At every point the absolute value of its sample is $1$, and $T_kH=C(u)$. Both $H$ and $-H$ can yield the same zero observation vector. The two target values differ by $2C(u)$, so any output must have error at least $C(u)$ in one of the two instances. This argument works at any displacement chosen after the rule has been fixed. Conversely the interpolating rule can use the observed $m$. This proves

$$
 W(x)=\max_{m\in[q,1]^N} C(m x),
 \qquad (m x)_i=m_i x_i.
 \tag{2}
$$

The maximum exists by continuity on a compact box, since nominal separation excludes vanishing denominators. In Lean the function `worst` is first defined over a finite set of corners. The equivalence to (2) is proved in Section 4 below.

Two uniform estimates on $C$ will be useful. First, $A_0(u)\ge1$. In fact $d_{0j}(u)\le u_j\le1$, hence $D_0(u)\le\prod_{j\in s}u_j$ for each allowed $s$. Second, if $u_i\ge l>0$ for all $i$, then for every pair $i\ne j$,

$$
 C(u)\,d_{ij}(u)\ge l^{\,n-k}.
 \tag{3}
$$

Indeed, select a single term from row $i$. Its numerator is at least $l^{n-k}$ and all factors in its denominator apart from $d_{ij}$ are at most one.

## 3. A quantitative geometric midpoint inequality

Take two such grids $u,v$ and let $z_i=\sqrt{u_i v_i}$. This geometric midpoint preserves the ordering. Fix a pair $i\ne j$ and write

$$
 D=d_{ij}(z),\qquad B=\sqrt{d_{ij}(u)d_{ij}(v)},\qquad
 a=\sqrt{u_i v_j},\qquad b=\sqrt{u_j v_i}.
$$

The two differences defining $B^2$ have the same sign before absolute values, so expansion yields

$$
 D^2-B^2=(a-b)^2 .
$$

In particular $D\ge B$. Since $a,b,D,B\le1$,

$$
 (u_i v_j-u_j v_i)^2=(a+b)^2(D-B)(D+B)\le8(D-B).
$$

For $\chi_{ij}=(u_i v_j-u_j v_i)^2/8$ this gives $D\ge B+\chi_{ij}\ge (1+\chi_{ij})B$. Applying the strengthened estimate to one factor and the ordinary estimate to the remaining factors proves

$$
 D_i(z)\ge(1+\chi_{ij})\sqrt{D_i(u)D_i(v)} .
$$

The numerator of each $B_{i,s}$ at $z$ equals the geometric mean of the two corresponding numerators. Thus

$$
 2(1+\chi_{ij})B_{i,s}(z)
 \le 2\sqrt{B_{i,s}(u) B_{i,s}(v)}
 \le B_{i,s}(u)+B_{i,s}(v).
$$

Summing this inequality in row $i$ and using the unstrengthened estimate in all other rows gives

$$
 2 C(z)+2\chi_{ij} A_i(z)\le C(u)+C(v).
 \tag{4}
$$

The extra term is strictly positive whenever the ratio of nodes $i,j$ changes. Its explicit dependence on the two coordinates will allow the estimate to survive taking a maximum over displacements. Equation (4) also handles $k=0$, where changing all nodes by the same factor would leave the cost unchanged.

## 4. Reducing the adversary to finitely many choices

Suppose $m$ attains the maximum in (2) and $q<t=m_i<1$. Put $r=\min(t/q,1/t)>1$. In two new displacement vectors replace only $t$ by $t/r$ and $tr$, respectively. Both are feasible, and the original realized grid is the geometric midpoint of the two new ones. Another index $j$ exists because $N\ge2$. Its coordinate is fixed and positive, so the ratio for $i,j$ changes strictly. By (4) the original cost is strictly smaller than the average of the two new costs, a contradiction. **Every** maximizer is a corner.

To identify the extreme multipliers, factor each term as

$$
 B_{i,s}(u)=\prod_{j\ne i}
 \frac{u_j^{\mathbf 1_{\{j\in s\}}}}{|u_i-u_j|}.
$$

Move a single extreme node inward while keeping the order. All factors involving that node strictly increase. To check this, hold the other location $c>0$ fixed and write $t$ for the moving location. The gap decreases. If the numerator moves too, the ratio is $t/(c-t)$ for the left endpoint, increasing as $t$ increases, or $t/(t-c)=1+c/(t-c)$ for the right endpoint, increasing as $t$ decreases. Every product has a factor involving the moving node, including when its own index is the moving node. The remaining factors are unchanged and positive. Thus the cost increases strictly.

It follows that every maximizer has $m_0=1$ and $m_n=q$. Only $2^{n-1}$ choices need be examined, with possible coincidences at $q=1$. The same comparison has a consequence for the designer. If $x_n<1$, increase it to $1$ to form a feasible $x'$. Choose a maximizing displacement for $x'$. At this particular displacement the old grid has its right endpoint strictly farther inward. Hence

$$
 W(x')=C(m x')<C(m x)\le W(x).
$$

Every optimum therefore has $x_n=1$.

## 5. Attainment and the packing threshold

For necessity, the nominal spacing gives the chain

$$
 L=x_0<q x_1<\cdots<q^n x_n\le q^n.
$$

When $L<q^n$ take $\eta=(q^n-L)/(n+1)$ and $x_i=(L+i\eta)/q^i$. The bounds $L\le x_i\le1$ follow from $q^i\le1$ and $L+i\eta\le q^n\le q^i$. The strictly increasing numerators give $x_i<q x_{i+1}$, hence all the spacing inequalities.

The feasible set has strict inequalities, so existence needs an extra argument. For each $i<j$ choose the corner with $m_j=q$ and all other multipliers equal to one. Apply (3) with $l=qL$ to get

$$
 W(x)(q x_j-x_i)\ge(qL)^{n-k}.
 \tag{5}
$$

Take any feasible grid $w$ and put $M=W(w)+1$. Every grid with $W(x)\le M$ satisfies $x_i+\delta\le q x_j$ for $i<j$, with $\delta=(qL)^{n-k}/M>0$. The set cut out by these weak inequalities together with the box and anchor conditions is compact, contains $w$, and is contained in the feasible set. On it $W$ is continuous as a finite maximum of continuous functions. Its minimum there is globally minimal because every feasible point outside has cost above $M$.

## 6. From strictness to stability

Let $x,y$ be nominal grids, and let $z_i=\sqrt{x_i y_i}$. The anchor and bounds persist, and $z_i<qz_j$ follows by multiplying the two nominal inequalities for $i<j$. For the same displacement $m$ on both grids, $m z$ is the geometric midpoint of $u=m x$ and $v=m y$. At the anchor the determinant in (4) factors as

$$
 u_0 v_j-u_j v_0=m_0 m_j L(y_j-x_j).
$$

When $j\ne0$, use (4) with $i=0$, the estimate $A_0(m z)\ge1$ and $m_0 m_j\ge q^2$ to get

$$
 2 C(m z)+\frac{q^4 L^2}{4}(x_j-y_j)^2\le C(m x)+C(m y).
$$

For $j=0$ the quadratic term vanishes and ordinary midpoint convexity suffices. Now use the **same maximizing displacement for the midpoint** on both sides. This permits different maximizers at $x$ and $y$ while preserving the quadratic term,

$$
 2 W(z)+\frac{q^4 L^2}{4}(x_j-y_j)^2\le W(x)+W(y).
 \tag{6}
$$

With $x=x^*$ optimal, $W(z)\ge W(x^*)$. Therefore (6) implies (1) for any competing design $y$ and attainable $R\ge W(y)$. Two optimal grids must agree in every coordinate. For a uniform error guarantee within $\varepsilon$ of the optimum the location error at each node is at most $2\sqrt{\varepsilon}/(q^2L)$. No optimality is claimed for this constant.

## 7. Examples and limits

For $n=k=1$, the optimal nominal pair is $(L,1)$ when $L<q$. The worst realized nodes are $(L,q)$ and the two absolute weights are both $1/(q-L)$. The exact radius $2/(q-L)$ diverges as the two uncertainty intervals approach contact. This computation is verified by `two_node`.

A further question is whether an adversary can always be chosen with a single change from $1$ to $q$ in the ordered list of multipliers. The [rational experiment](../scripts/explore.py) tests all 16 corners for

$$
 q=9/10,\qquad x=(8,9,80,89)/100.
$$

For all four orders the unique maximizing multiplier vector in this enumeration is $(1,q,1,q)$. For $k=3$ the cost there is $4000000000/518399$. Two separated close pairs can each be compressed. The experiment also examines grids with two through four nodes, all admissible orders and the three multipliers $q,(1+q)/2,1$ per coordinate. It checks the endpoint restrictions and the bound in (6) using rational geometric midpoints. These computations are separate from the Lean proofs. The numerical four-node claim has no Lean certificate in this study.

The finite reduction still has exponential size. Finding a faster exact method to locate a maximizing corner and deriving closed forms for general optimal grids remain open here. Other models, such as unobserved displacements or smooth nonpolynomial traces with a truncation error, require additional analysis.

## 8. Formalization guide

All declarations are in the namespace `Stencil`. Most proofs use an arbitrary finite linearly ordered index type. In the design theorems an index $h$ is fixed as the least element and $a$ as the greatest when an endpoint is needed. The count and explicit trial grid specialize to `Fin (n+1)`.

| Lean module | Main role |
| --- | --- |
| [StencilCost](../lean/StencilCost.lean) | Positive grid, subset formula, `row_floor` and `spacing_cost` |
| [Derivatives](../lean/Derivatives.lean) | `Bounds` quantifies over all permitted polynomials and observations. `reproduces` uses Mathlib's `Lagrange.eval_iterate_derivative_eq_sum`. `adverse` and `unbeatability` give the nonlinear lower bound. |
| [Midpoint](../lean/Midpoint.lean) | Scalar identity and quantitative gap comparison |
| [Convex](../lean/Convex.lean) | Product and row inequalities, `cost_gain` and `cost_strict` |
| [Design](../lean/Design.lean) | `Design`, `Jitter`, `realize`, finite `worst` and continuity |
| [Vertices](../lean/Vertices.lean) | `extremal_endpoint`, `all_realizations` and the exact equivalence `robust_radius` |
| [Modulus](../lean/Modulus.lean) | `realized_modulus`, `robust_modulus`, `growth` and `rigid` |
| [Attainment](../lean/Attainment.lean) | `margin`, compact restriction and `optimum_exists` |
| [Feasible](../lean/Feasible.lean) | Explicit trial design and `feasible_iff` |
| [Pinch](../lean/Pinch.lean) | Strict increase from moving an extreme node inward |
| [Ends](../lean/Ends.lean) | `endpoints` and `full_span` |
| [Main](../lean/Main.lean) | `unique_nominal`, `minimax`, `dimension_threshold`, `adversary` and `two_node` |

The [audit](../lean/Audit.lean) includes every named theorem. The degree bound in `Bounds` is strict inequality against the sample count, so the zero polynomial is included. Positivity and ordering give nonzero denominators at every grid on which the recovery bounds are invoked.

## 9. Context and provenance

* T. J. Rivlin, [Optimally Stable Lagrangian Numerical Differentiation](https://doi.org/10.1137/0712053), *SIAM Journal on Numerical Analysis* **12**(5), 712–725 (1975). The abstract on p. 712 motivated the design problem with errors in the sampled values. Only abstract-level access was available for this comparison.
* O. Davydov and R. Schaback, [Minimal Numerical Differentiation Formulas](https://arxiv.org/pdf/1611.05001#page=1), arXiv:1611.05001v2, §1, equation (2). Polynomial exactness and minimizing norms on prescribed centers are relevant to the realized-grid problem.

A concurrent repository project, [exterior-probe-path](https://github.com/richcfno1/formal-math-studies/pull/187), studies a finite menu of sample sites and tracks optimal subsets as a divided-difference budget varies. The common ingredient is Lagrange extrapolation at fixed realized nodes. Here nominal nodes range over a continuum, with strict separation of their displacement intervals. The design criterion includes the worst observed movement of each site and applies to all derivative orders below the sample count.

The additional question posed here concerns independently moving positions observed before reconstruction. The main arguments specific to that question are the uniform determinant estimate, its use both to classify worst displacements and to control near-optimal designs, and the compact restriction from adversarial near-collisions. The exactness calculation uses classical interpolation. The [search record](../metadata.json) describes the literature checks of 2026-12-27. No matching result was identified in the consulted material. Index coverage was incomplete and priority remains unverified. ChatGPT developed the question, examples, proofs and these technical notes. There has been no independent peer review.
