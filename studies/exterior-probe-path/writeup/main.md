# A finite design path for extrapolation

## Information and loss

Fix a finite grid $D\subset\mathbb R$, $|D|=N$, a probe budget $d\le N$, site error bars $h:D\to[0,\infty)$, and $A\ge0$. An unknown real function $f$ on the line satisfies

$$
\left|f(z)-\sum_{i=0}^{d-1}L_i^x(z)f(x_i)\right|
\le A\prod_{i=0}^{d-1}(z-x_i)
\quad (x_0<\cdots<x_{d-1}<z).
$$

This is the divided-difference bound used in `Smooth`. It applies at **all** increasing tuples on the line. Indeed, divide by the strictly positive product. The coefficient on $f(z)$ becomes $\prod_i(z-x_i)^{-1}$ and the coefficient on $f(x_i)$ becomes $((x_i-z)\prod_{j\ne i}(x_i-x_j))^{-1}$. These are exactly the coefficients of the symmetric divided difference on the $d+1$ sites. The divided-difference formulation needs no derivative hypotheses. At $d=0$ it reads $|f(z)|\le A$. The grid only restricts where the algorithm may read the report $y$, which satisfies $|y(a)-f(a)|\le h(a)$ on $D$.

For each sorted $d$-tuple $x$ from $D$, let

$$
\omega_x(X)=\prod_i(X-x_i),\qquad
\sigma_i=(-1)^{d-1-i},\qquad
P_x(X)=A\omega_x(X)+\sum_i\sigma_i h(x_i)L_i^x(X).
$$

The sign of $L_i^x(z)$ is $\sigma_i$ whenever $z$ lies strictly to the right of $x$. Thus $P_x(z)=R_x(A,z)$ there, where $R_x$ is the error expression in the README. The same formula applies when $z$ is still inside the full grid but exceeds the chosen nodes. Also $P_x(x_i)=\sigma_i h(x_i)$. The monic nodal polynomials cancel in differences, so $P_x-P_u$ has degree below $d$. For every increasing tuple $u$ we therefore have

$$
P_x=A\omega_u+\sum_i P_x(u_i)L_i^u.
$$

This proves that $P_x$ and $-P_x$ meet the global smoothness condition. This last check matters. Saturating a few inequalities on the measured nodes would not suffice to produce indistinguishable functions.

## An exact lower bound for adaptive sampling

Lagrange prediction on $x$ makes an error at most $R_x(A,z)$ by the triangle inequality. To get the reverse bound, start a deterministic algorithm on the zero report. Keep the queried sites and complete them to a design $x$ with $d$ distinct sites. Both $P_x$ and $-P_x$ can report zero on $x$ and their own true values elsewhere. They induce the same output as the zero report, while their target values differ by $2R_x(A,z)$. One error must reach $R_x(A,z)$.

The formal argument proves slightly more. Each report only needs a certificate of at most $d$ coordinates whose values determine the algorithm's entire output function for that report. The certificate may depend on the report. `tree_uses` proves this property for arbitrary real-branching decision trees with early stopping and repeated queries. The proof of `adaptive_lower` extracts one design from the zero certificate that gives the lower bound at all rightward targets.

## The exchange argument

For a target $z>\max D$, interpolation gives the exact gap

$$
R_u-R_x=\sum_i |L_i^u(z)|\,\big[h(u_i)-\sigma_iP_x(u_i)\big].
$$

Assume $x$ is optimal at $z$. Move a single site of $x$ to $a\in D$, preserving its rank $i$. Every other slack vanishes. Strict positivity of the remaining weight gives $\sigma_iP_x(a)\le h(a)$. A candidate strictly between two successive nodes can replace either neighbor, so both signs are available. To the right of the last node only the positive sign is available, but $P_x(a)=R_x(A,a)\ge0$. The conclusion is

$$
|P_x(a)|\le h(a)\quad\text{on all grid sites at or to the right of the first node.}
$$

A full-grid bound can fail to the left. For instance, on $D=\{0,1\}$ with $d=1$, $h\equiv1$ and $A>2$, the optimal polynomial through the right site is $1+A(X-1)$ and violates the left bound.

Take optimizers $x,u$ for possibly different rightward targets at the same $A$. After exchanging their roles if needed, all sites of $u$ are covered by the displayed bound for $x$. The gap at the target of $u$ is nonpositive by optimality and a sum of nonnegative slacks by the coverage. Consequently every slack vanishes. The polynomials coincide by interpolation. This also handles the empty tuple. All optima therefore work at all rightward targets. Conversely a design taking all its rankwise contact values on that polynomial has the same radius. This proves closure under arbitrary increasing rankwise choices between tied designs, including coordinatewise minimum and maximum.

## From ties to a monotone path

For fixed $z$ each design gives an affine line of slope $\omega_x(z)>0$ in $A$. Moving at least one site to the right, with no move left, strictly decreases this slope. Let $x,y$ minimize at budgets $a<b$. At some $c\in[a,b]$ their lines cross, allowing an endpoint or coincident lines.

If both are optimal at $c$ and $x_i>y_i$ at some rank, the meet has strictly larger slope than $x$ and the join strictly smaller slope than $y$. For $a<c$ the meet beats $x$ at $a$. For $c<b$ the join beats $y$ at $b$. At least one contradiction applies. Hence $x\le y$ coordinatewise.

Otherwise choose a design $w$ strictly better at $c$. The crossing is interior and the slope of $w$ lies strictly between those of $x$ and $y$. Induct on the finite set of designs with slopes strictly between the two endpoints. Both subproblems omit $w$ from this set. The inequalities $x\le w\le y$ finish the proof for all pairs of optimizers, including those participating in ties only.

## Counting and realizing all levels

Write $\rho(a)$ for the number of grid sites strictly below $a$. The offsets $\rho(x_i)-i$ are nondecreasing integers in $[0,N-d]$. The level

$$
\ell(x)=\sum_i(\rho(x_i)-i)
$$

strictly increases along nonconstant ordered moves. Thus the designs uniquely minimizing at some nonnegative budget have distinct levels. There can be at most $d(N-d)+1$. In Lean the subtractions in the definition use naturals. The bounds in `rank_bounds` verify they never truncate an intended negative value.

For sharpness fix any grid and exterior target. Start at $N=d$, with one possible design. Adjoin points in increasing order. Suppose the old grid has $N$ sites and positive error bars with strict winners at all levels. For each level retain one budget witnessing this. At the added largest point choose an error bar large enough to preserve all these strict wins. Each new candidate using that point acquires a strictly positive multiple of the new error bar, and there are finitely many comparisons. All old ranks are preserved.

At the old top budget the unique winner has every offset equal to $s=N-d$. At sufficiently large budget the unique winner uses the new rightmost $d$ sites, because its slope is strictly least. Monotonicity now puts every intervening optimum in a window with offsets in $\{s,s+1\}$.

At a common budget in this window, two optimal levels differ by at most one. To see this, suppose that $y$ moves up relative to $x$ at two ranks $i<j$. Its offset at $i$ is $s+1$ and the offset of $x$ at $j$ is $s$. Thus $x$ also has offset $s$ at $i+1$. The two sites $y_i$ and $x_{i+1}$ have the same rank, so they coincide. Their required contact signs are opposite, impossible because the error bar there is strictly positive and the polynomials coincide.

Fix a level $k$ strictly between the old and new top. The sets of budgets with an optimizer below $k$ and with an optimizer above $k$ are closed, each a finite union of closed optimality regions. They contain opposite endpoints and cannot intersect by the one-step bound. They cannot cover a connected interval. At an uncovered budget all optima have level $k$. If two were distinct, their meet would be optimal and strictly below at least one of them, violating the common level. Hence a strict winner occurs at $k$. This proves sharpness on *every* real grid, including irregular spacing. Universality retains the same design choices as the exterior target moves.

## Checks and prior work

The [test](../scripts/check.py) evaluates rational intercepts and slopes at two exterior targets, probes all nonnegative crossing budgets and all intervening open pieces for the first target, and checks target agreement, tie closure and order. It makes 33,508 exact budget comparisons over two five-point grids, all site bars in $\{0,1,5\}$ and all positive orders through five. The Lean example `concrete` separately checks all three lines in the README.

The main antecedent is the classical alternation principle. In the polynomial case $A=0$ with positive bars, the weight $1/h$ suggests a weighted residual polynomial of degree at most $d-1$. See [Christiansen, Simon and Zinchenko, Theorem 2.1 and Corollary 2.2](https://arxiv.org/pdf/2502.11424#page=5) for the alternation criterion and normalization within a gap. [Trembach](https://doi.org/10.21538/0134-4889-2024-30-4-265-275) studies extrapolation of polynomials known approximately on a compact set. [Demanet and Townsend](https://arxiv.org/abs/1605.09601) analyze an analytic function model. Our question concerns order, ties and the maximal number of strict winners in the limited-probe problem as the divided-difference budget varies. It is posed here, with no claim of a published conjecture or verified priority.
