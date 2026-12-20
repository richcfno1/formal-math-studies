# Strict monotonicity of the hitting time index of broom graphs

> Technical note for the Lean formalization. The main statement is [`Broom.literal`](../lean/Trajectory.lean). This study has not undergone journal peer review.

**Result.** We prove the monotonicity conjecture of Petojević, Palacios and Orlić for every handle length. Our proof compares individual pairs of vertices under a local change of the tree. The same operation works at any vertex of any finite connected simple graph and gives an explicit positive lower bound for the increase.

## 1   The problem and a more general theorem

For simple random walk on $G$, let $H_G(x,y)$ be the mean time to first visit $y$ starting at $x$. Write $J_G(x,y)=\max\{H_G(x,y),H_G(y,x)\}$. The hitting time index sums $J_G$ over unordered pairs of distinct vertices.

The broom $B_{n,d}$ consists of a path on $d$ vertices with $n-d$ new leaves at one end. At $d=2$ it is a star and at $d=n-1$ it is a path. The question in [1, §3] concerns every intermediate step.

**Theorem 1.** For $n\geq4$ and $2\leq d<n-1$ we have

$$\mathrm{HT}(B_{n,d+1})-\mathrm{HT}(B_{n,d})\geq (d-1)(n-d-1)>0.\qquad (1)$$

**Theorem 2.** Let $A$ be a connected simple graph of order $d\geq2$ with vertex $o$. Form $G$ by joining $o$ to a new vertex $w$ and to a set $Y$ of $b\geq1$ new leaves. Form $F$ by moving all $b$ edges from $oY$ to $wY$. Then

$$\mathrm{HT}(F)-\mathrm{HT}(G)\geq b(d-1).\qquad (2)$$

Taking $A=P_d$, with $o$ an endpoint and $b=n-d-1$, gives Theorem 1 directly from Theorem 2.

## 2   From random walks to a boundary problem

At a vertex $x$ the walk chooses a neighbor uniformly. Write $\delta(x)$ for the degree. For a fixed target $y$ let $T_y=\inf\{s\geq0:X_s=y\}$. Define $p_t(x)=\Pr_x(T_y>t)$, which vanishes at $y$. For $x\ne y$ we have

$$p_0(x)=1,\qquad p_{t+1}(x)=\frac{1}{\delta(x)}\sum_{z\sim x}p_t(z).$$

Each sample contributes one for every time before its first hit, up to a cap of $t$. Therefore the truncated expectation is

$$u_t(x)=\mathbb{E}_x\min(T_y,t)=\sum_{j=0}^{t-1}p_j(x).$$

Summing the first-step relation gives $u_0=0$ and, for $x\ne y$,

$$u_{t+1}(x)=1+\frac{1}{\delta(x)}\sum_{z\sim x}u_t(z).\qquad (3)$$

**Finiteness.** Take any rank $r$ that vanishes at $y$ and decreases along at least one edge from every other vertex. Graph distance to $y$ is one choice. Conversely, following smaller ranks from any vertex necessarily reaches $y$, so these ranks for every target characterize connectivity. Let $L=\sum_x r(x)$, $c=2|V(G)|+1$ and $w_x=c^{L-r(x)}$. A neighbor of smaller rank has weight at least $cw_x$, and $w_x\geq1$. Thus

$$\sum_{z\sim x}w_z\geq cw_x\geq \delta(x)(w_x+1).$$

By (3) and induction, $0\leq u_t(x)\leq c^L-w_x$. The sequence increases to the finite mean $H_G(x,y)$. Taking the limit term by term in the finite sum gives, with $f(x)=H_G(x,y)$,

$$f(y)=0,\qquad \Delta_G f(x)=\sum_{z\sim x}(f(x)-f(z))=\delta(x)\quad(x\ne y).\qquad (4)$$

**Uniqueness.** A function harmonic off one vertex is constant. Among maximizers choose one of smallest rank. If this vertex differs from the boundary vertex, every neighbor must share its value, contradicting rank descent. Apply the same argument to the negative function. In particular two solutions of the same equations away from a single boundary point differ by a constant.

## 3   Eliminating the new vertices

Use subscripts $G,F$ to distinguish the two graphs. Set $M=\sum_{x\in A}\delta_A(x)$ and $R=M+2b+1$. Since $A$ is connected and has at least two vertices, $M\geq2$. We calculate all affected entries using (4).

**Target in the core.** Fix $x\in A$. If a leaf is distinct from the target, its mean equals one plus its neighbor's mean. In $G$ this applies to $w$ and every $i\in Y$. In $F$ it applies to $Y$, and the equation at $w$ gives

$$H_F(w,x)=H_F(o,x)+2b+1.\qquad (5)$$

Write $f$ for the restriction of either mean to $A$. For every $v\ne x$ the reduced equations are identical in the two graphs,

$$\Delta_A f(v)=\delta_A(v)+(2b+2)\mathbf{1}_{v=o}.$$

For $G$ each leaf adds one to the degree and contributes $-1$ to the Laplacian. For $F$ the additional degree is one and the contribution is $-(2b+1)$. Uniqueness now gives $H_G(v,x)=H_F(v,x)$ throughout $A$.

**Target outside.** Fix $t\in Y\cup\{w\}$. For $X=G,F$ and $v\in A$ one has

$$H_X(v,t)=H_A(v,o)+H_X(o,t).\qquad (6)$$

Indeed the two sides solve the same equations off $o$ and agree there. The sum of the core Laplacian is zero by cancellation across each edge. Consequently the value of $\Delta_A H_X(\cdot,t)$ at $o$ is $\delta_A(o)-M$.

When $t=w$, the equation at $o$ now reads $H_G(o,w)-b=M+b+1$ before moving the leaves, and $H_F(o,w)=M+1$ afterwards. Thus $H_G(o,w)=R$. The loss in this direction is exactly $2b$.

## 4   Summing the changes of the maxima

Let $i\in Y$. First take $i$ as target. In $G$, among the new vertices adjacent to $o$, one is the target and the other $b$ each contribute $-1$ to the Laplacian. Therefore $H_G(o,i)=R$. In $F$, the equation at $o$ and then the equation at $w$ give

$$H_F(o,i)-H_F(w,i)=M+1,\qquad H_F(w,i)=R.$$

Indeed at $w$ the contribution from $o$ is $-(M+1)$ and the $b-1$ other leaves each contribute $-1$. The sum of all contributions must be $b+1$.

For $x\in A$ compare each unordered pair. Write $\Delta J=J_F-J_G$. If both directed means increase by at least $s$, so does their maximum, even for negative $s$.

Pairs inside $A$ or inside $Y$. The former are unchanged by Section 3. For distinct leaves in $Y$ both directions have mean $1+R$ in both graphs.

Pairs $\{x,w\}$. In the direction toward $w$ the change is $-2b$ by (6). In the opposite direction (5) gives an increase of $2b$. Hence $\Delta J\geq-2b$.

Pairs $\{x,i\}$. Toward $i$ the mean increases by $M+1$. From $i$ the new first step reaches $w$, followed by (5). This direction gains $2b+1$. Both gains are at least three, giving $\Delta J\geq3$.

Pairs $\{w,i\}$. Originally the two leaves have common parent $o$ and $J_G(w,i)=1+R$. Afterwards the two means are $R$ and one, so $\Delta J=-1$.

The three types of changing pairs occur $d$, $db$ and $b$ times. Their combined contribution gives

$$\mathrm{HT}(F)-\mathrm{HT}(G)\geq -2bd+3db-b=b(d-1).$$

This proves Theorem 2. Applying (1) repeatedly gives strict monotonicity between any two admissible handle lengths.

## 5   Verification and relation to earlier work

The table gives exact hitting time indices for $n=12$. The last column records the lower bound in (1). These numbers come from solving the original first-step linear systems with rational arithmetic.

| $d$ | $\mathrm{HT}(B_{12,d})$ | $\mathrm{HT}(B_{12,d+1})$ | Gain | Bound |
|---|---|---|---|---|
| 2 | 1,441 | 1,646 | 205 | 9 |
| 5 | 2,271 | 2,635 | 364 | 24 |
| 7 | 2,976 | 3,288 | 312 | 24 |
| 9 | 3,585 | 3,829 | 244 | 16 |
| 10 | 3,829 | 3,986 | 157 | 9 |

**Definitions in Lean 4.** For each length $t$ we enumerate every trajectory after the starting point. Its weight is the product of reciprocal departure degrees, with weight zero for an illegal step. We prove that the weights are nonnegative, sum to one, and give the mean of the first hitting time capped at $t+1$. This sequence converges to the first-step solution of Section 2.

`Broom.gain` proves (2). The theorem `Broom.literal` proves the full conjecture for the limit of the weighted means and a sum over labels $x<y$.

**Scope.** Reference [1] obtained short and long handle comparisons. The operation in [2] gives consecutive brooms only up to handle order $\lfloor n/2\rfloor+1$. The path splice in [3] also has a size condition on the remaining core. Our search through December 19, 2026 found no complete solution to [1, §3].

### References

[1] A. Petojević, J. L. Palacios and S. Orlić. A new formula for the hitting time index of broom graphs. Mathematics 14 (2026), 2174. [DOI](https://doi.org/10.3390/math14122174) · [Section 3](https://www.mdpi.com/2227-7390/14/12/2174/pdf?version=1781698890#page=13).

[2] J. L. Palacios and A. Petojević. An edge operation that increases the hitting time index of trees. Mathematics 14 (2026), 2525. [DOI](https://doi.org/10.3390/math14142525).

[3] AFTD. [When joining two pendant paths strictly increases the hitting time index](https://rainwangphy.github.io/aftd-platform/blog/2026-12-01-op-2436/). Online research note, December 1, 2026.
