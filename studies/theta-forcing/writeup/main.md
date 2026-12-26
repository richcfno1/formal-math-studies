# Sharp forcing for even theta graphs and replicated trees

## 1. The question

Suppose a weighted graph has edge density $p$. Its density of a given $E$-edge pattern is only $\Delta$ above $p^E$. How small must its edge discrepancy be? For an even theta graph we obtain a bound of order $\Delta^{1/G}$ at fixed $p$, where $G$ is the girth. Every larger exponent on $\Delta$ fails. We also determine the exact leading constant on regular hosts.

For example, the pattern with three paths of lengths $2,4,4$ has ten edges and two cycles of length six. At $p=1/2$ the inequality on regular hosts is

$$
t(\Theta(2,4,4),W)-2^{-10}\ \ge\ \tfrac18(4D)^6.
$$

For any larger coefficient in place of $1/8$, some regular two-point matrix violates the bound. This example contains both phenomena of interest. The shortest cycle determines the power. Counting all shortest cycles determines the coefficient.

The source question is [Conlon, Fox and Sudakov (CFS), Conjecture 4.1, p. 398](https://people.math.ethz.ch/~sudakovb/hereditary-quasirandomness.pdf#page=14). They ask for a girth power in a quantitative version of forcing. They also supply a two-block obstruction and discuss even cycles and families controlled by four-cycles. The unrestricted forcing conjecture has a [reported counterexample](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026). We study precise finite inequalities for two explicit families. The exact coefficient questions below are posed here.

### Host and counting convention

Write $\mu$ for uniform probability on a finite nonempty set $V$. Expectations without a subscript use independent uniform variables. A host is a symmetric matrix $W:V^2\to[0,1]$. Define

$$
Af(x)=\mathbb E_y W(x,y) f(y),\quad d=A1,\quad p=\mathbb E d,
\qquad C(u,v)=\mathbb E_x u(x)(Av(x)-p\mathbb E v).
$$

$D$ denotes the largest $|C(u,v)|$ over indicators. Lean works pointwise for **all** functions $u,v$ with values in $[0,1]$. The bounds therefore apply to the maximum. Conversely each such function is a convex combination of indicators, so its use leaves the maximum unchanged. Define $\Lambda$ as the operator norm of $A-p\mathbf1\otimes\mathbf1$ on $L^2(\mu)$. The corresponding Lean statements quantify over every input of squared norm at most one.

$t(H,W)$ averages the product of edge weights over all assignments of labelled pattern vertices. The assignments can identify vertices. Parallel edges contribute repeated factors. The Lean functions compute this average recursively for the patterns studied here. The ordinary graph interpretation follows by integrating one free vertex at a time. No general graph parser or general theorem about all graph representations is assumed.

Let $K_j(x,y)$ denote the kernel of $A^j$ with respect to $\mu$, for $j\ge1$. Thus $K_1=W$ and $K_{j+1}(x,y)=\mathbb E_z W(x,z)K_j(z,y)$. The function `path W k` denotes $K_{k+1}$. All branch lengths used as input to `theta` are positive.

### Statements for theta graphs

Let $L=(a_1,\ldots,a_k)$ have $k\ge2$ positive integer entries. Join two vertices by internally disjoint paths of lengths $2a_i$. Set

$$
S=\sum_i a_i,\quad E=2S,\quad g=\min_{i<j}(a_i+a_j),\quad
N_h=\#\{i<j:a_i+a_j=h\}.
$$

The density is $T=\mathbb E_{x,y}\prod_i K_{2a_i}(x,y)$. Every simple cycle uses precisely two branches. Hence $G=2g$.

**Theorem 1.** For all hosts $T\ge p^E$, with equality exactly for $W\equiv p$. At positive density,

$$
\left(\frac{D}{p}\right)^{2g}\le 4^g\log\frac{T}{p^E},
\qquad
p^{E-2g}D^{2g}\le 4^g(T-p^E).
\tag{1}
$$

For any fixed $0<\rho<1$, the set of real $q$ such that some finite $C\ge0$ gives $D^q\le C(T-\rho^E)$ on every host of density $\rho$ is $[2g,\infty)$. The formal predicate uses all test pairs. For $q\le 0$ the obstruction uses $D>0$, so the test is independent of any convention for powers of zero. The obstructing pair consists of two identical indicators. The proof chooses two branches as the first entries, and checks by a pairwise predicate that their sum is minimal. Reordering branches does not change the product.

**Theorem 2.** For regular hosts, meaning $d(x)=p$ at every vertex,

$$
T-p^E\ge\sum_{i<j}p^{E-2(a_i+a_j)} X^{2(a_i+a_j)}
\quad\text{for either }X=\Lambda\text{ or }X=4D.
\tag{2}
$$

For either choice, the largest coefficient of $X^{2g}$ valid by itself at density $0<\rho<1$ is $N_g\rho^{E-2g}$. An input attaining the operator norm is unnecessary in the Lean proof. The universal bound holds for every unit-ball input, and one explicit sign vector proves optimality.

## 2. Gluing, endpoint entropy and the coefficient region

A rooted tree is built from a point by adding an edge above the root or joining two roots with disjoint remaining vertices. Its conditional density at $x$ is obtained by starting with $1$, applying $A$ at an edge and multiplying at a join. Select two vertices of a tree at distance $n\ge1$. The unique path between them, with the off-path rooted trees at its $n+1$ vertices, is represented by `Spine`. Write $e$ for the total number of edges and $K(x,y)$ for the conditional density given those two endpoint images.

Take $r\ge2$ copies, sharing precisely the two endpoints. The density is

$$
M=\mathbb E_{x,y} K(x,y)^r.
$$

More vertices can be marked and shared. Each pin with prescribed image $z$ contributes $|V|\mathbf1_{x=z}$ at its vertex before integration over the original free variable $x$. This normalization fixes a vertex without losing a factor of $|V|$. Averaging over a pin erases it. The product types in `Marked.lean` assign distinct coordinates to the pins. For distinct pins off the endpoints the resulting conditional expression $F(x,y,z)$ gives the glued density $M_*=\mathbb E F^r$. Since $\mathbb E_z F=K$, Jensen gives $M_*\ge M$.

For a simple graph interpretation, the shared vertices should be distinct and pairwise nonadjacent. Adjacent shared vertices can produce parallel edges. Duplicate pins or pins at a fixed endpoint are allowed in the algebra and can introduce additional normalization factors. The simple graph interpretation is restricted accordingly. In a simple gluing, taking a closest pair of marks gives girth $2n$. Every cycle must change copies at least twice, and each intervening segment joins distinct marks. The shortest connecting path has no internal mark, so two copies realize the bound. The proof of this graph interpretation is informal.

For $p>0$ let $\pi$ have density $h=d/p$ relative to $\mu$. On a positive-degree row put $Pf=Af/d$ and on an isolated row put $Pf=f$. The walk is reversible since its stationary edge density is $W/p$ relative to $\mu^2$. Let $Q_n$ be the law of $(X_0,X_n)$ started in stationarity, with density $q_n$ relative to $\mu^2$. Write

$$
d_\pi=\mathbb E h\log h,\quad J_n=\mathbb E q_n\log q_n,\quad
\mathcal L=\log(M/p^{er}).
$$

All logs are natural, and zero mass contributes zero. Both marginals of $Q_n$ are $\pi$, so $J_n\ge2d_\pi$. The difference is the mutual information of the endpoints. `joint_ge_twice` proves the inequality by a logarithmic tangent, checking zero rows separately.

**Theorem 3.** For each decorated path and each $r\ge2$ the complete set of real pairs $(A_0,B_0)$ satisfying

$$
A_0 d_\pi+B_0 J_n\le \mathcal L
\quad\text{on every positive-density host}
$$

is given by

$$
B_0\le r-1,\qquad
A_0+2B_0\le r(e-1)+2(r-1).
\tag{3}
$$

The upper bound at the corner is

$$
r(e-1)d_\pi+(r-1)J_n\le\mathcal L.
\tag{4}
$$

This inequality passes to $M_*$ by monotonicity. The sharp region concerns the **two-endpoint** density $M$. Extra marks can strengthen individual inequalities.

### A logarithmic estimate with an endpoint test

For any strictly positive function $\phi(x,y)$ we have

$$
1+(e-1)d_\pi+\mathbb E_{Q_n}\log\phi
\le \frac{\mathbb E K\phi}{p^e}.
\tag{5}
$$

Here are details of the induction behind `tilt_entropy`. For a rooted tree $U$ with conditional density $R_U$, the degree-weighted log satisfies

$$
\mathbb E_\pi\log R_U\ge |E(U)|\,\mathbb E_\pi\log d.
$$

Joining roots adds logs on positive-degree rows. Adding an edge gives $\log Af\ge\log d+P\log f$ on these rows by concavity. Positive edges only lead to positive-degree vertices. Averaging preserves $\pi$, which gives the induction. Zero-degree rows have zero stationary mass.

Freeze the initial vertex $x$ in the test. Apply the same recursion to the decorated path, carrying $\log\phi(x,\cdot)$ through its $n$ transition steps. For $R(x)=\mathbb E_y K(x,y)\phi(x,y)$ the result is

$$
\mathbb E_\pi\log R\ge e\,\mathbb E_\pi\log d+\mathbb E_{Q_n}\log\phi .
$$

Apply $\log u\le u-1$ to $R(x)/(d(x)p^{e-1})$ on positive-degree rows and use $\mathbb E_\pi\log d=\log p+d_\pi$. The omitted isolated rows contribute nonnegatively to $\mathbb E R$. This proves (5). The ordinary tree estimate also gives $\mathbb E K\ge p^e$, hence $M\ge p^{er}$ by convexity.

### Duality and the sharp examples

Take any real $z$ with $\mathbb E\exp z\le1$. Put $\tau=M^{1/r}$ and $\phi=(p^e/\tau)\exp((r-1)z/r)$. Hölder gives $\mathbb E K\phi\le p^e$. The formal proof uses the integer-power Young inequality $rxy^{r-1}\le x^r+(r-1)y^r$ for $x,y\ge0$. Substitution into (5) gives

$$
r(e-1)d_\pi+(r-1)\mathbb E_{Q_n}z\le\mathcal L.
\tag{6}
$$

To get (4), use $z=\log((q_n+\delta)/(1+\delta))$ for $\delta>0$. This has exponential mean one and loses at most $\delta$ in the endpoint integral. This avoids a logarithmic test at zero probability.

By $d_\pi\ge0$ and $J_n-2d_\pi\ge0$, (4) implies every inequality in (3). Two explicit hosts show necessity.

| Host on two equally likely points | $p$ | $d_\pi$ | $J_n$ | $\mathcal L$ |
|---|---|---|---|---|
| Both loops of weight one, zero elsewhere | $1/2$ | $0$ | $\log 2$ | $(r-1)\log 2$ |
| One loop of weight one, zero elsewhere | $1/4$ | $\log 2$ | $2\log 2$ | $(r(e-1)+2(r-1))\log 2$ |

The first walk preserves the initial point. In the second, the stationary walk stays at the only positive-degree point. Every contributing assignment sends the whole glued tree to that point. The second witness explains why excluding isolates would change the proof of sharpness.

## 3. The cut estimate without a density floor

The next step is to recover one-step discrepancy from the joint law after $n$ steps. The estimate we use is stronger than a bound on one fixed endpoint correlation.

Let each starting point $x$ select its own function $t_x:V\to[0,1]$. Write $b(x)=P^n(t_x-\mathbb E t_x)(x)$. The conditional test

$$
z(x,y)=4b(x)(t_x(y)-\mathbb E t_x)-2b(x)^2
$$

has exponential mean at most one on every row. Indeed, the chord bound for the exponential reduces the centered moment generating function on $[0,1]$ to the Bernoulli case. The second derivative of $\log(1-a+a\exp u)$ is at most $1/4$ for $0\le a\le1$. Subtracting the constant and linear terms gives an upper bound of $u^2/8$. This finite Hoeffding estimate is proved in `Hoeffding.lean`. Since $\mathbb E_{Q_n}z=2\mathbb E_\pi b^2$, equation (6) yields

$$
r(e-1)d_\pi+2(r-1)\mathbb E_\pi b^2\le\mathcal L.
\tag{7}
$$

The square is taken **before** averaging over the initial point. This order is useful when the walk has negative eigenvalues or the test has cancellation.

For $\|f\|_{2,\pi}\le1$ the sequence $a_j=\|P^j f\|_{2,\pi}^2$ satisfies $a_{j+1}^2\le a_j a_{j+2}$ by self-adjointness and Cauchy–Schwarz. Hence $a_1^n\le a_n$ for $n\ge1$. The induction first shows $a_j a_1\le a_{j+1}$ and handles zeros before cancelling. Thus for any $|w|\le1$,

$$
|\mathbb E_\pi w\,Pf|^{2n}\le\mathbb E_\pi (P^n f)^2.
$$

For two tests $u,v$ in $[0,1]$, stationarity gives the exact splitting

$$
\frac{C(u,v)}p
=\mathbb E_\pi[uP(v-\mathbb E v)]
  +\mathbb E_\pi[(\mathbb E v)P(u-\mathbb E u)].
$$

The second term accounts for the difference between uniform and degree-weighted sampling. Both centered functions have absolute value at most one. Apply the power estimate to each term and (7) to each corresponding test. Using $(x+y)^{2n}\le4^n(x^{2n}+y^{2n})$ gives

$$
(r-1)(D/p)^{2n}\le 4^n\mathcal L
\le4^n\log(M_*/p^{er}).
\tag{8}
$$

The bound is uniform in the number of vertices and in $p>0$. In particular it controls relative discrepancy for varying $p$ when the relative counting error tends to zero. The constant $4^n$ is a sufficient constant. Its optimality is not asserted.

### Reduction of the theta count

Split each branch into two pieces of length $a_i$ at its midpoint. Then

$$
K_{2a_i}(x,y)=\mathbb E_z K_{a_i}(x,z)K_{a_i}(y,z).
$$

Thus $T$ is a second moment of the conditional density of the tree with one center and arms of lengths $a_i$, given all its leaf images. Keep the two leaves with smallest total arm length $g$, averaging out the others before squaring. This gives $T\ge M$ with $r=2$, $e=S$, $n=g$. The implementation `fold_theta` proves the reduction by repeatedly opening one midpoint, without requiring an isomorphism of abstract graph types.

Equation (8) now gives the logarithmic bound in (1). Apply $\log t\le t-1$ for the linear form. If $T=p^E$, every singleton cut vanishes, which forces $W(x,y)=p$ entry by entry. A constant kernel attains the benchmark by direct evaluation. When $p=0$, nonnegativity already forces the zero matrix. The same argument proves `spine_equality`.

## 4. Regular hosts and the optimal coefficient

Suppose now that $d=p$ everywhere. Put $B_j=K_j-p^j$ for $j\ge1$. Composition gives

$$
\mathbb E_x B_i(x,z) B_j(x,w)=B_{i+j}(z,w).
$$

Expand the midpoint factors of the theta count using $K_{2a_i}(x,y)=p^{2a_i}+\mathbb E_z B_{a_i}(x,z) B_{a_i}(y,z)$. Each subset of centered factors gives an average of a square multiplied by nonnegative constants. The empty subset gives $p^E$. Singletons integrate to zero. Keeping all two-element subsets gives

$$
T-p^E\ge\sum_{i<j} p^{E-2(a_i+a_j)}\|B_{a_i+a_j}\|_{L^2(\mu^2)}^2.
\tag{9}
$$

The Lean functions `oneScore` and `pairScore` record the pair sum recursively. Each chosen pair is charged once, at its first index, including repetitions of the same length.

For $\|f\|_2\le1$, the centered test $f-\mathbb E f$ still has norm at most one. The log-convexity argument for $A$ and the Hilbert–Schmidt bound give

$$
\|Af-p\mathbb E f\|_2^{2j}
\le \|A^j(f-\mathbb E f)\|_2^2\le\|B_j\|_2^2.
$$

For $0\le v\le1$ we have $\|2(v-\mathbb E v)\|_2\le1$. Regularity centers the output as well, so the two centered and doubled tests give the factor $4$ in $4|C(u,v)|$. Combining these statements with (9) proves (2).

### Sharpness and repeated shortest cycles

On two equally weighted points take the sign function $\sigma=\pm1$ and set

$$
W(x,y)=\rho+\eta\,\sigma(x)\sigma(y),
\qquad 0<\eta\le\min(\rho,1-\rho).
$$

This is a regular host. A singleton square has discrepancy $\eta/4$. This equals $D$ because every full-row or full-column cut vanishes and the other nonzero cuts have the same absolute value. The function $\sigma$ has unit norm with centered image $\eta\sigma$. For a list $F$ of actual positive branch lengths the theta density is

$$
\tfrac12\left(\prod_{j\in F}(\rho^j+\eta^j)
+\prod_{j\in F}(\rho^j-\eta^j)\right).
$$

Only even subsets remain. If all pair sums are at least $G$ and $N$ pairs attain it, `block_expansion` proves

$$
0\le T-\rho^E-N\rho^{E-G}\eta^G
\le\left(\binom{k}{2}+\binom{k}{4}\right)\eta^{G+1}.
$$

Here $E=\sum_{j\in F}j$. Pairs count positions, even if the corresponding lengths are equal. The proof bounds the parity parts recursively, so the remainder covers all higher even subsets. For $F=2L$ and $G=2g$ the coefficient is $N_g\rho^{E-2g}$. Choosing $\eta$ arbitrarily small rules out any larger constant for either test in (2). The Lean equivalences `best_cut` and `best_operator` include signed proposed constants.

The coarser upper bound $T-\rho^E\le\binom{k}{2}\eta^G$ gives counterexamples to every smaller real power in (1). Larger powers work since each absolute cut is at most one. For any decorated path on a regular host, $K=p^{e-n}K_n$. Its $r$-th moment is a scalar times a theta density with $r$ equal branches of length $n$. The same two-point test proves optimality of $2n$ for all two-endpoint moments. This sharpness result does not require arbitrary additional pins.

## 5. Rigidity of the entropy estimate

**Theorem 4.** Assume $W$ is regular, $p>0$ and $n\ge2$. Equality in (4) for any one $r\ge2$ holds if and only if all positive entries of $W$ have a common value and the support is rectangular, meaning

$$
W(x,u)W(y,u)W(y,v)>0 \quad\Longrightarrow\quad W(x,v)>0.
$$

These conditions then give equality for all $r$ and all decorated paths. No such classification is claimed for irregular hosts.

To prove the result, regularity gives $d_\pi=0$, $q_n=K_n/p^n$ and $M/p^{er}=\mathbb E q_n^r$. The logarithmic tangent applied to $q_n^{r-1}/\mathbb E q_n^r$ under the law $Q_n$ shows equality exactly when $q_n$ takes a single value $c>0$ on its positive support. This is the familiar equality criterion for the comparison of Shannon and Rényi divergences.

It remains to descend from time $n$ to one step. Write $R_j=K_j/p^j$, so $R_j$ is a symmetric Markov density of row mean one. Suppose $R_j$ is zero or $c$, with $j\ge2$. Fix an edge $x\sim u$ of positive weight. The support of $R_{j-1}(u,\cdot)$ lies inside that of $R_j(x,\cdot)$, so the two rows have inner product $c$. The latter row has squared norm $c$, while

$$
\|R_{j-1}(u,\cdot)\|_2^2=R_{2j-2}(u,u)\le c.
$$

For $j=2$ use the diagonal of $R_2$. For $j>2$ compose $R_j$ with the probability row of $R_{j-2}$. The squared distance between the rows is therefore zero. Every vertex has a neighbor, so the same two values occur one step earlier. Iteration proves flatness at one and two steps. Any three positive corners create a positive two-step connection, and the row identity then supplies the fourth corner.

Conversely, neighbors of a common vertex have identical rows under the two stated conditions. This gives the row identity at every step, hence the required two-valued endpoint law. In particular a permutation matrix of an involution realizes both loops and transpositions. On $N$ vertices it has $J_n=\log N$ and $\mathcal L=(r-1)\log N$ at every time. When $n=1$, the entropy equality requires only a common positive value. This explains the distance hypothesis.

## 6. Operator control for irregular hosts

Cut estimates alone do not give the same power for unbounded $L^2$ tests. A separate argument gives a fixed-density operator estimate. Put $k=e-n$, $V_d=\mathbb E(d-p)^2$, $F=\mathbb E(K-p^e)^2$, and $\Delta_r=M-p^{er}$. For $e\ge2$ and $p>0$ we prove

$$
p^{(r-2)e+2e-1+2k}\Lambda^{2n}
\le 4^n(4k^2+2)\Delta_r.
\tag{10}
$$

The density factor in (10) is weaker than the one in the cut estimate. Its optimality is open in this account.

First, the log induction for a tree, followed by a tangent at $d(x)p^{e-1}$ and the scalar bound $4(x\log(x/y)-x+y)\ge(x-y)^2$ on $[0,1]$ with $y>0$, gives

$$
4(\mathbb E K-p^e)\ge (e-1)p^{e-1}V_d .
$$

For $x,b\ge0$ and integer $r\ge2$, the quadratic remainder in $x^r-b^r-rb^{r-1}(x-b)$ is at least $b^{r-2}(x-b)^2$. Hence

$$
\Delta_r\ge p^{(r-2)e}\left(F+\tfrac12 p^{2e-1}V_d\right).
$$

Second, each off-path edge costs at most $\sqrt{V_d}$ in normalized $L^2$ error. For a rooted branch replace the value at each vertex by its constant-kernel prediction. Joining two branches adds errors, since every factor lies between zero and one. At an edge use the contraction of $A$ in $L^2$ and $A1=d$. Applying the same recurrence with the final vertex fixed and then averaging over that vertex gives

$$
\|K-p^k K_n\|_2^2\le k^2 V_d,\qquad
p^{2k}\|K_n-p^n\|_2^2\le 2(F+k^2 V_d).
$$

For $\|f\|_2\le1$, split the output into $A(f-\mathbb E f)$ and $(d-p)\mathbb E f$. Log-convexity for the first term and $V_d^n\le V_d$ for the second yield $\Lambda^{2n}\le4^n(\|K_n-p^n\|_2^2+V_d)$. The preceding inequalities give (10). The theta version `theta_operator` follows by midpoint projection. The two-point sign vector also rules out a smaller fixed-density power in this estimate.

## 7. Scope and comparison with earlier work

### Labelled copies

CFS use labelled copies on [p. 386](https://people.math.ethz.ch/~sudakovb/hereditary-quasirandomness.pdf#page=2) and test every subset in the edge conclusion. For a loopless simple host on $N$ vertices our $p=2|E(W)|/N^2$. With $u=v=\mathbf1_U$ the discrepancy is $(2|E(W[U])|-p|U|^2)/N^2$. For a pattern with $v_H$ vertices, at most $\binom{v_H}{2} N^{v_H-1}$ assignments have an identified pair. Thus a normalized injective count within $\delta$ of $p^E$ gives

$$
D^{2g}\le 4^g p^{2g-E}\left(\delta+\binom{v_H}{2}/N\right).
$$

Replacing $p$ by the conventional density $|E(W)|/\binom N2$ costs at most $1/N$ in density and $E/N$ in the benchmark. At fixed positive target density this gives the girth rate after taking $N$ sufficiently large for each accuracy. These elementary translations and the girth identification are outside the kernel proof. The converse constructions establish optimality directly in the finite **weighted** model. No probabilistic rounding theorem for simple graphs is needed or formalized here.

### Prior results and attribution

* [Conlon, Fox and Sudakov, Section 4](https://doi.org/10.1017/S0305004116001055) motivate the power and the two-block test. They already explain the obstruction for general girth. We use the opposite choice of perturbation sign, which does not affect even branch lengths.
* [Conlon, Kim, Lee and Lee, Theorem 1.2 and its proof](https://arxiv.org/pdf/1510.06533#page=12) establish the Sidorenko property for strongly tree-decomposable graphs. Keeping the degree term in the branching walk entropy and the exact entropy of a two-vertex overlap yields (4) for simple gluings ($n\ge2$) on simple hosts. The argument here implements the estimate for weighted hosts by positive tests, identifies the complete coefficient region and extracts quantitative forcing from the conditional law.
* [Im, Li and Liu, Theorem 1.3](https://doi.org/10.1017/S0963548325100242) include the ordinary density lower bound for even generalized theta graphs. [Zhao, equation (2)](https://arxiv.org/pdf/2607.02260#page=2) gives a general degree-entropy estimate and notes sharpness for square indicators in Remark 3.3. The one-loop witness in our table is a two-point instance of that construction. For the two-endpoint tree gluing with $n\ge2$, there are $er$ edges and $r(e-1)+2$ vertices. Writing $J_n=2d_\pi+I(X_0;X_n)$ gives the same degree coefficient $2er-[r(e-1)+2]$ and retains an additional $(r-1)I(X_0;X_n)$.
* An [online Lean report on spectral theta inequalities](https://mathematics.distributed.systems/problems/open-sidorenko-graph-homomorphisms.html) gives a forcing bound for an even number of even branches using the total edge count. Its spectral expansion suggests (9) by retaining two nonconstant factors on a regular host. The present proof uses real averages, works for any branch count at least two, gives the girth rate on irregular hosts and matches the regular constants with explicit perturbations.
* The equality criterion for Rényi comparison is classical, see [van Erven and Harremoës, Theorem 3](https://arxiv.org/pdf/1206.2459#page=6). The three-corner condition is the usual rectangular relation, see [Dyer and Richerby, Lemma 1](https://arxiv.org/pdf/1003.3879#page=7). The argument in Section 5 relates these facts by descending from a single walk time to one edge.

The literature check is limited to the accessible sources and indexes listed in the metadata. This technical note reports a Lean development. It does not establish historical priority or peer review.
