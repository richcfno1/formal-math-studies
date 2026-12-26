# From a clipped response to an optimal sensor design

## 1. The recovery problem

All inequalities on vectors are coordinatewise. Let $I$ be a finite set. The directed matrix $K$ has nonnegative entries. Its certificate is a vector $w>0$ satisfying $Kw<w$. This permits large row sums. For example, two unit-weight sources may both feed a collector of weight three. Let

$$
x=S_{l,u}(f),\qquad x_i=\min\{u_i,\max\{l_i,f_i+(Kx)_i\}\},\qquad l\le u.
$$

Write $T(a)=S_{0,W}(a)$ and $Q(f)=S_{-W,W}(f)$, with $W\ge0$. We know the network, the obstacles, an input bound $|f|\le a$ and the specification $|y-f|\le d$ of the vector of possible readings. The nonnegative vectors $W,a,d$ can have arbitrary zero coordinates. A strategy sees at most $k$ entries of $y$, each index chosen as a function of the previous readings. The output is a vector estimate of $Q(f)$.

The main question is which worst-case error guarantees can be met. Let $\mathcal C$ be a set of acceptable nonnegative absolute-error vectors, closed under coordinatewise decrease within the cone and under midpoints. This includes simultaneous per-coordinate thresholds and $\sum_i p_i |e_i|\le b$ for any $p\ge0$. No topological closure is required.

**Recovery theorem** (`minimax`). A deterministic decision tree of depth at most $k$ can guarantee $\mathcal C$ if and only if some $B\subseteq I$ with $|B|\le k$ satisfies $V(B)\in\mathcal C$, where

$$
r_i(B)=
\begin{cases}\min(a_i,d_i)&i\in B,\\a_i&i\notin B,\end{cases}
\qquad V(B)=T(r(B)).
$$

In particular the scalar minimax radius at $t$ is $\min_{|B|\le k}V_t(B)$, attained even for $k=0$ and for $k>|I|$. An optimal fixed set can depend on the error criterion. For a given set the same algorithm works for every admissible criterion containing its radius vector.

## 2. Comparison and the exact signed envelope

### Existence without iteration

The clipping map $F$ is monotone. Between barriers $b\le F(b)$, $F(c)\le c$, $b\le c$, take the coordinatewise supremum $x$ of all $v\le c$ satisfying $v\le F(v)$. The set is nonempty. Each $v$ satisfies $v\le F(x)$, hence $x\le F(x)$. Now $F(x)$ belongs to the same set, so $F(x)\le x$. The obstacles are barriers. The argument in `between` uses real suprema separately for each coordinate.

For uniqueness it suffices to prove a one-sided maximum principle. If $d_i\le(Kd)_i$ wherever $d_i>0$, then $d\le0$. Otherwise some $j$ maximizes $d_j/w_j=\alpha>0$, and $d_j\le(Kd)_j\le\alpha(Kw)_j<d_j$. In the empty network there is no such index. The same test compares any two vectors whose excess obeys this inequality on its positive coordinates.

For a clipped solution $x$, the inequality $x_i\le f_i+(Kx)_i$ holds when $x_i>l_i$, and the reverse inequality holds when $x_i<u_i$. Together with box membership these tests characterize $x$. They give uniqueness and order in the forcing. No strict width is needed. If $l_i=u_i$, neither test is required at $i$.

### A variational interpretation

If $m_i>0$ and $m_iK_{ij}=m_jK_{ji}$ then the solution is the unique minimizer in the box of

$$
E_f(x)=\tfrac12\sum_i m_i x_i(x_i-(Kx)_i)-\sum_i m_i f_i x_i.
$$

Here $m$ and the barrier $w$ serve different purposes. Balance gives the symmetry of the bilinear form. Using
$2x_ix_j\le x_i^2w_j/w_i+x_j^2w_i/w_j$
and exchanging indices gives the lower bound
$\sum_i m_i x_i^2(w_i-(Kw)_i)/w_i$
on the quadratic form before the factor $1/2$. It is positive off zero. Expanding the energy at the fixed point, each first-order term has nonnegative sign by the two obstacle tests. This proves `minimum`. The remaining arguments do not require balance.

### A single sharp base point

For every signed vector $h$ and arbitrary $g-f\le h$,

$$
S_{l,u}(g)-S_{l,u}(f)\le S_{0,u-l}(h).
$$

Indeed the difference $D$ is bounded above by $u-l$. Wherever $D_i>0$, the new point is above its lower obstacle and the old point is below its upper obstacle. Subtracting the two tests yields $D_i\le h_i+(KD)_i$. This is enough for comparison with the right side even when other entries of $D$ are negative.

The bound is attained as a vector for every $h$ using the same base $f=l-Kl$ and $g=f+h$. The old solution is $l$, and translation by $l$ carries the half-box equation to the new equation. This proves `sharp` and `least_bound`. It identifies the least uniform upper bound even when some shocks are negative. The lower envelope follows on exchanging the two loads.

## 3. Why adaptivity has no advantage

### Lower bound from a zero transcript

The inductive predicate `Reads k A` represents a deterministic strategy. It can stop and output a constant, or query one coordinate and branch on the exact real response with budget reduced by one. There is no finite discretization, regularity condition or limit on the number of branches. Repetitions are allowed.

Trace a tree while responding zero. Let $B$ be the distinct indices used. Then $|B|\le k$ and the output is the same for every reading vector vanishing on $B$. The predicate proved by `zero_path` needs only this constancy property. Its witness is built recursively by adjoining the queried index to the zero branch.

Consider the inputs $r(B)$ and $-r(B)$. On $B$ both produce valid zero readings. Off $B$ set the reading equal to the actual input. For nonnegative $r$ the solution $Q(r)$ equals $T(r)$, and odd reflection gives $Q(-r)=-T(r)$. If the common output is $v$, the coordinatewise triangle inequality gives

$$
V(B)\le \frac{|v-V(B)|+|v+V(B)|}{2}.
$$

If both error vectors are acceptable, so is $V(B)$. The midpoint step matters for total error. A single member of the opposite input pair need not have larger error in every coordinate.

### The upper bound is implementable

For fixed $B$ and each measured $i$, intersect $[-a_i,a_i]$ with $[y_i-d_i,y_i+d_i]$. Leave unmeasured intervals unchanged. Write $f^-,f^+$ for their endpoints. When a reading is admissible, $f^-\le f\le f^+$ and $f^+-f^-\le2r(B)$. The estimator is

$$
A_B(y)=\frac{Q(f^-)+Q(f^+)}2.
$$

Order and the increment envelope bound its error by $\tfrac12 S_{0,2W}(2r(B))=V(B)$. The identity follows by doubling the half-box equations. Infeasible readings impose no condition. The proof `fixed` verifies that unobserved readings do not affect this function. The proof `simulation` turns any function of at most $k$ coordinates into a legal tree by fixing one argument at a time.

This reasoning concerns stored, adversarially perturbed measurements. It makes no independence assumption and assigns no probabilities. Independent fresh samples, randomized risk against an oblivious adversary and non-coordinate information would change the mathematical question.

## 4. Solving the single-target design problem

### Stop or continue

For $r\ge0$, $T(r)=\min(W,r+KT(r))$. Fix a stopping set $A\subseteq I$. Let $P_A(W,r)$ satisfy

$$
x_i=\begin{cases}
W_i&i\in A,\\
r_i+(Kx)_i&i\notin A.
\end{cases}
$$

These equations have a unique solution even with signed inputs. To get upper and lower barriers take $\pm c w$ with $c$ large enough that $cw\ge|W|$ and $c(w-Kw)\ge|r|$. Both denominators used in `linear_box` are positive. The same maximum principle compares the solutions. For every $A$, $T(r)\le P_A(W,r)$. Taking all sites where $T_i(r)=W_i$ gives equality in every coordinate.

Fix a target $t$. With $e_j$ the unit load at $j$, define

$$
b_A=P_A(W,a)_t,\qquad
p_{Aj}=(a_j-\min(a_j,d_j))\,P_A(0,e_j)_t .
$$

The Green coefficients $P_A(0,e_j)_t$ are nonnegative. Subtracting two policy equations preserves the same stopping set, and inserting a sensor changes only its own radius. Induction gives the exact price identity

$$
V_t(B)=\min_A\left(b_A-\sum_{j\in B}p_{Aj}\right).
$$

The two minima over policies and sensors commute. One exact algorithm enumerates stopping sets, computes their base values and prices, and retains at most $k$ largest prices in each. Zeros may be skipped. The best resulting cost is attained by a midpoint strategy. Enumeration can be exponential in the network size.

### Lower certificates and all optimal trees

For any $z\ge0$ and at most $k$ chosen indices,

$$
\sum_{j\in B}p_{Aj}\le U_A(z):=kz+\sum_j\max(p_{Aj}-z,0).
$$

For a maximum-price set, an exchange shows that each selected price is at least every unselected price. If all unselected prices vanish, take $z=0$. Otherwise that set must use the entire budget and one may take the largest unselected price. The inequality becomes equality. This handles tied prices, empty sets and oversized budgets uniformly.

The Lean theorem `dual` makes the quantifier order explicit. A number $q$ lower-bounds the error of **every** adaptive tree exactly when

$$
\forall A\subseteq I\quad \exists z_A\ge0\quad q+U_A(z_A)\le b_A.
$$

The cutoff can depend on the stopping set. The proof `design` supplies an attaining triple of stopping set, selected sensors and cutoff. The certificates are finite, with no claim of polynomial size.

More is true of any scalar-optimal adaptive tree. The zero-transcript argument gives a set $B$ with $V_t(B)$ no larger than the optimum, so equality holds. For **each** stopping policy touching this value at $B$, its prices satisfy the cutoff rule. Any strictly more valuable choice under that policy would strictly improve the network optimum. See `support_prices` and `optimal_tree` for these two statements.

## 5. Increasing marginal improvements

For $0\le f\le g$ and $h\ge0$ one has

$$
T(g+h)-T(g)\le T(f+h)-T(f).
$$

To see this, consider a coordinate at which the left increment strictly exceeds the right. Both increments are nonnegative, so $T(g)$ is strictly below its cap there. Also $T(f+h)$ must be below its cap, since otherwise monotonicity of the baselines rules out a violation. At these two middle points the continuation equation holds exactly. At the two remaining points the continuation expressions are upper bounds. Subtraction shows that the excess is at most $K$ applied to that excess. The maximum principle excludes a positive violation.

The sensor vector $r$ decreases by an additive nonnegative amount for each activated index. Substituting into the last inequality gives

$$
V(B\cup C)+V(B\cap C)\le V(B)+V(C).
$$

In particular $V$ is decreasing and submodular. For $B\subseteq C$ and $j\notin C$ the marginal **reduction** $V(B)-V(B\cup\{j\})$ is at most $V(C)-V(C\cup\{j\})$. Sensor benefit therefore has increasing returns.

### A five-node failure of greedy selection

Nodes 0 and 1 have independent unit bounds. Both feed node 3, which clips at one. Node 2 has bound $\varepsilon\in(0,1)$. Nodes 2 and 3 feed target 4 with cap two. All listed interactions are one, the other interactions vanish, the internal nodes have zero input bound and all measurements are exact. A strict positive barrier is $(1,1,1,3,6)$.

| Observations | Target error | Reduction from no readings |
|---|---:|---:|
| None | $1+\varepsilon$ | $0$ |
| Only 0 or only 1 | $1+\varepsilon$ | $0$ |
| Only 2 | $1$ | $\varepsilon$ |
| 2 and any one more | $1$ | $\varepsilon$ |
| 0 and 1 | $\varepsilon$ | $1$ |

The first greedy choice is uniquely 2. The other two source measurements are useful only together. No second choice can recover the lost opportunity. The proof `forkMinimax` checks the optimal value against all adaptive trees, and `greedyGap` rules out every positive constant approximation factor for the reduction.

### A full combinatorial problem in two layers

Take arbitrary finite source labels $V$, collector labels $E$ and sets $H_e\subseteq V$. Give exactly the sources unit uncertainty, take perfect readings, and cap every site at one. Collector $e$ receives unit weight from every source in $H_e$. There are no other interactions, so $K^2=0$. The weight vector with entries one and $1+|H_e|$ certifies strictness.

For an arbitrary sensor set, let $J$ be the observed sources. Each collector has residual value one exactly when $H_e$ is **not** contained in $J$. The empty hyperedge always has residual zero. Observing a collector uses a query for its input, which is already known. Thus with nonnegative collector weights $p_e$, guaranteeing total error at most $\sum_e p_e-b$ is equivalent to

$$
\exists J\subseteq V,\quad |J|\le k,\qquad \sum_{e:\ H_e\subseteq J} p_e\ge b .
$$

Both directions are formalized in `induced_weight`. Taking two endpoints for each label and unit weights gives `induced_edges`, the decision problem of inducing at least a specified number of edges. Distinct labels may have the same endpoints. Simple graphs form a special case. The formal claim is a reduction of objective thresholds.

## 6. Verification and context

The study combines classical ingredients with a recovery question posed here. [Massai, Como and Fagnani, Proposition 4, p. 14](https://arxiv.org/pdf/1912.04815v2#page=14) prove uniqueness of the saturated equilibrium under the spectral-radius condition. Their matrix convention can be transposed and the obstacles translated. Here a positive weight vector is supplied explicitly. [Foucart, Section 2](https://arxiv.org/pdf/2512.20826v2#page=3) develops optimal recovery algorithms for nonlinear quantities on convex models. Our proofs use the special order structure of the response and the zero transcript of a coordinate tree. [Chlamtáč, Dinitz, Konrad, Kortsarz and Rabanca](https://arxiv.org/abs/1605.04284) study the induced hyperedge optimization problem that appears in the construction.

The basic comparison method, midpoint estimators, fixed-policy equations and the top-$k$ cutoff identity all have classical precedents. The research question concerns the exact signed response envelope and its consequences for noisy adaptive sensing, including the optimal-policy conditions and the embedded design problems. The literature search provides no guarantee of priority. No publication or peer review is implied.

| Files in `lean/` | Proof responsibility |
|---|---|
| `Network`, `Obstacle`, `Envelope`, `Variational` | Supremum construction, comparison, increment law and reversible energy |
| `Information`, `Sensors`, `Minimax` | Real-valued queries, legal fixed designs and exact adaptive error region |
| `Policies`, `Prices`, `Cutoff`, `Duality`, `Main` | Price representation, two-sided certificates and necessary properties of optimal trees |
| `Diminishing`, `Greedy`, `Coverage` | Set inequalities, arbitrarily poor greedy gain and induced hyperedges |

[finite.py](../scripts/finite.py) solves 240 rational instances by enumerating contact patterns and checks the envelope, its common extremizer, reflection, interval spread and diminishing increments. [design.py](../scripts/design.py) compares 100 additional instances against all sensor sets, stopping sets and price cutoffs at prices or zero. It checks submodularity and the ordering of optimal sensors at every touching policy. These programs are independent checks. The formal proofs in [Audit.lean](../lean/Audit.lean) require no finite test as an assumption.
