# From sampled successors to random-target hitting times

The [stability proof](main.md) counts roots of random maps. Why does a bound on those counts tell us how long a Markov chain takes to hit a target? The answer follows from the polynomial

$$
F(X)=\det(XI+I-P)=\sum_{k=0}^n c_k X^k.
$$

Let $P$ be a row-stochastic matrix on a nonempty finite set $V$ of size $n$. The Lean definition [`constant`](../lean/KemenyRatio.lean#L13) takes $K=c_2/c_1$, with $c_1>0$ required for the interpretation below. For irreducible $P$ and stationary law $\pi$, the identities proved here give, for every starting state $i$,

$$
K=\frac{\texttt{twoMass}}{2\,\texttt{oneMass}}
=\operatorname{tr}\bigl((I-P+\mathbf 1\pi)^{-1}\bigr)-1
=\sum_{m=0}^{\infty}\sum_{j\in V}\pi_j\,\Pr_i(T_j>m).
$$

Here $T_j$ is the first visit to $j$ at a time **at least zero**. If the target equals the starting state, the waiting time vanishes. Jim Pitman and Wenpin Tang use a positive return time on the diagonal in [*Tree formulas, mean first passage times and Kemeny's constant of a Markov chain*, Bernoulli 24 (2018), p. 1947, Corollary 1.4, equation (1.15)](https://doi.org/10.3150/16-BEJ916). Their value is $1+\Sigma^{(2)}/\Sigma^{(1)}$. The extra contribution at starting state $i$ is $\pi_i(1/\pi_i)=1$. Our $K$ equals their forest ratio $\Sigma^{(2)}/\Sigma^{(1)}$.

## 1. Why root sets appear in a determinant

For $S\subseteq V$, let [`cut P S`](../lean/Forest.lean#L19) be $I-P$ with row $i$ replaced by $e_i^\top$ for each $i\in S$. Sample a successor $f(i)$ independently at every vertex, including the vertices of $S$. Write $w(f)=\prod_i P_{i,f(i)}$. The key identity is

$$
\det(\operatorname{cut}(P,S))
=\sum_{f\,:\,V\to V}w(f)\,\mathbf 1_{\{\text{every orbit of }f\text{ meets }S\}}.
$$

First fix a deterministic map $f$. Its transition matrix has row $e_{f(i)}^\top$ at $i$. By [`hits_iff_iterate`](../lean/Reach.lean#L13), every orbit meets $S$ precisely when every nonempty forward-invariant set meets $S$.

Suppose $i\notin S$ and $f(i)\in S$. Add row $f(i)$ to row $i$. The new row is $e_i^\top$, so this operation replaces $S$ by $S\cup\{i\}$ while [preserving the determinant](../lean/Forest.lean#L39). It [preserves the orbit test](../lean/Forest.lean#L27) too, since an orbit reaching $i$ enters $S$ one step later.

Repeat until no such $i$ exists. If the boundary fills $V$, the final matrix is the identity. Otherwise its nonempty complement is forward-invariant, and the corresponding columns [sum to zero](../lean/Forest.lean#L54). Thus the [deterministic determinant](../lean/Forest.lean#L71) is exactly the indicator in the formula. Row multilinearity now gives [`cut_det`](../lean/Forest.lean#L95). At a root, summing over its unused successor multiplies the row by $\sum_k P_{ik}=1$. This is why sampling successors even at the roots counts each directed forest with the correct weight.

## 2. The factor of two

In each row of $XI+I-P$, choose either $Xe_i^\top$ or the corresponding row of $I-P$. Group terms by the set of rows that supplied $X$. The [full expansion](../lean/ForestPoly.lean#L21) gives

$$
F(X)=\sum_{S\subseteq V} X^{|S|}\det(\operatorname{cut}(P,S)).
$$

For each $f$, [`roots`](../lean/Base.lean#L23) collects vertices reached by every orbit. The count [`pairs`](../lean/Moments.lean#L12) uses **ordered** pairs of distinct vertices whose two-element target set meets every orbit. A two-element root set appears once in $c_2$ and twice in this ordered count. The [marked-pair bijection](../lean/ForestPoly.lean#L62) makes this multiplicity explicit. Interchanging finite sums yields

$$
c_1=\sum_f w(f)\,|\operatorname{roots}(f)|,\qquad
2c_2=\sum_f w(f)\,\operatorname{pairs}(f).
$$

See [`one_mass_coeff`](../lean/KemenyRatio.lean#L16), [`two_mass_coeff`](../lean/KemenyRatio.lean#L26) and [`excess_eq`](../lean/KemenyRatio.lean#L37). These explain the normalization $\texttt{excess}=2K-(n-1)$. The denominator is [positive exactly when](../lean/Domain.lean#L74) some vertex is reachable from every vertex by positive transitions. A shortest-path choice of successors gives one positive-weight witness.

## 3. An identity that removes the zero eigenvalue

Take any real row $v$ of sum one. Put $R=\mathbf 1v$, $Q=I-P+R$ and $L=XI+I-P$. The two relations $R^2=R$ and $LR=XR$ imply

$$
(L+R)(I+(X-1)R)=L(I+XR).
$$

Indeed both sides equal $L+X^2R$. The [rank-one determinant formula](../lean/ForestTrace.lean#L45) gives $\det(I+tR)=1+t$, so taking determinants yields [`shift_pinned`](../lean/ForestTrace.lean#L54),

$$
X\det(XI+Q)=(1+X)F(X).
$$

Comparing constant and linear terms gives $c_0=0$ and [`pinned_det`](../lean/ForestTrace.lean#L84), namely $\det Q=c_1$. When $c_1>0$, factor $XI+Q=Q(I+XQ^{-1})$. The [linear coefficient](../lean/ForestTrace.lean#L37) of its determinant is $c_1\operatorname{tr}(Q^{-1})$. Comparing quadratic terms in the displayed identity gives $c_1\operatorname{tr}(Q^{-1})=c_1+c_2$. Thus [`constant_trace`](../lean/ForestTrace.lean#L93) holds for every such $v$, without a diagonalizability assumption.

## 4. The stationary law and the first-step equations

Now assume [irreducibility](../lean/Domain.lean#L19). Fix a vertex $r$, take $v=e_r^\top$ and write $B=Q^{-1}$. From $Q\mathbf 1=\mathbf 1$ the [rows of $B$ sum to one](../lean/ForestPassage.lean#L47). Row $r$ of $BQ=I$ shows that $\pi=B_{r,\cdot}$ is stationary. Column $j$ of $QB=I$ gives

$$
B_{ij}-\sum_k P_{ik} B_{kj}=\mathbf 1_{\{i=j\}}-\pi_j.
$$

If $\pi_j\leq 0$, this column is superharmonic and the inequality is strict at $j$. At a minimum, all positive-probability successors must also minimize the column. [Propagation along paths](../lean/ForestPassage.lean#L28) forces a constant column, a contradiction. This proves [existence](../lean/ForestPassage.lean#L59). Every stationary probability $w$ satisfies $wQ=e_r^\top$, which gives [uniqueness](../lean/ForestPassage.lean#L106).

Next take $v=\pi$ and put $Z=Q^{-1}$. Since $\pi Z=\pi$, the same column identity holds with $Z$ in place of $B$. Consequently

$$
H_{ij}=\frac{Z_{jj}-Z_{ij}}{\pi_j},\qquad
H_{jj}=0,\qquad H_{ij}=1+\sum_k P_{ik}H_{kj}\quad(i\ne j).
$$

See [`meanTimes_passage`](../lean/ForestPassage.lean#L118). For target $j$ the equations have coefficient matrix $\operatorname{cut}(P,\{j\})$. Its [positive determinant](../lean/ForestPassage.lean#L137) proves [uniqueness](../lean/ForestPassage.lean#L149). Multiplying the formula for $H_{ij}$ by $\pi_j$ and adding over $j$ gives [`passage_average`](../lean/ForestPassage.lean#L164), since row $i$ of $Z$ sums to one.

## 5. Convergence of the tail sum

Lean represents the finite-time avoidance probabilities [recursively](../lean/ForestSurvival.lean#L31). For a fixed target $j$,

$$
s_0(i)=\mathbf 1_{\{i\ne j\}},\qquad
s_{m+1}(i)=\mathbf 1_{\{i\ne j\}}\sum_k P_{ik}s_m(k).
$$

This is the first-step recursion for avoiding $j$ at times $0,\ldots,m$. Lean works directly with this recursion. Constructing a probability measure on infinite paths lies outside the formalization.

At a negative minimum of a column of $H$, the first-step equation would force the minimum to exceed itself by at least one. Thus [`passage_nonneg`](../lean/ForestSurvival.lean#L17) starts an induction giving [the truncated bound](../lean/ForestSurvival.lean#L52) $\sum_{m<N}s_m(i)\le H_{ij}$. Each summand is [between zero and one](../lean/ForestSurvival.lean#L38). Hence the series [converges](../lean/ForestSurvival.lean#L67). Separating its first term and commuting the convergent sums with the finite transition sum shows that the limit [solves the first-step equations](../lean/ForestSurvival.lean#L74). Uniqueness gives [`survival_hasSum`](../lean/ForestSurvival.lean#L85). Finally [`random_target`](../lean/ForestSurvival.lean#L92) sums over stationary targets and proves convergence to $K$ for every initial state.
