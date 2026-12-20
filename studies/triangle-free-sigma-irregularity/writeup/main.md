# Maximum total sigma irregularity in triangle-free graphs

> Technical note for the Lean formalization. The main statement is [`Irregularity.literal`](../lean/Literal.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 6.1 of Filipovski, Dimitrov, Knor and Škrekovski. Every connected triangle-free graph maximizing total sigma irregularity is complete bipartite. When all complete bipartite graphs are excluded, the maximizers for $n\geq 10$ are obtained by deleting one edge from a complete bipartite graph and optimizing its part sizes after deletion. A bound on the degree sum at each missing pair determines both results.

## 1   Two extremal problems

Let $G$ be a finite simple undirected graph on $n$ vertices. For each vertex $x$ let $d(x)$ be its degree. The total sigma irregularity sums over all unordered pairs of distinct vertices,

$$T(G)=\sigma_t(G)=\sum_{\{x,y\}\subseteq V(G)}(d(x)-d(y))^2.\qquad (1)$$

This quantity equals $n^2$ times the degree variance [1]. Let $\mathcal{G}_0$ denote all connected triangle-free graphs on $n$ vertices. Remove every complete bipartite graph from this class to obtain $\mathcal{G}_1$. Write $K_{p,q}^{(0)}=K_{p,q}$ and let $K_{p,q}^{(1)}$ be obtained by deleting any one edge.

**Theorem 1.** For $k=0$ take $n\geq 2$, and for $k=1$ take $n\geq 10$. Write $q=n-p$ and minimize the following expression over all integers $p$ with $p,q\geq k+1$.

$$L_k(p)=(n^2-8(pq-k))^2+16nk(n-2).\qquad (2)$$

The maximum of $T$ over $\mathcal{G}_k$ is $(n^4-\min_p L_k(p))/16$. The graphs attaining it are precisely $K_{p,q}^{(k)}$ for minimizing $p$, up to isomorphism.

To find the optimal smaller part, consider the real root $p_*=(n-\sqrt{n^2/2-4k})/2$. The product $p(n-p)$ increases up to $n/2$. It suffices to test the two integers bracketing $p_*$, clipped to $[k+1,\lfloor n/2\rfloor]$. For $k=0$ this recovers [1, Proposition 3.3].

The case $k=0$ settles [1, Conjecture 6.1]. The case $k=1$ excludes a whole family, so its maximum need not be the second largest distinct value. The singleton graph has $T=0$ and admits the partition of sizes zero and one.

## 2   How far is an edge from covering the graph?

Write $m=|E(G)|$, let $Q=\sum_x d(x)^2$, and put

$$D=nm-Q=\sum_{xy\in E(G)}(n-d(x)-d(y)).\qquad (3)$$

The second equality counts $d(x)$ once per incident edge. Expanding (1) gives $T=nQ-4m^2$. We use both terms in the following identity.

$$n^4-16T=(n^2-8m)^2+16nD.\qquad (4)$$

In a triangle-free graph the two open neighborhoods at an edge are disjoint, so $D\geq 0$. By itself this inequality gives the continuous bound $T\leq n^4/16$. Rounding $m$ to an available product of part sizes can lose order $n^2$ in (4), making a quantitative estimate for $D$ necessary.

**Lemma 2.** If every edge satisfies $d(x)+d(y)<n$, then

$$n^4-16T\geq n^2(2n-1).\qquad (5)$$

Indeed $D\geq m$ by integrality. Replacing $D$ by $m$ in (4) and completing the square gives $(n(n-1)-8m)^2+n^2(2n-1)$.

**Lemma 3.** If an edge $uv$ satisfies $d(u)+d(v)=n$, the sets $A=N(u)$ and $B=N(v)$ partition the vertices into two independent sets.

Disjointness and the degree sum prove that they partition the vertices. An edge inside either neighborhood would form a triangle. Thus it remains to estimate (4) on a bipartite graph, allowing missing pairs between the parts.

For $n=2,3$, connectivity supplies an edge. If all edge sums were smaller than $n$, the two endpoints would each have degree at most one. They would form a whole component, forcing $n=2$, where their degree sum is already $n$. This deals with the smallest orders in the dichotomy.

## 3   The cost of missing pairs

Fix a bipartition $A,B$ of sizes $p,q$. Let $F$ consist of the $h=pq-m$ missing pairs in $A\times B$. For $x\in A$ write $r_x=q-d(x)$, and for $y\in B$ write $r_y=p-d(y)$. Both parts have degree sum $m$. Thus

$$D=\sum_{z}r_zd(z)=\sum_{(x,y)\in F}(d(x)+d(y)).\qquad (6)$$

For any $(x,y)\in F$, its row and column in the matrix of missing pairs meet in just that pair. Hence $r_x+r_y\leq h+1$. Substitution in (6) gives the stability bound

$$D\geq h(n-1-h).\qquad (7)$$

Concentrating all missing edges in a single row gives equality in (7).

Connectivity gives $D\geq 2h$ since both endpoints of every missing pair have positive degree. For $2\leq h\leq n-3$, the difference between the right side of (7) and $2(n-3)$ is $(h-2)(n-3-h)\geq 0$. For larger $h$, use $D\geq 2h$ instead. In particular,

$$h\geq 2\quad\Longrightarrow\quad n^4-16T\geq 32n(n-3).\qquad (8)$$

If $h=0$ then $D=0$. If $h=1$ then $D=n-2$ by (6), and both parts have at least two vertices by connectivity. The loss in (4) is exactly $L_h(p)$ in these two cases.

## 4   Rounding and the equality cases

Put $R(p)=n^2-8(p(n-p)-k)$ and $\ell_k=\min_p L_k(p)$. We need the following strict comparisons, for $n\geq4$ within the range of Theorem 1.

$$\ell_k<\min\{n^2(2n-1),32n(n-3)\},\qquad \ell_0<16n(n-2).\qquad (9)$$

For $k=0$ and $4\leq n\leq6$, test $p=1$. The three losses are $64,49,16$. For $k=1$ and $10\leq n\leq13$, test $p=2$. The losses are $1680,1809,1984,2289$. Direct substitution verifies (9).

For all remaining orders $R(k+1)\geq0$ and $R(\lfloor n/2\rfloor)<0$. Choose the last $b$ up to $\lfloor n/2\rfloor$ with $R(b)\geq0$. Then

$$\min\{|R(b)|,|R(b+1)|\}\leq 4(n-2b-1)\leq 4(n-3).$$

Indeed the first bound is half the difference $R(b)-R(b+1)=8(n-2b-1)$. This gives $\ell_k\leq16(n-3)^2+16nk(n-2)$. Substitution proves (9). For the cubic comparison subtract this bound from $n^2(2n-1)$ and expand in $n-7$ for $k=0$ or in $n-14$ for $k=1$. All coefficients are positive.

**Proof of Theorem 1.** A model with $p,q\geq k+1$ is connected since each part has a vertex adjacent to the entire opposite part. It is triangle-free. When $k=1$ its positive $D$ excludes any complete bipartition.

Such models attain $\ell_k$ in (4). By (5), (8) and (9), an optimal graph must admit a bipartition with at most one missing pair. In $\mathcal{G}_0$, (9) excludes one missing pair as well. In $\mathcal{G}_1$, zero missing pairs are excluded by definition. For $n=2,3$ the partition follows from Lemma 3 and a missing pair would require $n\geq4$. Formula (2) now gives precisely the stated equality cases.

## 5   Exact values and verification

Each column $p_k$ below records a minimizing smaller part. The last two columns illustrate the optimization after deleting one edge. These values follow directly from (2).

| $n$ | $p_0$ | $\max T$ in $\mathcal{G}_0$ | $p_1$ | $\max T$ in $\mathcal{G}_1$ |
|---|---|---|---|---|
| 10 | 1 | 576 | 2 | 520 |
| 12 | 2 | 1,280 | 2 | 1,172 |
| 20 | 3 | 9,996 | 3 | 9,640 |
| 30 | 4 | 50,336 | 4 | 49,424 |
| 50 | 7 | 390,096 | 7 | 387,600 |

At $n=10$ the ordinary optimizer is a star. Removing an edge from it disconnects a vertex. The constrained optimizer comes from $K_{2,8}$, explaining the need to optimize the part sizes separately.

**Formalization.** The Lean 4 development uses adjacency relations with symmetry and no loops. Connectivity is tested on every nontrivial cut. The integer variables `S` and `deficit` represent $2m$ and $2D$. The proof constructs each feasible model on the given finite vertex type and counts its missing pairs as a finite set.

`Irregularity.literal` proves the original claim using (1). The theorem `Irregularity.runner_up` identifies every optimizer in the restricted class. Its ordered sum is twice (1), as proved for every injective labeling. The optional Python check enumerates all connected labelled triangle-free graphs through order seven.

**Scope.** The tree ratio problem of [1, Conjecture 6.2] is treated in [2]. Our literature search through December 19, 2026 found no resolution of [1, Conjecture 6.1].

### References

[1] S. Filipovski, D. Dimitrov, M. Knor and R. Škrekovski. Some results on $\sigma_t$-irregularity. Ars Mathematica Contemporanea 26 (2026), #P4.01. [DOI](https://doi.org/10.26493/1855-3974.3268.60f) · [Conjecture 6.1, p. 11](https://amc-journal.eu/index.php/amc/article/download/3268/2206#page=11) · [Preprint](https://arxiv.org/abs/2411.04881).

[2] S. Cambie and J. Chang. Maximum ratio of (graph) irregularities. Discrete Applied Mathematics (2026). [DOI](https://doi.org/10.1016/j.dam.2026.04.031).
