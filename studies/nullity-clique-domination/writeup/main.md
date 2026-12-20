# A sharp inequality for graph nullity, clique number and domination

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We disprove Conjecture 1 of Aouchiche and Hansen [1] by an unbounded margin. We determine every nonnegative coefficient on the domination number that gives a uniform bound of the proposed type. The replacement $\eta+\omega+\gamma/2\leq n+1$ holds for every nonempty graph without isolated vertices.

Write $\eta$, $\omega$ and $\gamma$ for adjacency nullity, clique number and domination number. For connected graphs on $n\geq1$ vertices, the published conjecture asserts

$$\eta+\omega+\gamma\leq n+2.\qquad (1)$$

**Example.** Take a clique of six vertices paired into three pairs. Attach a disjoint four-cycle to each pair as in Section 2. The resulting connected graph of order 18 has $\eta=9$ and $\omega=\gamma=6$. Thus (1) would give $21\leq20$.

## 1   The corrected bound

All graphs here are finite, simple and undirected. A dominating set meets the closed neighborhood of every vertex. Its minimum size is $\gamma$. Write $A$ for the adjacency matrix. As in [1, p. 336],

$$\eta=\dim\ker A=n-\mathrm{rank}\,A.$$

Since $A$ is real symmetric, this dimension equals the multiplicity of the eigenvalue zero. The journal version of Conjecture 1 and its earlier formulation [2] agree.

**Theorem 1.** Every nonempty graph without isolated vertices satisfies

$$\eta+\omega+\frac{\gamma}{2}\leq n+1.\qquad (2)$$

**Theorem 2.** Fix real numbers $a\geq0$ and $b$. The inequality

$$\eta+\omega+a\gamma\leq n+b\qquad (3)$$

holds on all connected graphs of order at least two if and only if

$$a\leq\frac{1}{2}\quad\text{and}\quad b\geq2a.$$

Hence no constant added to the order repairs (1) while retaining its three coefficients. In (2) the order restriction is necessary. The singleton has $\eta=\omega=\gamma=1$ and satisfies (1), but it fails (2).

The proof begins with the graphs that force the restriction on $a$. We then show how a clique and a carefully chosen independent set control the rank of $A$.

## 2   A family with unbounded excess

For each positive integer $q$, construct $G_q$ from a clique of size $2q$. Partition its vertices into pairs $a_i,b_i$ for $1\leq i\leq q$. For each pair add two sets $X_i,Y_i$ of two vertices each, and all four edges between them.

Join $a_i$ to both vertices of $X_i$ and $b_i$ to both vertices of $Y_i$. Include no further edges. The resulting graph is connected and has $6q$ vertices. The opening example is $G_3$.

**Lemma 3.** For every positive $q$, both $\omega(G_q)$ and $\gamma(G_q)$ equal $2q$.

**Proof.** Give the clique vertices distinct colors. Each vertex of $X_i$ receives the color of $b_i$, and each vertex of $Y_i$ the color of $a_i$. This is a proper coloring, proving the upper bound on clique size. The original clique attains it.

The clique is also a dominating set. To prove minimality, consider a block of six vertices consisting of a pair and its two attached sets. Only vertices within this block can dominate a vertex of $X_i\cup Y_i$.

No single vertex of the block dominates all four attached vertices. A clique vertex misses one entire set. A vertex in an attached set misses the other vertex of that same set. Thus every dominating set has at least two vertices in each block. Summing proves the claim.

The two vertices of each attached set have identical open neighborhoods. These repetitions account for part of the nullity. There is also a dependence involving the two clique vertices of each block.

## 3   Computing the nullity

Let $z$ be a real vector on the vertices. Write $s_i=z(a_i)$, $t_i=z(b_i)$ and $S=\sum_i(s_i+t_i)$. Write $x_i$ and $y_i$ for the sums of the coordinates on $X_i$ and $Y_i$.

The equations $Az=0$ on the attached vertices and on the clique are respectively

$$s_i+y_i=t_i+x_i=0,$$

$$S-s_i+x_i=S-t_i+y_i=0.$$

Consequently $s_i+t_i=S$ for each $i$. Summation gives $S=qS$. If $q\geq2$, then $S=0$. In every block choose $s_i$ freely, set $t_i=-s_i$, and choose one coordinate in each attached pair freely. The other two coordinates are forced by $x_i=s_i$ and $y_i=-s_i$.

Conversely these choices give a kernel vector. This gives a linear bijection from the $3q$ free coordinates to the kernel, proving $\eta(G_q)=3q$. Thus for $q\geq2$ we obtain

$$\eta(G_q)+\omega(G_q)+\gamma(G_q)-6q=q.\qquad (4)$$

| $q$ | Order | $\eta$ | $\omega$ | $\gamma$ |
|---|---|---|---|---|
| 1 | 6 | 4 | 2 | 2 |
| 2 | 12 | 6 | 4 | 4 |
| 3 | 18 | 9 | 6 | 6 |
| 4 | 24 | 12 | 8 | 8 |

For $q=1$ the graph is $K_{3,3}$. Now both $s_1$ and $t_1$ are free, yielding four free coordinates. This case attains equality in (2).

## 4   Independent columns from two vertex sets

For a vertex $v$ write $A_v$ for column $v$ of $A$. We use the following rank estimate.

**Lemma 4.** Let $C$ be a clique with distinct vertices $a,b$. Let $u_1,\ldots,u_s$ be independent vertices, each nonadjacent to both $a$ and $b$. Suppose there exist vertices $v_1,\ldots,v_s$ such that $u_i$ is adjacent to $v_j$ exactly when $i=j$. Then

$$\mathrm{rank}\,A\geq |C|+s.$$

**Proof.** Consider a dependence

$$\sum_{c\in C} f_c A_c+\sum_i g_i A_{u_i}=0.$$

Put $F=\sum_{c\in C}f_c$. Evaluating at each clique vertex $c$ and then at each $u_i$ gives

$$F-f_c+\sum_i g_i A_{c,u_i}=0,\qquad \sum_{c\in C}f_c A_{u_i,c}=0.$$

Multiply the first relation by $f_c$ and sum over $c$. By symmetry of $A$, the mixed sum vanishes by the second relation. Thus

$$F^2=\sum_{c\in C} f_c^2.$$

The first relation at $a,b$ gives $f_a=f_b=F$. Removing $f_a^2$ from the last sum leaves zero. All remaining coefficients vanish, so $f_b=0$ forces $F=f_a=0$. Finally evaluation at $v_j$ gives $g_j=0$. This proves the required column independence.

## 5   Two applications of minimality

Assume $G$ has no isolated vertices and is nonempty. Fix a maximum clique $C$ and two distinct vertices $a,b$ of it. There is an edge in $G$, so $|C|=\omega\geq2$. Define

$$U=\{v:A_{a,v}=A_{b,v}=0\}.$$

The two chosen vertices dominate all of $V\setminus U$. Take an inclusion-maximal independent set $I$ in $U$. Every vertex in $U\setminus I$ has a neighbor in $I$.

We use a basic observation. If every vertex of a set $B$ has a neighbor in a set $D$, choose a smallest subset $S$ of $D$ with that property. For each $x\in S$ there exists $v_x\in B$ adjacent to $x$ and to no other member of $S$. Otherwise $S\setminus\{x\}$ would still suffice.

**First application.** Take $D=I$ and $B=U\setminus I$, obtaining a subset $X$ of $I$. The vertices of $X$ are independent and avoid the neighborhoods of $a,b$. The vertices $v_x$ give exactly the adjacencies required in Lemma 4. Consequently

$$|X|\leq\mathrm{rank}\,A-\omega.$$

**Second application.** Take $D=V$ and $B=I$. This is possible because there are no isolated vertices. Write $Y$ for the resulting subset. Now the vertices $v_y\in I$ provide the independent set for Lemma 4, and $Y$ supplies the other side of the identity matrix. Thus

$$|Y|\leq\mathrm{rank}\,A-\omega.$$

## 6   The rank bound and the correction

The set

$$\{a,b\}\cup X\cup Y$$

dominates the graph. In fact, $a,b$ cover everything outside $U$, the vertices of $X$ cover $U\setminus I$, and the vertices of $Y$ cover $I$. These three statements provide an adjacent member even to those vertices that belong to the chosen set.

It follows that

$$\gamma\leq 2+|X|+|Y|\leq 2+2(\mathrm{rank}\,A-\omega).$$

Substituting $\mathrm{rank}\,A=n-\eta$ proves Theorem 1. This argument works even for disconnected graphs as long as they are nonempty and have no isolated vertices. It also produces a total dominating set of the stated size.

**Why two applications are needed.** The set $I$ can be large even if the rank is small. For example, many vertices can share the same open neighborhood. The first application compresses the part of $I$ needed to cover the remaining vertices of $U$. The second compresses the set of neighbors needed to cover $I$ itself.

In the second application we switch the roles of the two sides. The vertices of $Y$ need not form an independent set, whereas their respective witnesses in $I$ do. This is what permits a second use of the same rank estimate.

The coefficient of two multiplying the rank difference cannot be decreased by enlarging the additive constant. Indeed, on $G_q$ with $q\geq2$ the rank difference is $q$ and $\gamma=2q$.

## 7   All coefficients in the proposed form

We now prove Theorem 2.

**Necessity.** The complete bipartite graph $G_1$ has order six, nullity four, clique number two and domination number two. Applying (3) to this graph gives $2a\leq b$.

For $q\geq2$, applying (3) to $G_q$ gives

$$3q+2q+2aq\leq6q+b,$$

or $(2a-1)q\leq b$. If $a>1/2$, a sufficiently large integer $q$ violates this inequality. Thus $a\leq1/2$.

**Sufficiency.** Assume $0\leq a\leq1/2$ and $b\geq2a$. When $\gamma\geq2$, Theorem 1 gives

$$\eta+\omega+a\gamma\leq n+1-\left(\frac{1}{2}-a\right)\gamma$$

$$\leq n+2a\leq n+b.$$

If $\gamma=1$, integrality in (2) gives $\eta+\omega\leq n$. Since $a\leq2a\leq b$, we again obtain (3). This completes the proof.

The conclusion keeps the coefficients of $\eta$ and $\omega$ fixed at one. At the largest possible coefficient $a=1/2$, the least additive constant is one. At the original coefficient $a=1$, (4) shows that the excess over the order can grow linearly in the order, with value $n/6$ for this family.

## 8   Formal scope and checks

The Lean development uses Mathlib's `SimpleGraph.adjMatrix` over the reals. The definition `eta` takes the dimension of the kernel. The theorem `rankNull` verifies the rank identity used by [1]. The definition `gamma` minimizes closed-neighborhood domination, and `cliqueNum` is the maximum clique size.

`Nullity.counterexample` refutes (1) on $G_3$. `Nullity.sharp` proves both directions of Theorem 2 with real parameters.

| Lean theorem | Conclusion | Section |
|---|---|---|
| `Family.domination` | Exact domination number | 2 |
| `Family.nullity` | Kernel dimension for $q\geq2$ | 3 |
| `rankBound` | Lemma 4 | 4 |
| `corrected` | Theorem 1 | 5–6 |
| `unbounded` | No constant repairs (1) | 7 |

Independent exact elimination and set cover computations checked $G_1$ through $G_8$ and 995 connected graphs of orders two through seven.

Searches through December 19, 2026 found no earlier resolution of Conjecture 1. We make no claim of a smallest counterexample. Priority remains uncertain.

### References

[1] M. Aouchiche and P. Hansen. On the nullity number of graphs. Electronic Journal of Graph Theory and Applications 5 (2017), 335–346. [DOI](https://doi.org/10.5614/ejgta.2017.5.2.14) · [Journal](https://ejgta.org/index.php/ejgta/article/view/202) · [Conjecture 1, p. 343](https://ejgta.org/index.php/ejgta/article/download/202/pdf_59#page=9).

[2] M. Aouchiche and P. Hansen. On the nullity number of graphs. Les Cahiers du GERAD, G–2016–126, December 2016. [Earlier statement of Conjecture 1](https://www.gerad.ca/fr/papers/G-2016-126.pdf#page=11).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. This optional computation requires the Python package `networkx`. The computation is separate from the [formal verification](../README.md).
