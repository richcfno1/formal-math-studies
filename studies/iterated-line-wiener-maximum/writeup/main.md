# The complete graph maximizes every iterated line-graph Wiener ratio

> Technical note for the Lean formalization. The main statement is [`Ratio.exact_result`](../lean/Literal.lean). This study has not undergone journal peer review.

**Result.** Among connected simple graphs of order $n\geq3$, the complete graph uniquely maximizes the ratio of the Wiener index of the $k$-th iterated line graph to the original Wiener index, simultaneously for every $k\geq1$. This proves the maximum conjecture of Hriňáková, Knor and Škrekovski. The proof averages distances over permutations of the original labels. A pointwise inequality survives the line-graph operation because one may choose the same pair of endpoints for every term of the average. We formalize the theorem and its equality case in Lean 4.

## 1   The extremal question

For a finite connected simple graph $G$, let $d_G(x,y)$ be the minimum length of a walk joining $x$ and $y$. The Wiener index $W(G)$ is the sum of these distances over unordered pairs of distinct vertices. The line graph $L(G)$ has the edges of $G$ as vertices, two distinct edges being adjacent when they share an endpoint. Put $L^0(G)=G$ and $L^{j+1}(G)=L(L^j(G))$. A graph of order zero or one contributes an empty sum.

Hriňáková, Knor and Škrekovski [1] conjectured that the complete graph maximizes the ratio below for $k\geq2$ and sufficiently large $n$. This is the maximum assertion of their Conjecture 1.5, restated in [2, Conjecture 10.8]. The separate prediction about the minimum fails for $k=2$ [3]. The first-order maximum was already known [2, Theorem 10.6].

**Theorem 1.** For every connected simple graph $G$ on $n\geq3$ vertices and every integer $k\geq1$,

$$R_k(G)=\frac{W(L^k(G))}{W(G)}\leq\frac{W(L^k(K_n))}{W(K_n)}.\qquad (1)$$

Equality holds precisely when $G$ is complete.

Adding edges to a graph can shorten the distances between existing labels, while creating additional labels at every subsequent iteration. We compare distances after averaging over all relabelings, which gives a uniform bound that retains its form under iteration.

## 2   Distances between two edges

**Lemma 2.** If $e$ and $f$ are distinct edges of a connected graph $H$, then

$$d_{L(H)}(e,f)=1+\min_{x\in e,\,y\in f}d_H(x,y).\qquad (2)$$

**Proof.** Choose any endpoints $x\in e$ and $y\in f$. Start with $e$, list the edges of a shortest walk from $x$ to $y$, and append $f$. Removing consecutive duplicates leaves a walk in the line graph of length at most $d_H(x,y)+1$. This also shows that any two line-graph vertices are mutually reachable.

Conversely, take a shortest line-graph walk $e=e_0,\ldots,e_r=f$. For each $j=1,\ldots,r$ choose a vertex $u_j$ shared by $e_{j-1}$ and $e_j$. Consecutive chosen vertices either coincide or are adjacent in $H$, since they belong to the same edge. This gives a walk of length at most $r-1$ from $u_1\in e$ to $u_r\in f$. Both bounds include the case $r=1$.

**Example.** For two disjoint end edges of a four-vertex path, the closest endpoints are one step apart. The edge labels are two steps apart in the line graph.

## 3   Common labels

Suppose several connected graphs are subgraphs of $H$, possibly on different vertex sets. Their edge labels are two-element subsets of $V(H)$. At each iteration the labels of a smaller graph remain a subset of those of the larger graph, because having a common endpoint is preserved by inclusion.

For a subgraph $B$, extend its distance matrix to the ambient labels by setting an entry to zero if either label is absent from $B$. Denote this extension by $\delta_B$. Its sum over unordered pairs is still $W(B)$. An isolated vertex of $B$ continues to be a vertex at this stage. Only actual edges become vertices at the next stage.

## 4   An inequality preserved by iteration

Let $B_1,\ldots,B_s$ be subgraphs of $H$ with all their vertex pairs connected by walks. A graph without vertices is permitted. For each pair of labels use the arithmetic mean over these $s$ graphs, denoted by $\mathbb{E}$.

**Lemma 3.** Suppose that for some $a\geq1$ we have

$$\mathbb{E}\,\delta_B(x,y)\leq a\,d_H(x,y)\quad(x,y\in V(H)).\qquad (3)$$

For every pair of distinct edges $e,f$ of $H$ we then have

$$\mathbb{E}\,\delta_{L(B)}(e,f)\leq a\,d_{L(H)}(e,f)-(a-1).\qquad (4)$$

**Proof.** Choose $x\in e$ and $y\in f$ minimizing the distance in $H$. This choice depends only on $H,e,f$. In any one graph $B$ containing both edges, the first inequality in the proof of Lemma 2 gives

$$\delta_{L(B)}(e,f)\leq 1+\delta_B(x,y).$$

If either edge is missing, the left side is zero, so the same bound holds. Average and use (3). The result is at most $1+a\,d_H(x,y)$, equal to the right side of (4) by the minimizing choice of the endpoints.

Since diagonal distances are zero, (4) implies the analogue of (3) after one iteration. Applying the lemma successively shows that for every $k\geq1$ and distinct labels $u,v$ of $L^k(H)$,

$$\mathbb{E}\,\delta_{L^k(B)}(u,v)\leq a\,d_{L^k(H)}(u,v)-(a-1).\qquad (5)$$

At each step it suffices to retain the weak bound with factor $a$ from the previous step. The final step alone supplies the strict improvement when $a>1$. Equation (5) requires no symmetry of the iterated graphs.

## 5   Averaging over the original labels

Take $H=K_n$ on the vertex set of $G$. For every permutation $\pi$ of this set, form the graph $B_\pi$ by declaring $x$ and $y$ adjacent exactly when $\pi(x)$ and $\pi(y)$ are adjacent in $G$. Average uniformly over all permutations, keeping every copy with its multiplicity.

For fixed distinct $x,y$, the ordered pair $(\pi(x),\pi(y))$ is uniform on all distinct ordered pairs. Indeed, precomposing with a permutation carrying one prescribed ordered pair to another gives a bijection of the indexing set. Thus

$$\mathbb{E}\,\delta_{B_\pi}(x,y)=\frac{2W(G)}{n(n-1)}=\frac{W(G)}{W(K_n)}=a.\qquad (6)$$

Both original distances on the diagonal vanish. As $d_{K_n}(x,y)=1$ for $x\ne y$, formula (6) gives (3). Moreover $a\geq1$ and $a>1$ whenever $G$ has a missing edge, since the endpoints of a missing edge are at distance at least two.

A relabeling sends an edge to the unordered pair of images of its endpoints. Iterating this observation gives an isomorphism between $L^k(B_\pi)$ and $L^k(G)$ for every $\pi$. Consequently the sum of the left side of (5) over all unordered pairs equals $W(L^k(G))$.

Put $q=|V(L^k(K_n))|$. Summing (5) yields

$$W(L^k(G))\leq a W(L^k(K_n))-(a-1)\frac{q(q-1)}{2}.\qquad (7)$$

Every triangle gives a triangle of edge labels in the line graph. Starting with a triangle of $K_n$ therefore ensures $q\geq3$ at every iteration. If $G$ is incomplete the last term of (7) is strictly negative. Dividing by $W(G)>0$ and substituting (6) proves (1) with strict inequality. A complete graph has equality by isomorphism, finishing the proof.

## 6   A small example

Take $G=P_4$. Its six unordered distances are $1,1,1,2,2,3$, so $a=10/6$. The table compares the two families using their actual vertex sets. The accompanying script [`example.py`](../scripts/example.py) constructs the graphs and checks (5) for every pair at each displayed positive order using all 24 permutations.

| $k$ | $q$ | $W(L^k(K_4))$ | $W(L^k(P_4))$ | $R_k(K_4)$ | $R_k(P_4)$ |
| --- | --- | --- | --- | --- | --- |
| 0 | 4 | 6 | 10 | 1 | 1 |
| 1 | 6 | 18 | 4 | 3 | $2/5$ |
| 2 | 12 | 96 | 1 | 16 | $1/10$ |
| 3 | 36 | 1122 | 0 | 187 | 0 |

For $k=1$ the six vertices of $L(K_4)$ have twelve adjacent and three disjoint pairs, giving $12+2\cdot3=18$. For $k=3$, the path side has only one vertex left. This illustrates why absent labels and diagonal entries must make zero contribution.

## 7   Formal verification

The Lean 4 proof works with sums over a finite family in place of means. `Ratio.Bound.next` gives (4) after clearing the averaging denominator. The proof carries the strict inequality through the last iteration. `Ratio.mass_twice` identifies the ordered sum with twice the sum over unordered pairs for any injective labeling.

`Ratio.exact_result` states the bound and equality case with literal unordered sums and rational division. `Ratio.maximum_conjecture` gives the original eventual statement with a common cutoff of three.

### References

[1] K. Hriňáková, M. Knor and R. Škrekovski. [On a conjecture about the ratio of Wiener index in iterated line graphs](https://doi.org/10.26493/2590-9770.1257.dda). Art of Discrete and Applied Mathematics 1 (2018), #P1.09.

[2] M. Knor, R. Škrekovski and A. Tepeh. [Selected topics on Wiener index](https://doi.org/10.26493/1855-3974.3077.63a). Ars Mathematica Contemporanea 24 (2024), #P4.07. [Section 10, p. 24](https://dirros.openscience.si/Dokument.php?id=29457&lang=slv#page=24).

[3] M. Ghebleh and A. Kanso. [On the second-order Wiener ratios of iterated line graphs](https://doi.org/10.1007/s40314-025-03094-1). Computational and Applied Mathematics 44 (2025), 133. [Preprint](https://arxiv.org/abs/2401.12370).
