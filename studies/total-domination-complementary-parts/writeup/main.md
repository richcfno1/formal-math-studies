# Total domination across complementary parts

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

**Summary.** Two graphs on the same vertices are complementary inside each of $k$ parts. Assuming neither graph has isolated vertices, we prove that the sum of total domination numbers is at most $n+2k$. The inequality permits arbitrary edges across parts. If both graphs retain the same cross edges, we classify equality. The degree-class case gives Chen’s conjecture, previously proved in [2].

## 1   Local covers

A set $D$ totally dominates a target set $S$ in $G$ if each vertex of $S$ has a neighbor in $D$, even when the vertex belongs to $D$. Let $c_G(S)$ be the least size of such a set, allowing all vertices as candidates. Then $\gamma_t(G)=c_G(V)$. Covering each target separately gives $c_G(S)\leq |S|$.

**Theorem.** Let $G,H$ have the same vertex set of order $n$, with no isolated vertices in either graph. Suppose the induced graphs on each part of a partition into $k$ nonempty parts are complementary. Then

$$\gamma_t(G)+\gamma_t(H)\leq n+2k.\qquad (1)$$

If the cross edges coincide, equality holds exactly when there are no cross edges and on each part one of the two induced graphs is a perfect matching.

Fix a part $S$. We show $c_G(S)+c_H(S)\leq |S|+2$. For $|S|\leq1$ the inequality is strict. If one induced graph has a universal vertex, that vertex together with any other vertex covers the part. The other graph costs at most $|S|$.

## 2   Pairs with common center

Otherwise choose $x\in S$ and neighbors $y,z\in S$ in $G,H$ respectively. Start with $\{x,y\}$ in $G$ and $\{x,z\}$ in $H$. Every target is covered in at least one graph. Let $I$ contain the targets already covered in both. Adding one neighbor per remaining obligation costs at most

$$c_G(S)+c_H(S)\leq4+|S|-|I|.$$

The center $x$ lies in $I$. The edge $yz$ lies in one graph, putting either $y$ or $z$ in $I$ as well. This proves the local inequality. Summing and taking unions of covers gives (1).

**Local equality.** Suppose the local sum attains $|S|+2$. Call a graph sparse on $S$ if its induced maximum degree is at most one. A local cost $|S|$ implies sparsity, since a common neighbor of two targets would save one vertex. Thus the universal-vertex case gives a sparse graph.

Assume neither graph has a universal vertex. If $G$ is not sparse, choose $x$ with at least two neighbors in $G[S]$. Let $A,B$ be its neighborhoods in $G[S],H[S]$. Every $y\in A$ must be adjacent in $G$ to every $z\in B$. Otherwise take $y'\in A$ distinct from $y$ and use $y',z$ as the two partners of $x$. Then $x,y\in I$, and the edge $y'z$ adds $y'$ or $z$, a contradiction.

Consequently every vertex of $B$ is covered twice in the original construction. Hence $B$ is a singleton. Every vertex now has at least two neighbors in $G[S]$, so the argument at every center proves sparsity of $H$.

## 3   Excluding cross edges

In a tight part orient the two graphs as sparse and dense. The sparse side costs $|S|$ and the dense side costs two. Indeed, in the preceding non-universal case the complement of a sparse graph has a neighbor for each vertex, and any adjacent pair covers the part. In the universal case use the side containing the universal vertex as the dense side. Every vertex on that side has a neighbor and lies in such a pair.

At equality in (1) all parts are tight. For any two parts the costs in each graph must add on their union, since a saving there lowers the global total. In particular, optimal covers of distinct parts in the same graph cannot intersect.

Let a common cross edge $xy$ join parts $S,T$. Orient so that $G$ is sparse on $S$. A minimum cover of $S$ in $G$ can include $y$, by covering $x$ with $y$ and covering the other targets individually. Hence $G$ must be sparse on $T$ as well. Vertex $x$ has no neighbor inside $S$ in $G$, since otherwise $x$ could occur in minimum covers of both parts. The same applies to $y$ inside $T$. In $H$ the pair $x,y$ then covers both parts, saving two vertices.

Thus there are no cross edges. The sparse induced graph has no isolates and is a perfect matching. Conversely, in this situation each sparse side forces all its vertices into a total dominating set. The dense side requires exactly two. Costs add across parts, proving equality.

## 4   Application and verification

Take the partition by degree in $G$. Define $H=G_\delta$ by complementing edges inside degree classes and retaining adjacency across classes. The theorem proves the inequality in Chen’s Conjecture 4 [1, Section 6.2], assuming both graphs have no isolated vertices. This conjecture already has a public Lean solution [2]. Here the argument allows arbitrary complementary parts and supplies an equality criterion.

**Formalization.** The graph structure in `Total.lean` imposes symmetry and excludes loops. `Graph.cost` uses a minimum over covers by vertices anywhere in the graph. Its minimizer lemma is proved under the no-isolates hypothesis. Inside a class the induced graphs may have isolates.

In the `DeltaTotal` namespace, `Partners.bound` proves (1), `Partners.no_shared` excludes any shared edge at equality and `Partners.equality` gives the classification with identical cross edges. The degree-class statements are `DeltaTotal.chen` and `DeltaTotal.equality`.

### References

[1] P. Chen. Refined Nordhaus–Gaddum-Type Bounds for Roman and Total Domination on δ-Complement Graphs. Mathematics 14 (2026), 1797. [DOI](https://doi.org/10.3390/math14111797) · [Journal text](https://www.mdpi.com/2227-7390/14/11/1797).

[2] J. Nistal. Chen’s total-domination conjecture for the delta complement, November 27, 2026. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000025&version=1) · [Lean proof](https://github.com/n1stal/conjecture-lab/blob/519eaf69d1aa38f53663759817c66aee8f105698/results/delta-complement-total-domination/Palomar/ChenTotalDomination/Solution.lean).
