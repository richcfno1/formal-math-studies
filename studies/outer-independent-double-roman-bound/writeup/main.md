# A sharp bound for outer-independent double Roman domination

*Technical note accompanying the Lean formalization.*

**Result.** We establish Conjecture 3.3 of Nazari-Moghaddam, Chellali and Sheikholeslami [1] for every connected cactus of order at least three. We obtain a stronger bound for all connected graphs of these orders, characterize the two small exceptions and construct examples attaining equality for every positive cycle count.

**Theorem 1.** Let $G$ be a connected simple graph on $n\geq3$ vertices with $m$ edges. Let $\gamma$ be its outer-independent double Roman domination number. Write $r=m-n+1$ for its cycle rank and $k$ for the number of simple cycles. Then

$$4\gamma\leq 5n+2r\leq5n+2k.\qquad (1)$$

|Per triangle | Distinguished vertex | Other vertices |
|---|---|---|
| Labels | 3 | 0, 3 |
| Corresponding leaf labels | 0 | 2, 0 |

**Example.** Join the distinguished vertices of two triangles by a bridge and add one leaf at each triangle vertex. Each part contributes eight, giving minimum weight 16 on twelve vertices.

## 1. Definitions and the source statement

An outer-independent double Roman dominating function [2] assigns each vertex a number from $\{0,1,2,3\}$. A vertex labeled zero needs a neighbor labeled three or two distinct neighbors labeled two. A vertex labeled one needs a neighbor labeled two or three. Vertices labeled zero must form an independent set.

The weight of a function is the sum of its labels. We minimize this weight over all valid functions. A feasible function always exists, for instance the constant two.

The tree bound $\gamma\leq5n/4$ for $n\geq3$ and its equality cases were studied in [2, 3]. For connected unicyclic and bicyclic graphs, the authors of [1] proved the bounds $(5n+2)/4$ and $(5n+4)/4$ respectively.

A cactus is a graph in which an edge belongs to at most one simple cycle. Conjecture 3.3 of [1, p. 70] proposes

$$\gamma\leq\frac{5n+2k}{4}$$

for every connected cactus with $k$ cycles. Section 1 of [1] allows trees as cacti. The conjecture itself does not specify a minimum order.

Our proof works for every connected graph from order three onward. On one and two vertices the displayed claim fails. Thus we also determine the exact domain of validity of the published assertion. The proof uses two labelings obtained from a partially proper two-coloring.

## 2. A weighted vertex cover

The following lemma pays for repairing edges whose endpoints might receive the same color.

**Lemma 2.** Let $F$ be the edge set of a simple graph on a finite set $A$, with vertex prices $p_x$ in $\{1,2\}$. There is a vertex cover $R$ satisfying

$$2\sum_{x\in R}p_x\leq2|F|+\sum_{x\in A}(p_x-1).\qquad (2)$$

**Proof.** Induct on the number of edges. When there are none, use the empty set.

If two edges meet at $x$, remove those two edges and apply induction on the same vertex set. Add $x$ to the resulting cover. The left side increases by at most four, which the two removed edges supply.

Otherwise $F$ is a matching. Take an edge $xy$ with $p_x\leq p_y$ and delete both endpoints along with that edge. Apply induction and add $x$ to the cover. The allowance for this step is

$$2+(p_x-1)+(p_y-1)=p_x+p_y\geq2p_x.$$

This proves (2). In particular the argument needs no bound on the maximum degree or on the incidences among the edges to be covered.

We will use price two only for nonleaf vertices that have no leaf neighbors. These vertices supply the extra unit on the right of (2) and will have a corresponding saving in the sum of the two labelings.

## 3. Grouping leaves with their neighbors

Partition $V(G)$ by assigning each leaf to its unique neighbor and each nonleaf to itself. Call the receiving vertex the center of a group. Two adjacent leaves would form a component of order two. Connectivity and $n\geq3$ ensure that every leaf is assigned to a nonleaf.

Write $q_x$ for the size of the group received by $x$. Thus $q_x=0$ at a leaf, $q_x=1$ at a nonleaf without leaf neighbors, and $q_x\geq2$ at a support vertex. Set $p_x=2$ if $q_x=1$ and $p_x=1$ otherwise.

Take any spanning subgraph $H$ admitting a proper two-coloring $c$ with colors 0 and 1. Use Lemma 2 on $F=E(G)\setminus E(H)$ with $A=V(G)$. Every edge of $G$ whose endpoints both avoid $R$ has different colors at its ends.

For each $i=0,1$ select the group centers $x$ having $c(x)=i$, $x\notin R$ and $q_x\leq2$. Assign labels as follows.

| Center | Label of center | Label of each leaf |
|---|---|---|
| Selected | $0$ | $2$ |
| Unselected, $q_x=1$ | $2$ | — |
| Unselected, $q_x\geq2$ | $3$ | $0$ |

The selected centers are independent. Every neighbor of a selected center therefore has label two or three. As the center has degree at least two, this gives the required defense. Every zero leaf has a neighbor labeled three. No vertex receives label one, and no two zeros are adjacent.

## 4. The combined weight of the two labelings

Let $w_i(x)$ denote the weight of the whole group at $x$ in labeling $i$, taking zero for the empty group. Let $b_x$ equal one for $x\in R$ and zero otherwise.

**Lemma 3.** Every vertex satisfies

$$2(w_0(x)+w_1(x))+p_x-1\leq5q_x+2p_x b_x.\qquad (3)$$

**Proof.** When $q_x=0$ the left side vanishes. If $q_x=1$, a center outside $R$ is selected once. Its two weights sum to two. A center in $R$ has two weights of two. As $p_x=2$, these cases give equality in (3).

If $q_x=2$, selection gives total weight two on the pair and nonselection gives three. The two labelings together cost five outside $R$ and six in $R$. Again (3) holds with equality, now with $p_x=1$.

Finally for $q_x\geq3$, both weights are three. The left side is twelve and the right side is at least fifteen.

**Theorem 4.** For any spanning bipartite subgraph $H$,

$$4\gamma\leq5n+2|E(G)\setminus E(H)|.\qquad (4)$$

Indeed, each of our two valid labelings has weight at least $\gamma$. Sum (3) over $x$. The group sizes sum to $n$, giving

$$4\gamma+\sum_x(p_x-1)\leq5n+2\sum_{x\in R}p_x.$$

Applying (2) cancels the sum of $p_x-1$ and proves (4).

## 5. Cycle counts and the exceptional orders

For a connected graph we may take a spanning tree $H$ in Theorem 4. Its two-coloring is proper and the number of edges outside it is

$$m-(n-1)=r.$$

Each such edge $uv$ together with the unique path in $H$ from $v$ to $u$ forms a simple cycle. The only edge of this cycle outside the tree is $uv$. Different edges therefore yield different cycles, proving $r\leq k$. This completes the proof of Theorem 1.

The argument exhibits a stronger estimate if fewer edges need be discarded to make the graph bipartite. In particular every connected bipartite graph with at least three vertices satisfies $4\gamma\leq5n$ by taking $H=G$ in (4).

**Corollary 5.** For any connected graph, and hence for any connected cactus, the inequality $4\gamma\leq5n+2k$ holds exactly when $n\geq3$.

**Proof.** It remains to examine the two excluded orders. Neither graph has a cycle. A single isolated vertex has no possible defender, so its minimum label is two. This gives $4\gamma=8>5$.

On a single edge, assigning three to one endpoint and zero to the other gives weight three. Label zero at either endpoint forces three at its neighbor. If both labels are positive, at least one must be at least two. Hence the minimum weight is three and $4\gamma=12>10$. This proves the corollary.

## 6. Equality at every positive cycle count

**Theorem 6.** For each $k\geq1$ there is a connected cactus with $n=6k$ and $\gamma=8k$ for which both inequalities in (1) are equalities.

**Construction.** Take $k$ disjoint triangles. Choose a distinguished vertex in each, joining the distinguished vertex of the first triangle to the distinguished vertex of each other triangle. Give every triangle vertex one new leaf.

Every edge between triangles is a bridge, since its deletion separates a whole triangle with its leaves. The pendant edges are bridges as well. Thus the only possible cycles are the original triangles. They are pairwise edge-disjoint. The graph has $7k-1$ edges and cycle rank $k$.

**Lower bound.** Group each triangle vertex $x$ with its leaf $y$. If $f(y)=0$, its neighbor must receive three. If $f(y)=1$, its neighbor must receive at least two. Otherwise the leaf already contributes at least two. Consequently

$$f(x)+f(y)\geq2,\qquad f(x)>0\ \Longrightarrow\ f(x)+f(y)\geq3.$$

At most one vertex of a triangle can have label zero. Its three groups therefore contribute at least $2+3+3=8$. Summation gives $\gamma\geq8k$, and (1) gives the reverse bound.

An explicit minimum labeling assigns zero to one nondistinguished vertex of each triangle and two to its leaf. Assign three to all remaining triangle vertices and zero to their leaves. This is the pattern in the opening example.

## 7. Formalization and verification

The predicate `OIDR` permits all four labels and includes the condition on vertices labeled one. The minimum `gamma` uses a feasible witness and the least natural weight. The finite set `cycles` contains edge sets of simple closed walks. This counts a cycle once, regardless of its starting vertex or direction.

`Roman.cactusResult` gives the exact order condition. `Roman.Family.sharp` verifies the construction for every number of triangles of the form $j+1$, including one.

| Lean theorem | Conclusion | Section |
|---|---|---|
| `cover` | Weighted vertex cover | 2 |
| `Plan.valid` | Validity of both labelings | 3 |
| `byColor` | Bipartite bound (4) | 4 |
| `allConnected` | Cycle rank bound | 5 |
| `classification` | Corollary 5 | 5 |

Independent minimization on all 996 nonempty connected graphs through order seven, up to isomorphism, found just the two stated exceptions.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses NetworkX. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] S. Nazari-Moghaddam, M. Chellali and S. M. Sheikholeslami. Outer independent double Roman domination in unicyclic and bicyclic graphs. Ars Combinatoria 162 (2025), 51–70. [DOI](https://doi.org/10.61091/ars162-05) · [Conjecture 3.3, p. 70](https://combinatorialpress.com/article/ars/Volume%20162/outer-independent-double-roman-domination-in-unicyclic-and-bicyclic-graphs.pdf#page=20).

[2] H. Abdollahzadeh Ahangar, M. Chellali and S. M. Sheikholeslami. Outer independent double Roman domination. Applied Mathematics and Computation 364 (2020), 124617. [DOI](https://doi.org/10.1016/j.amc.2019.124617).

[3] Y. Rao, S. Kosari, S. M. Sheikholeslami, M. Chellali and M. Kheibari. On the Outer-Independent Double Roman Domination of Graphs. Frontiers in Applied Mathematics and Statistics 6 (2020), 559132. [DOI](https://doi.org/10.3389/fams.2020.559132).
