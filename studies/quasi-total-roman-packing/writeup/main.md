# A sharp packing bound for quasi-total Roman domination

*Technical note accompanying the Lean formalization.*

**Result.** We prove the lower bound conjectured by Cabrera Martínez, Hernández-Gómez and Sigarreta under the standard definition of a 2-packing. The argument produces a certificate for each labeling. The coefficient of the packing number is optimal even on connected graphs. A reversed sign in the printed definition leads to a different assertion, which we disprove on a family of trees.

Our result for isolate-free graphs can be written as

$$\gamma_{qtR}(G)\geq\gamma_t(G)+\gamma(G)-\rho(G).$$

## 1. Two readings of a packing condition

For vertices in a 2-packing the closed neighborhoods must be pairwise disjoint [2]. This is the convention used in the proof of Lemma 2 of [1]. The definition on page 2 of [1] instead requires each pair to have intersecting closed neighborhoods. The difference already matters on a path with one new leaf attached at each vertex.

**Example.** Attach one leaf to each vertex of a path on twelve vertices. A minimum labeling has weight 18. Ordinary domination, total domination and standard packing all give 12, while the printed packing condition gives 4. That reading would require weight at least 20.

## 2. Statement and definitions

All graphs are finite, simple and undirected, without isolated vertices. For a vertex $v$ let $N(v)$ be its neighbors and let $N[v]=N(v)\cup\{v\}$. A dominating set meets every closed neighborhood. A total dominating set meets every open neighborhood. Their minimum sizes are denoted by $\gamma$ and $\gamma_t$.

A quasi-total Roman dominating function assigns each vertex a value in $\{0,1,2\}$. Every zero has a neighbor of value two. Every two has a neighbor of positive value. A vertex of value one need not have a positive neighbor. Write $\gamma_{qtR}$ for the minimum sum of values.

Let $\rho$ be the maximum size of a 2-packing in the standard sense, and let $\rho_{\cap}$ denote the maximum under the intersecting condition on page 2 of [1].

**Theorem 1.** For every such graph,

$$\gamma+\gamma_t\leq\gamma_{qtR}+\rho.\qquad (1)$$

This proves the last conjecture of [1, Section 3] using the same convention as its Lemma 2. That lemma treats a common neighbor of two nonadjacent vertices as an obstruction to a packing. Also, Theorem 1 of [1] asserts $\rho\leq\gamma$, which holds by disjointness. It would fail under the printed condition even on a complete graph of order two.

We prove a local strengthening of (1). It accounts for the part of the graph where the packing term can actually be needed.

## 3. Covering a prescribed set twice

**Lemma 2.** Given any subset $S$ of vertices, there exist sets $A,B$ of vertices and a 2-packing $P\subseteq S$ such that $A$ meets every closed neighborhood of a vertex in $S$, $B$ meets every corresponding open neighborhood, and

$$|A|+|B|\leq |S|+|P|.\qquad (2)$$

The two covering sets may overlap and may use vertices outside $S$.

**Proof.** Use induction on the size of $S$. All three output sets are empty when $S$ is empty. If distinct $x,y\in S$ have a common neighbor $z$, first cover $S\setminus\{x,y\}$. Add $z$ to both covering sets, keeping the packing. The cost increases by at most two.

We can now assume that no two distinct vertices in $S$ share a neighbor anywhere in the graph. Every vertex in $S$ has at most one neighbor in $S$. Pick $x\in S$.

If $x$ has a neighbor $y$ in $S$, remove both, apply induction and put $x$ in the packing. This is allowed since $x$ has no remaining neighbor or common neighbor with any remaining vertex. Add $x$ to $A$ and both $x,y$ to $B$. The cost increases by at most three, exactly the increase allowed by (2).

If $x$ has no neighbor in $S$, remove only $x$. After recursion add $x$ to $P$ and $A$, and add any neighbor of $x$ to $B$. This costs at most two. The packing remains valid for the same reason. This completes the proof.

A direct implementation first scans vertices as possible common neighbors. At each vertex, pair off the remaining members of its open neighborhood and mark them removed. Members are only removed, so a vertex needs no second scan. After this pass the remaining induced graph consists of single edges and isolated vertices. With adjacency lists this takes time linear in the number of vertices and edges.

## 4. Where the packing lies

Fix an admissible labeling $f$, and write $D$ for its twos. Split its ones into the set $J$ of those adjacent to a two and the remaining set $S$. Thus

$$w(f)=2|D|+|J|+|S|.\qquad (3)$$

Apply Lemma 2 to $S$. Then $D\cup A$ dominates the graph. The twos cover themselves, all zeros and all of $J$, and $A$ covers $S$.

The set $D\cup J\cup B$ totally dominates the graph. Indeed every two has a positive neighbor, and such a neighbor belongs to $D$ or $J$. Every zero and every vertex in $J$ has a neighbor in $D$. The open cover $B$ takes care of $S$.

Adding these two cardinality bounds yields

$$\gamma+\gamma_t\leq 2|D|+|J|+|A|+|B|\leq w(f)+|P|.\qquad (4)$$

Taking any minimum labeling proves (1).

**Equality condition.** If (1) is an equality, every minimum labeling has a full maximum 2-packing among its ones with no neighboring two. Indeed (4) forces $|P|\geq\rho$ for the packing supplied by the lemma.

For example, if a labeling has every one adjacent to a two, then $P$ is empty and its weight alone is at least $\gamma+\gamma_t$. More generally the global packing number can be replaced in (4) by the largest packing supported inside $S$, still using distances in the original graph.

## 5. A formula for attaching leaves

Let $H$ have $n$ vertices and no isolates. Form $G$ by attaching one private leaf $v'$ to each vertex $v$. Then

$$\rho(G)=\gamma(G)=\gamma_t(G)=n,\quad\gamma_{qtR}(G)=n+\gamma_t(H).\qquad (5)$$

The leaves are a packing and the original vertices totally dominate $G$. Together with $\rho\leq\gamma\leq\gamma_t$ this proves the first part.

For a minimum total dominating set of $H$, label the original vertex and its leaf by $(2,0)$ at members of the set and $(0,1)$ elsewhere. Every original vertex has an original neighbor labeled two. This proves the upper bound in (5).

For the reverse bound fix any admissible labeling of $G$ and choose a neighbor $r(v)$ in $H$ for each $v$. Each pair $(v,v')$ contributes vertices to a set $U$ in $H$ by the following rule.

| Label of $v$ | Condition | Contribution |
|---|---|---|
| 0 | any | none |
| 1 | original neighbor labeled 2 | $v$ |
| 1 | otherwise | $r(v)$ |
| 2 | leaf labeled 0 | $v$ |
| 2 | otherwise | $v,r(v)$ |

A zero leaf requires its original vertex to carry two. Thus each pair contributes at most its weight minus one. A zero original vertex sees an original two, since its leaf cannot be a two. A one sees either an original two or its chosen neighbor in $U$. A two has its chosen neighbor in $U$ or a positive original neighbor which contributes itself. Hence $U$ totally dominates $H$ and $|U|\leq w(f)-n$, proving (5).

## 6. Unbounded failure of the printed condition

Take $H$ to be the path on $4m$ vertices numbered from 0, with $m\geq1$. Let $G_m$ be the graph obtained in Section 5. The vertices of $H$ numbered 1 or 2 modulo four totally dominate the path. No smaller set does so, since a vertex has at most two neighbors. Formula (5) gives

$$\gamma(G_m)=\gamma_t(G_m)=\rho(G_m)=4m,\qquad\gamma_{qtR}(G_m)=6m.\qquad (6)$$

We claim that $\rho_{\cap}(G_m)=4$. The closed neighborhood of an internal path vertex consists of four vertices whose closed neighborhoods all contain that vertex.

Conversely a family with pairwise intersecting closed neighborhoods contains at most one leaf, as the leaves form a standard packing. Its original vertices have indices differing by at most two. Indeed two edges through a common neighbor change the index by at most two. There can therefore be at most three original vertices in the family. This proves the claim.

The proposed inequality with the printed parameter now reads

$$8m\leq 6m+4.\qquad (7)$$

It fails for every $m\geq3$ by $2m-4$. The graphs are connected trees with maximum degree three. The error is unbounded even at bounded degree. The table compares the two predictions for the lower bound.

| $m$ | Standard bound | Printed bound |
|---|---|---|
| 2 | 8 | 12 |
| 3 | 12 | 20 |
| 4 | 16 | 28 |
| 5 | 20 | 36 |

## 7. Optimality and verification

Taking $H=K_n$ for $n\geq2$ gives connected examples with $\gamma_t(H)=2$. By (5) the ratio

$$\frac{\gamma(G)+\gamma_t(G)-\gamma_{qtR}(G)}{\rho(G)}=1-\frac{2}{n}$$

approaches one. No smaller coefficient of $\rho$ suffices in (1). The formal statement `tight` uses $n=2d+1$ to exclude each coefficient $(d-1)/d$ with positive integer $d$.

**Lean correspondence.** The development uses Mathlib’s `SimpleGraph`. The two parameters use the same predicate `meet` for intersection of closed neighborhoods. The predicates `Pack` and `Printed` require this intersection to be empty and nonempty, respectively. Theorem `Roman.standard` proves (1), `localBound` gives (4) and `coronaFormula` proves the weight formula in (5). Theorems `literalFailure` and `unbounded` establish the failure in (7).

A separate program verified (4) on 9,619,738 admissible labelings of 28,263 labeled graphs with two through six vertices and no isolates.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] A. Cabrera Martínez, J. C. Hernández-Gómez and J. M. Sigarreta. On the Quasi-Total Roman Domination Number of Graphs. Mathematics 9 (2021), 2823. [DOI](https://doi.org/10.3390/math9212823) · [Definitions, p. 2](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-02823/article_deploy/mathematics-09-02823.pdf#page=2) · [Conjecture, p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-02823/article_deploy/mathematics-09-02823.pdf#page=10).

[2] B. Brešar, S. Klavžar and D. F. Rall. Dominating direct products of graphs. [2-packing convention, manuscript p. 3](https://users.fmf.uni-lj.si/klavzar/preprints/dom_direct.pdf#page=3).
