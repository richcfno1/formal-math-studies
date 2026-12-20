# The triplet Sombor maximum for triangle-free graphs

*Technical note accompanying the Lean formalization.*

**Result.** We prove Conjecture 2 of Ding, Zuo and Jahanbani [1]. Among all triangle-free graphs of order $n\geq4$, the balanced complete bipartite graph uniquely maximizes the triplet Sombor index up to isomorphism. The conclusion holds even if disconnected graphs are admitted.

Our main inequality bounds the index in terms of an upper bound $s$ on the degree sum across each edge. We characterize equality for all integers $s\geq4$ and give a stronger bound for nonbipartite graphs.

In a triangle-free graph every connected triple has a unique center. Counting by centers lets us distribute the weight of each triple over edges. The two different types of centers in an odd-order maximizer explain the two radicals in the formula below.

**Example.** In $K_{3,4}$ there are eighteen triples centered at degree four and twelve centered at degree three. The index is $18\sqrt{34}+12\sqrt{41}$.

## 1. A degree sum bound

In a finite simple graph $G$, let $d_v$ denote the degree of $v$ in $G$. Sum over three-element sets $X$ for which the induced subgraph $G[X]$ is connected. The triplet Sombor index [1, 2] is

$$\mathrm{TSO}(G)=\sum_X\sqrt{\sum_{v\in X}d_v^2}.\qquad (1)$$

For positive real numbers $x,y$, put

$$A(x,y)=\sqrt{x^2+2y^2},$$

$$B(x,y)=xy\left((x-1)A(x,y)+(y-1)A(y,x)\right).\qquad (2)$$

For positive integers $x,y$, $B(x,y)=2\,\mathrm{TSO}(K_{x,y})$. Indeed, $y$ vertices have degree $x$, each with $\binom{x}{2}$ pairs of neighbors of degree $y$. This places the radicals as in [1, Proposition 3(iii)], correcting [2, Example 1(v)].

For an integer $s\geq4$, write $a=\lfloor s/2\rfloor$, $b=s-a$ and $c_s=B(a,b)/s$.

**Theorem 1.** Suppose $G$ is triangle-free with $q$ nonisolated vertices. If $d_u+d_v\leq s$ on every edge, then

$$2\,\mathrm{TSO}(G)\leq q\,c_s.\qquad (3)$$

Equality holds precisely when the two degrees on every edge are $a,b$ in some order.

The condition on the degree sum is automatic for $s=n$, since the neighborhoods of adjacent vertices are disjoint. In Section 5 we identify the unique graph attaining the resulting bound.

## 2. Comparing the two radicals

**Lemma 2.** For real $x,y\geq1$ of fixed sum $s\geq4$, the quantity $B(x,y)$ is strictly increasing in $p=xy$.

Write $A=A(x,y)$, $D=A(y,x)$ and $S=A+D$. Introduce

$$r=x^2+y^2=s^2-2p,\quad t=\frac{p}{r},\quad Z(t)=3+2\sqrt{2+t^2}.$$

We have $0<t\leq1/2$. Since $A^2+D^2=3r$ and $A^2D^2=2r^2+p^2$, it follows that $S^2=rZ(t)$. Also $(A-D)S=-s(x-y)$. Combining these identities yields

$$2B(x,y)=pS\left(s-2-s\frac{1-2t}{Z(t)}\right).\qquad (4)$$

Indeed, twice the sum in parentheses in (2) is $(s-2)S+(x-y)(A-D)$, and $(x-y)^2/S^2=(1-2t)/Z(t)$.

As $p$ increases, $r$ decreases and $t$ increases. Thus $Z(t)$ increases, while $(1-2t)/Z(t)$ decreases. The bracket in (4) is positive by (2), since the two parts cannot both be one.

It remains to compare $(pS)^2=p^2rZ(t)$. For $p<p'\leq s^2/4$, let $r'=s^2-2p'\geq2p'$. Then

$$(p')^2r'-p^2r=(p'-p)\left((p'+p)r'-2p^2\right)>0.$$

Hence both factors in (4) are positive and increasing, proving Lemma 2. In particular the maximizing integer split is uniquely $\{a,b\}$, since $4xy=s^2-(x-y)^2$.

## 3. An inequality for one edge

Fix the integer $s\geq4$ and set $g_s(x)=(x-1)A(x,s-x)$ for $1\leq x\leq s-1$.

**Lemma 3.** For positive integers $x,y$ with $x+y\leq s$,

$$g_s(x)+g_s(y)\leq c_s\left(\frac{1}{x}+\frac{1}{y}\right).\qquad (5)$$

Equality holds exactly at the balanced split of $s$.

When $x+y=s$, multiplying (5) by $xy$ gives $B(x,y)\leq B(a,b)$, so Lemma 2 applies. For smaller sums we first show that $g_s$ is nondecreasing.

Put $F(x)=x^2+2(s-x)^2$. For $1\leq u<v\leq s-1$ we have

$$\frac{g_s(v)^2-g_s(u)^2}{v-u}=(u+v-2)F(v)-(u-1)^2(4s-3u-3v).$$

Completing squares gives $F(v)\geq2s^2/3$. Moreover, with $w=u-1\geq0$,

$$w(4s-3u-3v)\leq w(4s-6w)\leq2s^2/3.$$

Thus the displayed difference quotient is positive, as $u+v-2>u-1$. Both values of $g_s$ are nonnegative, proving monotonicity.

If $x+y<s$, replace $y$ by $s-x$. This increases the left side of (5) and strictly decreases the right side, since $c_s>0$. Applying the full-sum case proves a strict inequality at the original pair. This proves Lemma 3.

## 4. From triples to edges

We prove Theorem 1. Each connected triple in a triangle-free graph induces a path with two edges. Its middle vertex $v$ and the unordered pair of endpoints determine it uniquely. Conversely, any two distinct neighbors of $v$ form such a triple with $v$.

For a fixed center of degree $x$, its neighbors have degree at most $s-x$. Thus each of the $\binom{x}{2}$ triples at that center has weight at most $A(x,s-x)$. Summing and doubling gives

$$2\,\mathrm{TSO}(G)\leq\sum_{v:d_v>0}d_v g_s(d_v).$$

Each vertex occurs once for each incident edge. Rewriting the sum and applying Lemma 3 yields

$$\sum_{uv\in E(G)}\left(g_s(d_u)+g_s(d_v)\right)\leq c_s\sum_{uv\in E(G)}\left(\frac{1}{d_u}+\frac{1}{d_v}\right)=q\,c_s.$$

Every nonisolated vertex contributes exactly one to the sum of reciprocals. An isolated vertex occurs in no edge and contributes nothing.

If (3) is an equality then every edge must attain equality in (5), since the differences are nonnegative. Its two degrees are therefore $a,b$. Conversely this condition implies that every neighbor of a vertex of positive degree $x$ has degree exactly $s-x$. All the triple estimates and all the edge estimates are then exact.

This characterization includes the empty edge set. For even $s$ it also includes every triangle-free graph in which all positive degrees equal $s/2$. In particular the five-cycle attains (3) with $s=4$.

## 5. The extremal graph

**Theorem 4.** For every triangle-free graph $G$ on $n\geq4$ vertices,

$$\mathrm{TSO}(G)\leq\mathrm{TSO}(K_{\lfloor n/2\rfloor,\lceil n/2\rceil}),$$

with equality precisely for the indicated graph up to isomorphism.

Take $s=n$ in Theorem 1. As $q\leq n$, the bound on twice the index is $nc_n=B(a,b)$, attained by $K_{a,b}$. This graph is connected, proving the conjecture in its original class.

An equality graph has an edge $uv$, since the maximum is positive. Its open neighborhoods $N(u),N(v)$ are disjoint independent sets with sizes $a,b$ in some order. They cover all $n$ vertices. For any $w\in N(v)$ the neighborhood $N(w)$ lies inside $N(u)$. Equality on $vw$ gives $d_w=n-d_v=d_u$, so $N(w)=N(u)$. This forces every cross edge and proves uniqueness.

**Corollary 5.** For nonbipartite triangle-free graphs of order $n\geq5$ we have

$$2\,\mathrm{TSO}(G)\leq n c_{n-1}< n c_n.$$

Indeed, any edge of degree sum $n$ gives a partition into independent sets as above. Thus $s=n-1$ is valid. To see $c_s<c_{s+1}$, take a balanced split $a,b$ of $s$. For both parts, $g_{s+1}$ is at least $g_s$. Applying (5) with parameter $s+1$ gives strict inequality there, whereas the parameter $s$ gives equality. Divide by $1/a+1/b$.

## 6. Independent computation

Ding, Zuo and Jahanbani [1] reported a search through order ten and complete bipartite comparisons through order 120. We independently generated all triangle-free graphs up to order eleven, allowing disconnected examples.

Starting with the empty graph, add a vertex whose neighbors form an independent set. Require that the new vertex has minimum degree after insertion. Every graph in the desired class can be obtained this way by deleting a minimum-degree vertex and applying induction.

To identify repeated graphs, refine an ordered partition initially given by degree. Separate vertices according to the number of neighbors in each cell. When refinement stops, single out a vertex of a remaining cell and recurse over the choices, taking the least adjacency representation. Vertices with identical open neighborhoods can be interchanged.

| Order | Classes | Unique optimizer |
|---|---|---|
| $8$ | 410 | $K_{4,4}$ |
| $9$ | 1,897 | $K_{4,5}$ |
| $10$ | 12,172 | $K_{5,5}$ |
| $11$ | 105,071 | $K_{5,6}$ |

Class counts agree with [3]. The program tests all three-element sets directly, counting the edges inside each. For each integer radicand $d$, the integer square root of $10^{28}d$ gives a lower endpoint after division by $10^{14}$. Adding $10^{-14}$ gives an upper endpoint. These intervals strictly separate the optimum from all other scores.

We also checked all complete bipartite splits through order 1,024. These computations serve as independent checks on the formulas.

## 7. Formal verification

`Triple.triples` filters the three-element subsets by connectivity of the induced graph. `Triple.mass` uses degrees in the ambient graph. `Triple.wedges` proves the bijection in Section 4. The triangle-free assumption enters the uniqueness step.

| Lean theorem | Result | Section |
|---|---|---|
| `rawStrict` | Strict balance comparison | 2 |
| `equality` | Equality in (5) | 3 |
| `refined` | Sharp bound (3) | 4 |
| `result` | Isomorphism at equality | 5 |
| `nonBipartite` | Corollary 5 | 5 |

`Triple.answer` proves Conjecture 2. `Triple.result` compares directly with Mathlib’s complete bipartite graph [4]. All radical inequalities use exact real arithmetic. The separate script [`example.py`](../scripts/example.py) performs the computations in Section 6.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] X. Ding, X. Zuo and A. Jahanbani. On the Triplet Sombor Index: Corrections and Extremal Results. MATCH Commun. Math. Comput. Chem. 98 (2027), 457–476. Online Nov. 26, 2026. [DOI](https://doi.org/10.46793/match.98-1.46726) · [Conjecture 2](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=19).

[2] M. A. Sultan, F. Shaveisi and B. Edalatzadeh. Triplet Sombor Index of Graphs. MATCH Commun. Math. Comput. Chem. 97 (2027), 1263–1280. [DOI](https://doi.org/10.46793/match.97-3.18026).

[3] OEIS Foundation. Number of triangle-free graphs on n vertices. [A006785](https://oeis.org/A006785).

[4] The Mathlib Community. SimpleGraph, Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Basic.lean).
