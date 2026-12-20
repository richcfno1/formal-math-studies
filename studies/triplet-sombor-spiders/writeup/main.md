# The second triplet Sombor value and a prescribed vertex degree

**Overview.** Among connected graphs of order $n\geq 6$, the unique minimizer of the triplet Sombor index after exclusion of the path is the spider with legs $1,1,n-3$. More generally, requiring a vertex of degree $D$ forces a sharp lower bound with a unique extremizer whenever $3\leq D\leq n-3$. This proves both parts of Conjecture 3 of Ding, Zuo and Jahanbani [1]. Our estimate separates two causes of strictness in a tree, branching away from the chosen vertex and the presence of more than one nontrivial branch there.

## 1   Two spiders with the same degree sequence

Compare two spiders with leg lengths $(1,1,1,5)$ and $(1,1,2,4)$. Their centers both have degree four. The numbers $q$ of nonleaf neighbors at the center are one and two, respectively.

Both trees have nine vertices. The first has only one long leg. Moving its last edge to a short leg produces the second tree and increases the index by

$$2(\sqrt{21}-\sqrt{18})+\sqrt{24}-\sqrt{12}.$$

The different costs arise from how degrees occur together in connected triples. We quantify that effect while allowing the rest of the tree to branch arbitrarily.

## 2   The extremal graphs

All graphs are finite, simple and undirected. For a graph $G$, let $d_x$ denote the degree of $x$ in $G$. We use the triplet Sombor index of [1, 2],

$$I(G)=\sum_{S}\sqrt{\sum_{x\in S}d_x^2},\qquad |S|=3,\quad G[S]\ \mathrm{connected}. \qquad (1)$$

Every qualifying subset occurs once. In a tree the induced graph on such a subset is a path with a unique center. Thus we can sum over vertices $x$ and unordered pairs of their neighbors. This also works for any triangle-free graph.

For $3\leq D\leq n-3$, form $F_{n,D}$ from a path of length $n-D$ by attaching $D-1$ new leaves to one endpoint. Put $F_n=F_{n,3}$ and define

$$C_D=\binom{D-1}{2}\sqrt{D^2+2}+(D-1)\sqrt{D^2+5},$$

$$M(n,D)=C_D+\sqrt{D^2+8}+3+(n-D-3)\sqrt{12}. \qquad (2)$$

The center contributes $C_D$. Along the long leg, the first and last internal vertices contribute $\sqrt{D^2+8}$ and $3$. Each remaining internal vertex contributes $\sqrt{12}$. This proves $I(F_{n,D})=M(n,D)$, including the shortest permitted long leg of length three.

**Theorem 1.** Let $G$ be connected of order $n\geq6$. If $G$ has a vertex of degree $D$ in the stated range, then $I(G)\geq M(n,D)$, with equality precisely for $G\cong F_{n,D}$.

**Theorem 2.** Among all such connected graphs of order $n$ without any degree restriction, the first two distinct values occur uniquely at $P_n$ and $F_n$, in that order.

Restricting Theorem 2 to trees and taking $D$ to be the maximum degree in Theorem 1 yields Conjecture 3 of [1, p. 476]. The fixed-degree equality statement strengthens the conjecture.

## 3   Stability for a rooted tree

Choose a root $o$ of degree $D\geq3$ in a tree $T$ of order $n$. Suppose $D+2\leq n$. Write $q$ for the number of neighbors of $o$ of degree at least two. Some vertex lies beyond the first level, so $q\geq1$. Define

$$E=\sum_{x\ne o}\max(d_x-2,0),\qquad b=\sqrt{12},\qquad p=b-3,$$

$$h=\sqrt{D^2+8}-b,\qquad g=h-p.$$

**Lemma 3.** With (2) interpreted as an algebraic expression even when $D=n-2$, one has

$$I(T)\ \geq\ M(n,D)+(q-1)g+2E. \qquad (3)$$

In particular $g>0.18$. To check the constants, $3.46<b<3.47$ and $\sqrt{17}>4.12$. Also

$$\sqrt{D^2+8}-\sqrt{D^2+5}=\frac{3}{\sqrt{D^2+8}+\sqrt{D^2+5}}<p,$$

since the denominator exceeds seven and $p>0.46$. These estimates follow by squaring positive quantities.

**Beginning of the proof.** Write $W_x$ for the sum of terms centered at $x$. Choose one nonleaf neighbor of $o$. For pairs containing this neighbor, a contribution is at least $\sqrt{D^2+5}$. Every other pair gives at least $\sqrt{D^2+2}$. Hence $W_o\geq C_D$.

For $x\ne o$, let $K_x$ be its children, $k_x=|K_x|=d_x-1$, $a_x$ the indicator of $d_x\geq2$ and $e_x=\max(k_x-1,0)$. Then $k_x=a_x+e_x$. Put $h_x=h$ if $x$ is adjacent to the root and $h_x=0$ otherwise. The next step assigns a lower bound to each pair at $x$.

## 4   Cancellation over the levels

First pair the parent of $x$ with a child $z$. Here $d_x\geq2$. The parent has degree at least two, and has degree $D$ if it is the root. The term for this pair is at least

$$b-p+p\,a_z+h_x.$$

Indeed, away from the root the required bounds are $3$ and $b$ for a leaf and a nonleaf respectively. For parent $o$ the nonleaf bound is $b+h$. The leaf bound follows from $\sqrt{D^2+5}>b+h-p$ in Section 3.

There are $\binom{k_x}{2}$ pairs of two children. If any exist then $d_x\geq3$, and each contributes at least $\sqrt{11}>2+p$. Since $\binom{k_x}{2}\geq e_x$, this part contributes at least $(2+p)e_x$. Combining the estimates and using $k_x h_x\geq a_xh_x$ yields

$$W_x\geq k_x b+p\left(\sum_{z\in K_x}a_z-a_x\right)+a_xh_x+2e_x. \qquad (4)$$

For every nonroot vertex, its own indicator occurs once with a minus sign. It occurs once with a plus sign in the term at its parent, except when the parent is the root. The net sum of the expressions in parentheses is therefore $-q$. Also

$$\sum_{x\ne o}k_x=n-D-1,\qquad \sum_{x\ne o}a_x h_x=qh.$$

The first identity counts edges away from the root. Summing (4) and adding $W_o$ gives

$$I(T)\geq C_D+(n-D-1)b+q(h-p)+2E.$$

Now $C_D+(n-D-1)b+h-p=M(n,D)$. This proves (3). In particular, introducing another branching vertex away from the root forces an increase of at least two over the bound in (2).

## 5   Recovering the tree at equality

Suppose $D+3\leq n$. Equality $I(T)=M(n,D)$ in Lemma 3 forces $q=1$ and $E=0$. Thus the root has exactly $D-1$ leaf neighbors. Every other vertex has degree at most two.

Remove the $D-1$ short leaves. The remaining tree has $n-D+1$ vertices. Its root has degree one, and all other degrees are at most two. Following the unique possible continuation from the root produces a path. If any vertex were missed, connectivity would require a further neighbor at some vertex already on the path. This proves $T\cong F_{n,D}$. Section 2 gives the converse. Theorem 1 follows for trees.

The formal proof realizes this isomorphism by assigning the surviving vertices their distances from the root. It assigns the short leaves the remaining labels. The same construction starting at a leaf proves that every tree of maximum degree at most two is a path.

**Comparison across degrees.** For $D\geq4$, each radical in $C_D$ is at least $D$ and its two coefficients sum to $\binom{D}{2}\geq6$. Also $C_3<11$ and $\sqrt{17}<4.2$. Thus

$$M(n,3)<(n-4)b+12,\qquad C_D\geq6D.$$

When $4\leq D\leq n-2$, it follows that $M(n,D)>M(n,3)$, since $6D-12-(D-3)b>0$ and $g>0$. For $D=n-1$, the pairs at the root alone give at least $6D>(n-4)b+12$.

Every nonpath tree has a vertex of degree at least three. Choosing one of maximum degree now proves the second-value claim for trees. Finally $I(P_n)=6+(n-4)b$ by direct counting, which is strictly smaller than $M(n,3)$ because $C_3>9$ and $g>0$.

## 6   Passing to connected graphs

Fix a vertex $o$ of degree $D$. Its incident edges form a forest. Extend the forest to a spanning tree $T$ of $G$, preserving the degree of $o$.

If $T$ is proper and $n\geq3$, then $I(T)<I(G)$. Indeed, the original connected triples remain connected. Vertex degrees can only increase, and some endpoint of a new edge increases its degree strictly. It lies in a connected triple of $T$. For a vertex of degree at least two, take two neighbors. For a leaf, take its neighbor and one more neighbor of that vertex. At least one retained term strictly increases, and all new terms are nonnegative.

This proves Theorem 1 and the connected-graph implication in [1], including uniqueness.

For Theorem 2, assume first that $G$ has a vertex of degree at least three. Keeping all its incident edges makes $T$ a nonpath tree. Section 5 then implies $I(G)\geq I(F_n)$, with equality only if $G=T\cong F_n$.

Suppose instead that the maximum degree is at most two. If $G$ is a tree it is a path. Otherwise $G$ has at least $n$ edges, so every vertex has degree two. A triangle would be a whole component of order three, impossible here. Each vertex therefore centers exactly one connected triple and

$$I(G)=nb>(n-4)b+12>M(n,3).$$

Here $b>3$, completing Theorem 2.

The separation between the first two values is independent of the order. From (2) it equals

$$\sqrt{11}+2\sqrt{14}+\sqrt{17}-3-2\sqrt{12}.$$

## 7   Independent finite checks

The authors of [1] report checks through order fourteen. We generated all nonisomorphic trees from order six through eighteen with NetworkX 3.7. For each graph we tested (1) directly. A three-subset is connected exactly when at least two of its three possible edges are present. This test counts a triangle once.

For every vertex in the range $3\leq D\leq n-3$ we compared the result with (2). For trees we also checked (3) through $D=n-2$. To test equality, we constructed the path or spider explicitly and ran a graph isomorphism test for each tied graph.

| Order | Trees | Roots tested in (3) |
|---|---|---|
| 6 to 14 | 5,439 | 15,481 |
| 15 | 7,741 | 25,637 |
| 16 | 19,320 | 69,195 |
| 17 | 48,629 | 187,161 |
| 18 | 123,867 | 510,024 |
| Total | 204,996 | 807,498 |

The tests also covered all 965 connected graphs of orders six and seven in the graph atlas. Counts agreed with [3]. At each order there was exactly one path minimum, one second-value graph, and one equality graph per admissible fixed degree.

**Arithmetic.** The program stores each sum as integer multiplicities of square roots. For unequal coefficient lists, it subtracts them and encloses each radical using the integer square root of $10^{24}$ times its radicand, divided by $10^{12}$, with outward rounding. Any interval containing zero stops the test. No comparison was inconclusive.

The optional `scripts/example.py` uses NetworkX. These computations test the statements independently of the formal argument.

## 8   Formal verification

`Spider.triples` selects three-element subsets by connectivity in the induced graph. `Spider.mass` uses the degrees in the ambient graph. `Spider.F` takes labels from zero to $n-1$. The labels through $n-D$ form the long leg, including its initial vertex. Each larger label is adjacent only to zero.

| Lean theorem | Result | Section |
|---|---|---|
| `Rooted.stability` | Quantitative bound | 3 and 4 |
| `Rooted.recognize` | Explicit isomorphism | 5 |
| `connectedRoot` | Prescribed degree | 6 |
| `connectedSecond` | Nonpath minimum | 6 |

`Spider.answer` proves both assertions of Conjecture 3. `Spider.ranking` gives the first two values and both equality cases on all connected graphs. The proofs use Lean 4.37.1 and Mathlib [4]. See the [build and audit records](../verification/).

Searches through December 19, 2026 found no prior solution. This does not establish priority. The manuscript has not been peer reviewed.

### References

[1] X. Ding, X. Zuo and A. Jahanbani. On the Triplet Sombor Index: Corrections and Extremal Results. MATCH Commun. Math. Comput. Chem. 98 (2027), 457–476. Online Nov. 26, 2026. [DOI](https://doi.org/10.46793/match.98-1.46726) · [Conjecture 3](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_457-476.pdf#page=20).

[2] M. A. Sultan, F. Shaveisi and B. Edalatzadeh. Triplet Sombor Index of Graphs. MATCH Commun. Math. Comput. Chem. 97 (2027), 1263–1280. [DOI](https://doi.org/10.46793/match.97-3.18026).

[3] OEIS Foundation. Numbers of unlabeled trees and connected graphs. [A000055](https://oeis.org/A000055) · [A001349](https://oeis.org/A001349).

[4] The Mathlib Community. SimpleGraph, Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean).
