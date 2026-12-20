# Error detection on cubic bipartite graphs

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** A connected cubic bipartite graph on 56 vertices needs exactly 54 detectors to locate a vertex despite one missed report. Its minimum density $27/28$ exceeds both proposed upper bounds in Jean and Seo [1]. For finite nonempty cubic bipartite graphs permitting this detection system, we prove that the minimum equals the order minus two exactly when the diameter is at most five.

## 1   A witness in eight groups

Use two parts $L,R$. Each has four groups indexed by $0,1,2,3$, with seven vertices per group indexed by the residues modulo seven. For $i\ne j$ join $(L,i,u)$ to $(R,j,u+W_{ij})$, using the shift table below. Dots on the diagonal mean there are no edges there.

| Shift | $R_0$ | $R_1$ | $R_2$ | $R_3$ |
| --- | --- | --- | --- | --- |
| $L_0$ | · | 0 | 0 | 0 |
| $L_1$ | 0 | · | 0 | 1 |
| $L_2$ | 0 | 0 | · | 3 |
| $L_3$ | 3 | 2 | 0 | · |

Each off-diagonal entry gives seven edges. For instance, the shift from $L_1$ to $R_3$ pairs level $u$ with $u+1$ modulo seven.

**Theorem 1.** The graph defined by this table is connected and cubic. Its minimum error-detecting open-locating-dominating sets are obtained by omitting one vertex from each part. There are exactly $28^2=784$ such sets.

## 2   The detector model

All graphs here are finite, simple and undirected. For a detector set $S$, a vertex $x$ triggers the detectors in its open neighborhood. Write $A_x=N(x)\cap S$. A report can be $A_x$ itself or $A_x$ with one member missing. Reliable location requires every such report to be nonempty and to determine $x$ uniquely. This is the DET:OLD model in [1].

**Criterion.** In the notation of [1, Theorem 1.1(iii)], we require $|A_x|\geq2$ for every $x$, and for all distinct $x,y$,

$$|A_x\setminus A_y|\geq2\quad\mathrm{or}\quad|A_y\setminus A_x|\geq2.\qquad (1)$$

Indeed the first condition excludes an empty report. If (1) fails, $A_x\cap A_y$ is a possible report for both locations. Conversely a shared report would omit at most one member of each set and be contained in their intersection, contradicting (1).

**Two numerical claims.** On p. 75, Jean and Seo conjecture that $21/22$ is a tight upper bound on the minimum detector density for cubic graphs permitting such a set. The numbered Conjecture 6.1 on p. 76 gives $20/21$. The example in [1, Figure 10] already exceeds the latter value.

We address the stronger numerical test of exceeding $21/22$. Theorem 1 gives

$$\frac{54}{56}=\frac{27}{28}>\frac{21}{22}>\frac{20}{21}.\qquad (2)$$

The example is connected. A ball about any vertex covers the whole graph by radius five, so the density by balls in [1] equals the ordinary fraction of vertices.

## 3   Four-step walks

Call a graph linear if any two distinct vertices have at most one common neighbor. This is equivalent to the absence of a four-cycle as a subgraph. Write $x\sim_4 y$ if a walk of length four joins $x$ and $y$. Repetition is allowed. A two-step walk can be extended to four steps by traversing an edge back and forth.

**Lemma 2.** In a cubic graph, $S$ satisfies the detector criterion exactly when the graph is linear and no two distinct vertices outside $S$ are related by $\sim_4$.

This is a walk version of the trail criterion of Jean and Seo [1, Corollary 5.5]. We give a direct proof to account for repetitions.

**Necessity.** Two common neighbors would leave at most one private neighbor on either side, violating (1). Two omitted vertices cannot have a common neighbor, since its detector count would be at most one.

Suppose two distinct omitted vertices admit a walk $x,a,z,b,y$. If $a=b$, $x$ and $y$ have a common neighbor. Otherwise (1) applied to $a,b$ requires two private detectors on one side, say at $a$. The common neighbor $z$ cannot be private and $x$ is omitted. Since $a$ has just three neighbors, we must have $x=z$. Now $b$ is a common neighbor of $x,y$, again impossible. The other case is symmetric.

**Sufficiency.** Each vertex sees at least two detectors, since two omissions in its neighborhood would be joined by a two-step walk. If $a,b$ have disjoint neighborhoods, (1) follows. Otherwise let $z$ be their only common neighbor. Each has two private neighbors. If (1) fails, some private neighbor $x$ of $a$ and some private neighbor $y$ of $b$ are omitted. They are distinct and $x,a,z,b,y$ gives a forbidden walk.

## 4   When exactly two omissions are possible

**Theorem 3.** Let $G$ be a nonempty cubic bipartite graph of order $n$ permitting a DET:OLD set. Its minimum detector count is $n-2$ if and only if each two vertices can be joined by a walk of length at most five. In this case a set works precisely when it omits at most one vertex per part.

**Proof.** The graph is linear by Lemma 2. Every four-step walk ends in the same part where it starts. Thus omitting one vertex in each part always works.

Suppose the diameter is at most five. A pair in the same part can only be joined by even walks, so it has a walk of length at most four. Padding by backtracking gives exactly four steps. Lemma 2 now forbids every further omission from either part.

Conversely, assume the minimum is $n-2$. Suppose a pair $x,y$ in one part has no four-step walk. The vertices are distinct since every vertex has a neighbor. Choose any vertex $z$ in the other part. No pair among $x,y,z$ has a four-step walk. Omitting all three works by Lemma 2, a contradiction.

Hence all pairs in the same part have four-step walks. For vertices in opposite parts, first take an arbitrary edge from the starting vertex and then a four-step walk to the target. This proves the diameter bound and also proves connectivity.

**Consequence.** For part sizes $r,s$ under the diameter condition, the optimal sets are in bijection with the $rs$ opposite-part pairs. Each minimum set has exactly one omission on each side. In particular the obstruction to further omissions has a purely metric description.

## 5   Checking the shift table

**Proof of Theorem 1.** Each off-diagonal entry of $W$ specifies a perfect matching between two seven-element groups. Every row and every column contains three entries. The graph is therefore cubic, simple and bipartite.

Simultaneous translation by a residue in all eight groups is an automorphism. To check pairs in one part, it suffices to consider

$$x=(s,i,0),\qquad y=(s,j,d),\qquad s\in\{L,R\}.\qquad (3)$$

There are $2\cdot4^2\cdot7=224$ ordered cases. For different vertices in (3), their neighbor lists intersect in at most one entry. Vertices in opposite parts have disjoint neighbor lists. This proves linearity, so taking all vertices already satisfies Lemma 2.

For the walk test define the increment $P_s(i,j)$ to be $W_{ij}$ if $s=L$ and $-W_{ji}$ if $s=R$. Write $\bar s$ for the opposite part. For each of the 224 cases there exist indices $a,z,b$ such that consecutive terms in $i,a,z,b,j$ differ and

$$P_s(i,a)+P_{\bar s}(a,z)+P_s(z,b)+P_{\bar s}(b,j)\equiv d\ (\mathrm{mod}\ 7).$$

For a reproducible finite test, loop over $a,z,b$ in $\{0,1,2,3\}^3$, skipping equal consecutive indices. Add the four increments to a running residue starting at zero. For each $s,i,j$ the resulting set is all seven residues. The Lean theorems `seams` and `routes` check the intersection and walk tests by finite reduction.

Translate the starting level back to obtain the result for all pairs. The final step of Theorem 3 proves the diameter bound and the description of the minimum sets. Each side has 28 vertices, giving the claimed 784 choices.

## 6   Search and independent verification

**Construction.** The degree and diameter literature already contains an order-56 cubic bipartite graph of diameter five, attributed to Bond and Delorme in the survey [2]. We used a direct search for a shift table with the required properties. No identification of the resulting graph with a particular earlier example is needed.

Renumbering the seven levels in each group by adding a fixed residue changes the edge shifts. Choose seven matching positions forming a spanning tree on the eight groups. Starting at a root, choose the additive offset for each new group so that its edge to its parent has shift zero.

We used the positions $(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(3,2)$. This leaves five entries. Among the $7^5$ assignments to them the independent program found 48 satisfying both tests of Section 5. These are labeled tables. No claim about the number of isomorphism classes follows.

**Direct check.** The program constructs the 84 undirected edges and evaluates the detector criterion on every set omitting at most three vertices.

| Omitted | Sets checked | Valid sets |
|---|---|---|
| $0$ | $1$ | $1$ |
| $1$ | $56$ | $56$ |
| $2$ | $1540$ | $784$ |
| $3$ | $27720$ | $0$ |

Adding detectors preserves both conditions of Section 2, since $A_x\setminus A_y=(N(x)\setminus N(y))\cap S$. Thus no set with more than three omissions works either. A separate breadth-first search from each vertex finds maximum distance five.

## 7   Formal results and limits

**Lean model.** The structure `Detect.Graph` uses loop-free symmetric neighbor lists. The theorem `reports_iff` proves the equivalence of the possible-report model with the two cardinality conditions. The theorems `characterization` and `extremal` give Lemma 2 and Theorem 3. The diameter predicate explicitly quantifies over all ordered vertex pairs, including those that could belong to distinct components.

**Witness.** In the namespace `Detect.Lift`, `net` is the graph defined by the shift table in Section 1. The results `linear` and `diameter` use translation to pass from the finite tables to arbitrary levels. The theorems `minimum`, `opt_iff` and `count` prove Theorem 1. The theorem `Detect.fraction` identifies every rational upper bound met by this example. The finite statements corresponding to pp. 75 and 76 fail by `Detect.counterexample` and `Detect.numbered`, respectively. This suffices to disprove both universal claims.

**Verification.** The search statistics in Section 6 are auxiliary and are not used as premises.

The example raises the lower bound on a possible universal upper bound to $27/28$. We do not determine the best such bound. A search through December 19, 2026 found no earlier resolution of the $21/22$ proposal. Priority remains uncertain.

### References

[1] D. C. Jean and S. J. Seo. On error-detecting open-locating-dominating sets. Ars Combinatoria 165 (2025), 63–77. [DOI](https://doi.org/10.61091/ars165-05) · [Theorem 1.1, p. 64](https://combinatorialpress.com/article/ars/Volume%20165/on-error-detecting-open-locating-dominating-sets.pdf#page=2) · [Proposals, pp. 75–76](https://combinatorialpress.com/article/ars/Volume%20165/on-error-detecting-open-locating-dominating-sets.pdf#page=13).

[2] M. Miller and J. Širáň. Moore graphs and beyond. A survey of the degree/diameter problem. Electronic Journal of Combinatorics, Dynamic Survey 14, second edition (2013). [Bipartite examples, p. 36](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS14/pdf/#page=36).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
