# Linear separation of two neighbor scattering numbers

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We disprove the square-root lower bound for the revised neighbor-isolated scattering number stated by Wei and Fu [1, pp. 163, 165]. A clique joined to $m$ disjoint six-cycles has value $-m$. This gives examples below both proposed bounds at every order from 31 on. We also show that the largest difference between ordinary and revised neighbor scattering numbers on connected noncomplete graphs of order $n$ is $n/3+O(1)$.

## 1   Deleting closed neighborhoods

Take a finite simple connected noncomplete graph $G$. For $S\subseteq V(G)$, delete $S$ and all its neighbors. Let $T$ be the surviving vertex set and $c(T)$ the number of components of $G[T]$. We require $T$ to be nonempty.

The score is $c(T)-|S|$. The vertex-neighbor scattering number $\mathrm{VNS}$ maximizes this score when $G[T]$ is disconnected or a clique. The revised neighbor-isolated scattering number $\mathrm{NIS}$ requires **every** component of $G[T]$ to be a clique. A singleton counts as a clique.

**Example.** In a six-cycle numbered from zero, deleting the closed neighborhood of vertex zero leaves the path $2,3,4$. This component fails the revised rule.

## 2   The two statements in the source

Set $f=\lfloor\sqrt{n}\rfloor$ and $g=\lceil\sqrt{n}\rceil$. On p. 165 of [1], in the proof of Theorem 3.2, the authors explicitly invoke Conjecture 2.10 with these two conditions on $s=\mathrm{NIS}(G)$.

$$f^2\leq n<fg\ \Longrightarrow\ s\geq2-f,\qquad fg\leq n<g^2\ \Longrightarrow\ s\geq2-g.\qquad (1)$$

**Source check.** In the first display of the conjecture on p. 163 the range conditions use $\lfloor n\rfloor$ and $\lceil n\rceil$. Both then reduce to $n^2\leq n<n^2$. This literal version is vacuous. We test the explicit restatement on p. 165. For a square $n$, even (1) has two empty ranges. We retain the published strict endpoints.

A counterexample strictly below $2-g$ also falls below $2-f$ because $f\leq g$. This makes its numerical force independent of how one chooses between the two proposed right-hand sides.

**Theorem 1.** For $b\geq1$ form $H(b,m)$ by taking a clique of order $b$ and $m$ disjoint cycles of length six, joining every clique vertex to every cycle vertex. For $m\geq2$ we have

$$|V(H)|=b+6m,\qquad \mathrm{NIS}(H)=-m,\qquad \mathrm{VNS}(H)=m-1.\qquad (2)$$

| Order | Bound from (1) | Actual value |
|---|---|---|
| $31$ | $2-6=-4$ | $-5$ |
| $37$ | $2-6=-4$ | $-6$ |

Both examples have $b=1$. The first uses $30\leq31<36$, while the second uses $36\leq37<42$. Hence each branch fails. Section 6 gives counterexamples at all nonsquare orders $n\geq31$.

## 3   Preserving components

We first prove the general estimate that will also determine the ordinary scattering number in (2). Call a vertex active in $G[T]$ if it has a neighbor in $T$. Let $a(T)$ be the number of active vertices.

**Lemma 2.** From any nonempty induced subgraph $G[T]$, one can delete the closed neighborhoods of at most $a(T)/3$ vertices so that the remaining graph has at least $c(T)$ components and every component is a clique.

**Proof.** Suppose a component is not complete. A shortest path between two nonadjacent vertices begins with an induced path $x,y,z$. We choose one of its endpoints.

If $x$ has a neighbor $w$ other than $y$ in $T$, select $x$. Its closed neighborhood contains the three active vertices $x,y,w$. The vertex $z$ survives, so the component that lost vertices still has a representative.

Otherwise $y$ is the sole neighbor of $x$. Select $z$. This deletes $z$ and $y$, while $x$ survives and becomes isolated. Here too at least three vertices cease to be active and the affected component has a survivor.

In either case all other components remain unchanged. Deleting vertices cannot connect two previously separate components or make an isolated vertex active. Thus $c(T)$ never decreases and $a(T)$ drops by at least three per step. The procedure stops with a disjoint union of cliques.

The sequential deletions are a valid single strategy. For any sets $A,B$ and any vertex set $T$, deleting the closed neighborhoods of $A$ in $T$, then those of $B$ in the surviving set, leaves exactly $T\setminus N[A\cup B]$. This proves the lemma.

## 4   A bound for every strategy

**Theorem 3.** Fix $G$ of order $n$ as in Section 1. Put $s=\mathrm{NIS}(G)$ and $v=\mathrm{VNS}(G)$. If any strategy $S$ has a nonempty survivor set $T$, then

$$3(c(T)-|S|-s)\leq |T|.\qquad (3)$$

In particular,

$$s\geq1-\lfloor n/3\rfloor,\qquad 0\leq v-s\leq\lfloor(n-2)/3\rfloor.\qquad (4)$$

**Proof.** Apply Lemma 2 to $G[T]$. The extra selections form a set $B$ with $3|B|\leq a(T)\leq|T|$. The combined strategy $S\cup B$ leaves a nonempty graph consisting of at least $c(T)$ cliques as components. Its score is at least $c(T)-|S|-|B|$. Taking the maximum over admissible strategies proves (3).

The lemma applied to the whole graph also ensures that admissible strategies exist. Every strategy for the revised rule qualifies under the ordinary rule, so $s\leq v$. Both maxima are taken over finite sets.

Use (3) with $S=\varnothing$ to obtain the first inequality in (4). The original graph is connected and noncomplete, so the empty strategy is unavailable for the ordinary maximum. An optimal strategy for $v$ must delete at least two vertices since each selected vertex has a neighbor. Hence $|T|\leq n-2$, giving the second inequality in (4).

**Equality after rounding.** The coefficient in the gap bound is sharp. Theorem 1 with $b=1$ gives $v-s=2m-1$, precisely $\lfloor(6m+1-2)/3\rfloor$. We prove Theorem 1 next without assuming this equality.

## 5   Counting inside the six-cycles

**Proof of Theorem 1.** Every vertex in the original clique is universal. This makes $H(b,m)$ connected, and two opposite cycle vertices show it is noncomplete. Selecting a universal vertex would leave nothing. Conversely, any nonempty selection from the cycles removes the entire clique. Thus all legal outcomes are disjoint unions of surviving parts of individual cycles.

**Revised rule.** Number each cycle cyclically from zero to five. To leave a union of cliques one must select at least two vertices in each cycle. With no selection the whole cycle remains, and one selection leaves an induced path on three vertices.

After two distinct selections the survivors in that cycle are pairwise adjacent. Indeed, according as the cyclic distance between the selections is one, two or three, the remaining graph is an edge, one vertex or empty. Further selections preserve this property.

Consequently a strategy costs at least $2m$ and leaves at most $m$ components. It scores at most $-m$. Selecting vertices zero and two on each cycle leaves exactly vertex four in that cycle. This gives $m$ isolated vertices and proves $s=-m$.

**Ordinary rule.** Select just vertex zero of the first cycle. Its surviving path and the $m-1$ untouched cycles form $m$ components. Because $m\geq2$, the survivor graph is disconnected, giving $v\geq m-1$.

Every strategy eligible for the ordinary maximum removes the $b$ universal vertices and at least three vertices in some cycle. Substituting $|T|\leq6m-3$ and $s=-m$ in (3) yields

$$3(v+m)\leq6m-3.$$

Thus $v=m-1$. The identity for the number of vertices follows directly from the construction.

## 6   Every large order

**Theorem 4.** For every $n\geq31$ there is a connected noncomplete graph of order $n$ whose revised scattering number is strictly below both right-hand sides of (1). The same graph satisfies

$$3(\mathrm{VNS}(G)-\mathrm{NIS}(G))\geq n-9.\qquad (5)$$

**Proof.** Write $n=6m+b$ where $m=\lfloor(n-1)/6\rfloor$ and $1\leq b\leq6$. Then $m\geq5$. Take $H(b,m)$. Since

$$(m+1)^2-(6m+6)=(m+1)(m-5)\geq0,$$

we have $g\leq m+1$. Hence

$$\mathrm{NIS}(H)=-m<2-g\leq2-f.$$

If $n$ is not square, then $g=f+1$ and exactly one hypothesis of (1) holds, proving failure. For square orders, neither range applies. In that case the example is below the common proposed value if the rule is extended to include squares.

By (2), three times the gap equals $6m-3=n-b-3$, proving (5).

**Corollary 5.** Let $D(n)$ be the largest possible gap $v-s$ among connected noncomplete graphs on $n$ vertices. For $n\geq31$, inequalities (4) and (5) imply

$$\frac{n-9}{3}\leq D(n)\leq\frac{n-2}{3}.$$

In particular $D(n)/n$ tends to $1/3$. The minimum possible $s$ has negative linear order, by (4) and the examples with $s=-\lfloor(n-1)/6\rfloor$. We leave its best leading coefficient undetermined.

## 7   Verification and scope

**Definitions.** The Lean namespace `Scatter.Graph` uses the reflexive closure of adjacency. Its inductive relation `Reach` is reachability inside a specified vertex set. The function `cc` counts components by the maximum number of pairwise unreachable representatives. The theorem `representatives` proves every component is represented. The predicates `NIS` and `VNS` include both attainment and optimality.

**Results.** The theorem `Scatter.counterexample` disproves the restatement on p. 165. The literal p. 163 conditions are treated by `vacuous`. The results `Wheels.nis` and `Wheels.vns` prove (2), with parameter $b-1$ in the code for a clique of size $b$. Theorem `Graph.gain` proves (3), `Graph.gap` gives the gap bound, and `all_orders` supplies Theorem 4. Corollary 5 follows by taking maxima and dividing the bounds by $n$.

The conclusions refer to the revised parameter on p. 160. Counting only isolated vertices while permitting other components to survive would give a different optimization problem.

**Independent checks.** A separate program enumerated 1,732,872 strategies on all 27,470 labeled connected noncomplete graphs of orders three through six. It verified (3) and (4), and also checked (2) by exhaustive search for $(b,m)=(1,2),(2,2),(1,3)$.

A search through December 19, 2026 found no prior resolution, separate author preprint or correction of Conjecture 2.10. Priority remains uncertain.

### Reference

[1] Z. Wei and W. Fu. Neighbor-isolated scattering number of graphs. Utilitas Mathematica 126 (2026), 159–169. [DOI](https://doi.org/10.61091/um126-07) · [Definitions, p. 160](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=2) · [Conjecture, p. 163](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=5) · [Restatement, p. 165](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=7).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
