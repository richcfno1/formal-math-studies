# Strong orientations need not maximize the Wiener index of a chordal graph

> Technical note for the Lean formalization. The main statement is [`Wiener.refute`](../lean/Refutation.lean). This study has not undergone journal peer review.

**Result.** We disprove a conjecture of Knor, Škrekovski and Tepeh. For every even $n\geq10^{20}$, the cone over the square of an $n$-vertex path has an orientation of larger Wiener index than every strongly connected orientation. Such a cone is 2-connected and chordal. The argument combines a distance bound for strong orientations of arbitrary cones with shortcuts supplied by triangles in the base. The proof is formalized in Lean 4.

## 1   The choice of orientation

Let $G$ be a finite simple graph. An orientation assigns exactly one direction to each edge. In an orientation $D$, the distance $d_D(u,v)$ is the least number of arcs in a directed walk from $u$ to $v$, with value zero when no such walk exists. Following [1, 2], we sum over ordered pairs.

$$W(D)=\sum_{u,v\in V(G)} d_D(u,v),\quad W_{\max}(G)=\max_D W(D).$$

An orientation is strong if every ordered pair is reachable. Knor, Škrekovski and Tepeh [1, Conjecture 8.5] asked whether every 2-connected chordal graph has a strong orientation attaining $W_{\max}$. They listed the question again as open in [2, Conjecture 4.5]. A strong orientation gains a positive contribution from every pair of distinct vertices. It may also introduce many short routes.

**Theorem 1.** Let $G_n$ be obtained from the square of the path $P_n$ by adding a vertex $z$ adjacent to every path vertex. For even $n\geq10^{20}$ there is an orientation $E$ of $G_n$ such that every strong orientation $D$ satisfies

$$3 W(D)< n^3-3n^2\leq 3 W(E).\qquad (1)$$

The graph is 2-connected. Deleting $z$ leaves a spanning path and deleting any other vertex leaves a spanning star. Every cycle of length at least four through $z$ has a chord at $z$. In a cycle avoiding $z$, the two neighbors of the least path index are adjacent since each is one or two positions to its right. Thus $G_n$ is chordal and (1) refutes the conjecture.

## 2   A source above two directed paths

Put $n=2m$. Number the path vertices from $0$ to $n-1$, so that two distinct indices are adjacent in the base if their difference has absolute value at most two. Write $A_i=2i$ and $B_i=2i+1$ for $0\leq i<m$. Call the pair with index $i$ layer $i$.

Direct every edge at $z$ away from $z$. Orient the $A$-path in decreasing order and the $B$-path in increasing order. Direct the remaining edges from $B$ to $A$, except for the single arc $A_0\to B_0$. Denote this orientation by $E$.

There is a directed cycle through all base vertices in the order $A_0,B_0,\ldots,B_{m-1},A_{m-1},\ldots,A_1$. Consequently all directed distances inside the base are attained. No walk starting in the base can visit the apex. Each step changes the layer index by at most one.

For $i<j$, each of the following four journeys must visit layer zero, since the only way from an $A$ vertex to a $B$ vertex is through $A_0\to B_0$.

$$A_i\to A_j,\quad B_j\to B_i,\quad A_i\to B_j,\quad A_j\to B_i.$$

Each distance is at least $i+j$. The reversed journeys each cost at least $j-i$. The eight ordered pairs between two distinct layers therefore contribute at least $8j$. Summing over the $j$ earlier layers gives

$$W(E)\geq 8\sum_{j=0}^{m-1} j^2 = \frac{n^3-3n^2+2n}{3}.\qquad (2)$$

The rest of the proof establishes the strict inequality in (1).

## 3   A distance bound for cones

Let $D$ be any strong orientation of a graph on $N=n+1$ vertices with a universal vertex $z$. Write $d=d_D$ and let $x_+=\max(x,0)$. Define

$$h(u)=(d(u,z)-1)_+,\quad k(u)=(d(z,u)-1)_+,\quad t=h+k.$$

At most one of $h(u),k(u)$ is positive since $z$ and $u$ are adjacent when distinct. Routing via $z$ gives $d(u,v)\leq h(u)+k(v)+2$. We record part of the difference between this upper bound and the actual distance. Put $T(u,v)=h(u)+2-d(u,v)$ if $0<h(u)<h(v)$, and zero otherwise. This is nonnegative, since $h(v)>0$ forces $k(v)=0$. Write $R(u)=\sum_v T(u,v)$ and $S=\sum_u R(u)$.

**Lemma 2.** With $F(i)=Ni-i(i+1)/2$, one has

$$ W(D)+S\leq 2N^2+\sum_u F(t(u)).\qquad (3)$$

**Proof.** Fix a row $u$. Along a shortest directed path from $u$ to $z$, each positive level $j\leq h(u)$ occurs at a vertex $v$ with $h(v)=j$ and $d(u,v)=h(u)-j$. This saves at least $j$ from the bound via $z$, so the row saves at least $h(u)(h(u)+1)/2$. The starting vertex counts when $j=h(u)$.

Reverse all arcs to get a corresponding saving of $k(v)(k(v)+1)/2$ in column $v$. The three groups of entries used for these deductions satisfy disjoint conditions.

| Deduction | Required condition |
| --- | --- |
| Row | $0<h(v)\leq h(u)$ |
| Column | $0<k(u)\leq k(v)$ |
| Additional sum $S$ | $0<h(u)<h(v)$ |

Summing the original bound gives $2N^2+N\sum_u t(u)$. At each vertex the two triangular deductions sum to $t(u)(t(u)+1)/2$. Subtracting these and $S$ proves (3).

## 4   A long shortest path is necessary

Put $M=\max_u t(u)$. If necessary reverse all arcs so that $h$ attains $M$. This operation transposes the distance matrix and preserves its sum. In this section and below, $S$ and $R$ refer to the chosen direction.

Take a shortest path from a vertex of level $M$ to $z$. Write $x_i$ for the vertex on this path with $h(x_i)=i$ for $1\leq i\leq M$. These are distinct base vertices. For $1\leq i<M$ there is an arc $x_{i+1}\to x_i$. In particular $M\leq n$. For $M=0$ the list is empty.

Since $t(z)=0$ and $F$ is increasing up to $n$, the sum in (3) is at most the sum with one vertex at every positive level up to $M$ and the remaining base vertices at the top level. Hence

$$\sum_u F(t(u))\leq \sum_{i=1}^M F(i)+(n-M)F(M)$$

$$=\sum_{i=1}^n i^2-\sum_{i=1}^{n-M} i^2.\qquad (4)$$

For example, the equality follows by summing $F(i)-F(i-1)=N-i$ with its multiplicity $N-i$ for $1\leq i\leq M$.

**Lemma 3.** If $n\geq10^{20}$ and $3W(D)\geq n^3-3n^2$, then

$$n-M\leq n/10000,\qquad S\leq 4n^2.\qquad (5)$$

**Proof.** Substitute (4) in (3) and use the lower bound on $W(D)$ to obtain

$$S+\sum_{i=1}^{n-M}i^2\leq \frac{7}{2}n^2+\frac{25}{6}n+2\leq4n^2.$$

Since the sum of squares is at least $(n-M)^3/3$, we have $(n-M)^3\leq12n^2$. The stated lower bound on $n$ implies (5).

The estimate leaves room for only a small total improvement over the routes through the apex. We next force a larger improvement using the edges of the base.

## 5   Triangles give short routes in reverse

Return to $G_n$ and assume for contradiction that a strong $D$ satisfies $3W(D)\geq n^3-3n^2$. By Lemma 3 we can use (5). Call a base vertex good if it equals $x_i$ for some $i>n/10000$ and has $R(x_i)<500000n$. Call the remaining base vertices bad. Set $L=10^{10}$.

**Lemma 4.** An arc $x_a\to x_b$ with good tail satisfies $b-a\leq L$.

**Proof.** If $b-a>L$, the $L$ vertices $x_b,x_{b-1},\ldots,x_{b-L+1}$ are reached from $x_a$ within $L$ steps by taking this arc and following the path downwards. They have higher level than the starting vertex. Each contributes at least $a+2-L\geq n/20000$ to its row. The row sum would be at least $Ln/20000=500000n$, a contradiction.

Call level $i$ clean if $x_i$ and all its neighbors in the base are good.

**Lemma 5.** For a clean level $i<M$, the distance $d(x_i,x_{i+1})$ is at most $L$.

**Proof.** Each edge of the path square lies in a triangle. For indices differing by two, use their midpoint. For consecutive indices, extend the pair by one position at either available end. Thus $x_ix_{i+1}$ has a third vertex in the base. Cleanliness puts this vertex on the path, say at level $t$.

If $t<i$, then $x_t\to x_{i+1}$ must be an arc. The opposite direction would shorten the path to $z$. If $t>i+1$, the same argument forces $x_i\to x_t$. In each case there is an arc $x_a\to x_b$ with good tail and $a\leq i<i+1\leq b$.

From $x_i$ descend to $x_a$, take this arc and descend to $x_{i+1}$. By Lemma 4 the length is

$$(i-a)+1+(b-i-1)=b-a\leq L.$$

These lemmas use only local information about the base. For the counting step, its maximum degree is at most four.

## 6   Counting and conclusion

At most $n-M$ base vertices are missing from the path. At most $n/10000$ have low positive path level and at most $4n^2/(500000n)=n/125000$ are excluded by their row sum. A bad vertex rules out at most five clean levels, including its own. The number of levels that fail to be clean is at most

$$5(n/10000+n/10000+n/125000)<n/800.$$

Consider starts $\lfloor n/2\rfloor\leq i\leq M-100$ such that all of $i,\ldots,i+99$ are clean. Each excluded level eliminates at most 100 starts. By (5) at least $M-99-\lfloor n/2\rfloor-100n/800\geq n/4$ starts remain. For each such $i$, Lemma 5 reaches $x_{i+1},\ldots,x_{i+100}$ from $x_i$ in at most $100L=10^{12}$ steps per target. Thus each target contributes at least $i+2-10^{12}\geq n/4$ to $R(x_i)$. The rows are distinct, so

$$S\geq(n/4)\cdot100\cdot(n/4)>4n^2.$$

This contradicts (5), proving Theorem 1. The cutoff is a sufficient condition. The argument leaves open the smallest order of a counterexample.

## 7   Formal verification

In the accompanying Lean 4 development, `Wiener.family` proves strict domination of all strong orientations for the entire family. `Wiener.refute` negates the universal statement, with two-connectivity expressed by vertex deletion and chordality by a chord in every cycle of length at least four. The bound is symbolic even at the first admissible order.

### References

[1] M. Knor, R. Škrekovski and A. Tepeh. [Mathematical aspects of Wiener index](https://doi.org/10.26493/1855-3974.795.ebf). Ars Mathematica Contemporanea 11 (2016), 327–352. [Conjecture 8.5, p. 343](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-IQX3HB6W/559c64df-25b6-4c59-861b-d26f0e4f8eb7/PDF#page=17).

[2] M. Knor, R. Škrekovski and A. Tepeh. [Selected topics on Wiener index](https://doi.org/10.26493/1855-3974.3077.63a). Ars Mathematica Contemporanea 24 (2024), #P4.07. [Conjecture 4.5, p. 8](https://dirros.openscience.si/Dokument.php?id=29457&lang=slv#page=8).
