# Avoiding Eulerian circuits in graphs with four paths between two vertices

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** For every even $n\geq14$ we give a non-bipartite doubly Eulerian graph with the least possible number of edges, solving Problem 6.6 of Erskine, Griggs, Lewis and Tuite [1]. For any four internally disjoint paths of lengths at least two between two hubs we also give a necessary and sufficient test for the existence of avoiding pairs from every start. The number of length comparisons is bounded independently of the order.

## 1   Two simultaneous tours

Two Eulerian circuits from the same vertex are avoiding if at each intermediate step their positions are distinct and nonadjacent. Each moves one edge per step. A graph is doubly Eulerian if every vertex admits such a pair.

**Theorem 1.** For $k\geq5$, take four paths of lengths $2,5,k-1,k$ between two hubs, disjoint except at the hubs. This is a non-bipartite doubly Eulerian graph on $n=2k+4$ vertices with $n+2$ edges. No doubly Eulerian graph of that order has fewer edges.

**Example.** For $k=5$, the paths have lengths $2,5,4,5$. Joining the path of length two and either path of length five gives an odd cycle of length seven.

## 2   A minimum and a general model

All graphs are finite, connected and simple. Edge minimality means the least edge count among doubly Eulerian graphs of the same order. The lower bound in Section 4 of [1] also follows from the following direct argument.

**Lemma 2.** A doubly Eulerian graph with $n\geq2$ vertices and $M$ edges satisfies $M\geq n+2$.

**Proof.** Traverse an Eulerian circuit. The list of positions at times $0,\ldots,M-1$ contains every vertex. Suppose $M\leq n+1$. If there is a repeated vertex in this list, there is just one pair of occurrences. Take the closed segment between them. Otherwise take the whole circuit, including its final position.

All internal vertices of that segment occur only once in the circular list. Each therefore has degree two. Let the segment length be $2s$ or $2s+1$. Start the two tours at the vertex $s$ steps along it. They must leave by different edges. Since neither can immediately retrace an edge, they follow the segment in opposite directions until time $s$. Then they meet at its endpoint or are one edge apart, a contradiction.

**Four paths.** Write $U,V$ for the hubs and use four capital letters for the paths. Their lengths count edges. We assume all lengths are at least two. Thus $U,V$ are nonadjacent. If the lengths sum to $M$, there are exactly

$$2+\sum_{i=1}^4(\ell_i-1)=M-2\qquad (1)$$

vertices. In [1] the four parameters of $\Gamma$ count internal vertices, one less than the lengths used here. Theorem 4.3 of [1] treats the case of a direct edge between hubs. Our classification covers every four-path graph without that edge.

## 3   A schedule from a prescribed start

Fix a point on path $D$, at distances $x,y$ along it from $U,V$, respectively. Relabel the hubs so that $0\leq x\leq y$. Write $A,B,C$ for the remaining paths and $a,b,c$ for their lengths. Put $M=x+y+a+b+c$.

**Lemma 3.** An avoiding pair exists if

$$2y+2\leq M,\qquad 2(x+a)+2\leq M,\qquad |x+a-y|\geq2.\qquad (2)$$

**Proof.** The first tour goes to $U$, follows $A,B,C$ in that order, and returns from $V$ along $D$. The second goes to $V$, follows $B,C,A$, and returns from $U$. An initial or final segment may be empty. Both traversals use every edge exactly once.

| Hub | First tour | Second tour |
|---|---|---|
| $U$ | $x,\ x+a+b$ | $y+b,\ y+b+c+a$ |
| $V$ | $x+a,\ x+a+b+c$ | $y,\ y+b+c$ |

At either hub every time in the first column of visits differs by at least two from every time in the second. This follows by subtraction using (2) and $a,b,c\geq2$. Thus the tours cannot meet at a hub or find one another a single edge away from it.

Along $B$ and $C$ they move in the same direction, with entry times separated by $|x+a-y|$. Along $A$ the first traversal ends at $x+a$, and the reverse traversal starts at $M-x-a$, at least two steps later.

On $D$ the initial portions move apart from the start. The terminal portions converge only at the end. Every initial portion ends by time $y$ and every terminal portion starts at or after $M-y\geq y+2$. This accounts for all possible conflicts.

## 4   A family of minimum size

Write the path lengths as $A,H,P,Q$ in this section, using lengths also as path names. Equal lengths still designate different paths.

**Theorem 4.** The graph is doubly Eulerian under the conditions

$$A\geq2,\quad H\geq A+3,\quad H\ \mathrm{odd},\quad H-1\leq P\leq Q,$$

$$Q\geq H,\qquad Q+1\leq P+A.\qquad (3)$$

If $A$ is even the graph is non-bipartite.

**Proof.** Choose $D$ to contain the starting vertex and use the convention of Lemma 3. The table gives the first full path of length $a$. The other two may be taken in either order. Set $z=y-x$.

| $D$ | Condition | $a$ |
|---|---|---|
| $A$ | all | $H$ |
| $H$ | $x=0$ | $A$ |
| $H$ | $x>0$ | $Q$ |
| $P$ or $Q$ | $z\geq A+2$ or $z\leq A-2$ | $A$ |
| $P$ or $Q$ | $A-1\leq z\leq A+1$ | $H$ |

For the first two rows, the choices differ from $z$ by at least three. In the third row, $1\leq z\leq H-2$ since $H$ is odd. Here $Q+2\leq z+P+A$. For the last row $z\geq A-1$ and $z+2\leq H$. The smaller of $P,Q$ is at least $H-1$. Substitution now gives (2) throughout. If $A$ is even, the paths of lengths $A,H$ form an odd cycle.

**Proof of Theorem 1.** Put $(A,H,P,Q)=(2,5,k-1,k)$. Conditions (3) hold for every $k\geq5$. By (1) and Lemma 2 the order is $2k+4$ and edge minimality follows. This covers every even order from fourteen onwards.

## 5   Necessity at an internal vertex

**Theorem 5.** Suppose $0<x\leq y$. An avoiding pair from this vertex exists if and only if some other path of length $a$ satisfies (2).

**Proof.** Sufficiency is Lemma 3. For necessity let $f,g$ be the two tours, with $f$ initially heading to $U$. The other tour must head to $V$. When a tour is reversed it leaves the start by its other incident edge. The reverse of $g$ therefore heads to $U$, and the reverse of $f$ to $V$.

Here is a midpoint observation. Set $s=\lfloor M/2\rfloor$. The position $f(s)$ cannot equal $g(M-s)$. If $M$ is even, equality gives a collision. If $M$ is odd, then $M-s=s+1$, so equality would make the positions at time $s$ adjacent.

The tour $g$ and the reverse of $f$ agree for their first $y$ steps. Applying the observation with the roles reversed gives $y<s$, or $2y+2\leq M$.

After reaching $U$, the tour $f$ and the reverse of $g$ must each take a complete path other than $D$. Write their lengths as $a,a'$. The first tour visits $V$ at $x+a$ while $g$ visits it at $y$. Visiting the same vertex at equal or consecutive times violates avoidance. Reversing both tours yields the second inequality below.

$$|x+a-y|\geq2,\qquad |x+a'-y|\geq2.$$

If the chosen paths coincide, the two walks agree for at least $x+a$ steps. The midpoint observation gives $2(x+a)+2\leq M$. If the paths are distinct, take $a$ to be the shorter length. The unused fourth path has length at least two. Consequently

$$2(x+a)+2\leq x+y+a+a'+2\leq M.$$

This proves necessity without enumerating all possible tours.

## 6   A bounded number of comparisons

**Theorem 6.** A four-path graph with all lengths at least two is doubly Eulerian exactly when it passes the following tests.

**I.** The maximum and minimum lengths differ by at least two. Each length $D$ satisfies $2D\leq M$.

**II.** For each choice of $D$, let $h$ be the minimum remaining length. Examine $z=h-1,h,h+1$, retaining only those with $z+2\leq D$ and $z\equiv D\pmod{2}$. For each retained $z$, some other path of length $a$ must satisfy

$$D+2a+2\leq M+z,\qquad |a-z|\geq2.\qquad (4)$$

**Proof.** From a hub the first arrivals at the opposite hub must differ by at least two, giving the spread in I. On each path take $x=1$. The first condition in (2) gives $2D\leq M$, which then suffices for that condition at all interior points.

Write $D=x+y$ and $z=y-x$. The remaining conditions of (2) become (4). If $|h-z|\geq2$, simply take $a=h$. The two other lengths are at least $h$ and two, so $D+2h+2\leq M$. Hence II is equivalent to testing all remaining interior positions. At most two values per path survive the parity check.

We finish by producing a pair from a hub. Let $A$ be a shortest length. Choose $D\geq A+2$ by I. If $2D+2\leq M$, apply Lemma 3 with $x=0,y=D,a=A$. Otherwise split $D$ at $x=\lfloor(D-A)/2\rfloor$. Then $z=A$ or $A+1$. By the interior result some path of length $B$ other than $D$ has $|B-z|\geq2$, so $B\geq A+2$. Since $B+D+4\leq M$ and $2D+2>M$, we have $2B+2\leq M$. Now apply Lemma 3 with $x=0,y=B,a=A$. Both hubs are covered by symmetry.

**Example.** The lengths $(2,2,6,6)$ pass I. For $D=6$ and $z=2$, neither length two passes the separation condition. The remaining six gives $20>18$ in (4), so the graph fails II.

## 7   Formal verification and checks

**Scope.** The published question [1, Problem 6.6] seeks a non-bipartite graph of minimum edge count and excess two for every even order at least fourteen. It is stated as a problem asking for a proof. Our classification also addresses the unrestricted lengths left aside in Section 4 of [1], when no edge directly joins the hubs.

**Lean formulation.** The type `Avoid.Graph` stores one ordered pair per undirected edge. It excludes loops, repeated edges and isolated vertices. The property `Avoid.Circuit` checks adjacency of successive positions and exactly one traversal of each edge in either direction. A circuit reaches every vertex. Connectivity of the witnesses is explicit.

`Avoid.Apart` checks inequality and nonadjacency at every intermediate time. `Avoid.Doubly` quantifies over all common starting vertices. `Avoid.lower` proves the global lower bound, and `Avoid.main` proves the published problem. In the namespace `Avoid.Lengths`, the theorems `interior_iff` and `classification` prove Theorems 5 and 6.

**Independent checks.** A separate exhaustive search enumerated 142,560 rooted Eulerian circuits from 10,890 starting vertices for the 495 nondecreasing quadruples of lengths between two and ten. It found 263 positive cases and agreed with the classification in every case.

A search through December 19, 2026 found no earlier solution to Problem 6.6 or to the classification considered here. Priority remains uncertain.

### Reference

[1] G. Erskine, T. S. Griggs, R. Lewis and J. Tuite. Mutually avoiding Eulerian circuits. Ars Mathematica Contemporanea 26 (2026), P3.09. [DOI](https://doi.org/10.26493/1855-3974.3220.12a) · [Definitions, p. 2](https://amc-journal.eu/index.php/amc/article/download/3220/2200#page=2) · [Four paths, pp. 13–16](https://amc-journal.eu/index.php/amc/article/download/3220/2200#page=13) · [Problem 6.6, p. 26](https://amc-journal.eu/index.php/amc/article/download/3220/2200#page=26).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
