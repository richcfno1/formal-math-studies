# Bent strings of squares in line graphs of directed graphs

> Technical note for the Lean formalization. The main statement is [`Squares.counterexample`](../lean/Witness.lean). This study has not undergone journal peer review.

**Result.** A bend in a string of squares can prevent a directed line graph representation even after one end biclique is removed. This disproves the minimality conjecture of Sivaraman and Slilaty [1, p. 28]. We characterize representability after this removal. In a 17-vertex example exactly one vertex set induces a minimal obstruction. It has twelve vertices.

## 1   The question

For an orientation $D$ of a finite simple graph, let $L(D)$ have the arcs of $D$ as vertices. Two arcs are adjacent if the head of one is the tail of the other. Call a graph representable if it is isomorphic to some $L(D)$. This class is hereditary, since choosing some of the arcs gives the corresponding induced subgraph. A forbidden subgraph in the terminology of [1] is a minimal nonmember in the induced subgraph order.

A string consists of at least two squares. Consecutive squares share exactly one vertex, a joint, and all other pairs are disjoint. A bend occurs when two joints in an internal square are adjacent. A string with no bend is straight.

Attach disjoint copies of $K_{2,3}$, one to the first square at a vertex and one to the last square along an edge. We take all other intersections with the string to be empty. Sivaraman and Slilaty conjectured that every such graph is forbidden. They verified a family with straight strings [1, Proposition 5.4].

**Theorem 1.** Every bent string with these attachments fails minimality. Deleting the four outside vertices of the first biclique leaves a nonrepresentable graph. In particular the original graph is also nonrepresentable, by heredity.

## 2   A counterexample and two local rules

Take vertices $0$ through $16$. The squares in cyclic order are

$$ (7,10,11,12),\quad(3,7,8,9),\quad(3,0,1,2). $$

Add all edges between $\{11,13\}$ and $\{14,15,16\}$, and between $\{0,4\}$ and $\{1,5,6\}$. This gives a bipartite graph $G$. Its two joints 7 and 3 are adjacent. Removing vertices $9,13,14,15,16$ leaves the obstruction in Section 4.

Write $u\to v$ if the arc for $u$ ends where the arc for $v$ starts. Call a path of length two a turn if both arrows point along the path in the same direction.

**Rule 1.** If two arcs have three distinct common neighbors, then they have the same head or the same tail. Otherwise every common neighbor gives a turn between them. There are only two orders for a turn, and each order prescribes both endpoints of the middle arc. Parallel arcs are excluded.

**Rule 2.** A turn in a square forces a directed cycle. Suppose $x\to y\to z$. Arcs $x,z$ cannot have the same head or the same tail, as either equality would create opposite arcs. Their other common neighbor must give the reverse order by Rule 1 and its proof.

## 3   The exact criterion with one biclique

**Theorem 2.** Retain only the biclique attached along an edge. The resulting graph is representable exactly when the string is straight.

Start at the retained end. In the biclique the two vertices of the smaller part have three common neighbors. By Rule 1 and reversal we can assume their arcs have the same head. The arcs of the other part all start there. Otherwise an arc precedes one of the two. Since it does not start at their common head, it precedes both, forcing identical arcs.

Write the shared edge as $ef$, where $e$ belongs to the smaller part. In the square, the other neighbor of $e$ must point to $e$, since an arc starting at its head is adjacent to both smaller-part vertices. Thus we have a turn through $e$, and the square is cyclic.

Suppose $p\to x\to q$ at the joint with the next square. Its vertex opposite $x$ is adjacent to neither $p$ nor $q$. Its arc therefore shares neither head nor tail with $x$. Their common neighbors give turns, forcing this square to be cyclic too.

At a bend let the adjacent joints be $x\to y$. In the two neighboring squares take a successor of $x$ and a predecessor of $y$. The predecessor must point to the successor because the head of $x$ equals the tail of $y$. These two vertices belong to disjoint outer squares and have no edge. This proves necessity and Theorem 1.

**Construction.** Realize the first square as a directed four-cycle. At the endpoint shared by arcs $e,f$, add one incoming and two outgoing arcs, all with fresh other endpoints. At either available joint arc $a\to b$ of this square, no other arc starts at $a$ or ends at $b$. Complete a directed cycle by the path $b\to c\to d\to a$ through new vertices. The opposite arc $c\to d$ has the same freedom, so this operation iterates along every straight string.

## 4   A unique minimal obstruction

**Theorem 3.** For the graph $G$ of Section 2, an induced subgraph on $X$ is nonrepresentable exactly when $C\subseteq X$, where

$$ C=\{0,1,2,3,4,5,6,7,8,10,11,12\}. $$

In particular $G[C]$ is forbidden, and exactly $2^5=32$ vertex sets induce nonrepresentable graphs.

**Why the obstruction persists.** First suppose that $G[C]$ has a representation. As before, the square on $3,0,1,2$ is cyclic. At vertex 3 it gives a turn. Each of the vertices $8,10,12$ is nonadjacent to both neighbors of 3 on this square. Hence its arc shares neither head nor tail with the arc at 3.

Each of $8,10,12$ has a common neighbor 7 with 3. The three paths through 7 are turns. After reversing all arcs if needed, we obtain

$$3\to7,\qquad 7\to8,\quad 7\to10,\quad 7\to12.$$

In particular 10 and 12 have the same tail. Any arc adjacent to both must end at that tail. Otherwise it starts at both their heads, forcing identical arcs. Thus 11 points to 8 as well, contradicting their nonadjacency. By heredity every induced subgraph containing $C$ is nonrepresentable.

**Sufficiency of the checks.** For each $i\in C$, the table in Section 5 represents the entire graph $G-i$. Every vertex set omitting some $i\in C$ therefore induces a representable graph. This proves Theorem 3 and uniqueness of the vertex set inducing a forbidden subgraph.

## 5   Directed representations after a deletion

Row $i$ lists the sixteen arcs of a directed graph, in increasing order of the vertices $0,\ldots,16$ with $i$ omitted. Each letter is a vertex of that directed graph. The pair AB means the arc from A to B.

| Omit | Sixteen arcs in order |
|---|---|
| 0 | `AB BC CD BE EF EG DH ID DJ HK LH HM LN OL PL QL` |
| 1 | `AB CB BD AE FA GA DH ID DJ HK LH HM LN OL PL QL` |
| 2 | `AB BC DA EB BF BG HD DI JD KH HL MH NL LO LP LQ` |
| 3 | `AB BC CD EB BF BG HI IJ JK LH HM NH OM MP MQ MR` |
| 4 | `AB BC DB BE FA GA EH IE EJ HK LH HM LN OL PL QL` |
| 5 | `AB BC DB BE CF FA EG HE EI GJ KG GL KM NK OK PK` |
| 6 | `AB BC DB BE CF FA EG HE EI GJ KG GL KM NK OK PK` |
| 7 | `AB BC CD DA EB BF BG HI AH JK KL MK NL LO LP LQ` |
| 8 | `AB BC CD DA EB BF BG AH AI HJ KH HL KM NK OK PK` |
| 10 | `AB BC CD DA EB BF BG AH HI ID JK HJ LK KM KN KO` |
| 11 | `AB BC CD DA EB BF BG AH HI ID HJ HK LM MN MO MP` |
| 12 | `AB BC CD DA EB BF BG AH HI ID HJ JK LK KM KN KO` |

For example, after deleting 8, arcs DA and AH correspond to 3 and 7. The last letter of DA matches the first of AH, giving their edge. The arcs at 3 and 10 are DA and HJ, which have no such match in either direction.

In every row each pair has different letters and no unordered pair is repeated. Comparing the second letter of each pair with the first of every other pair, in both orders, gives exactly the edges specified in Section 2 after the deletion. This is a finite certificate requiring no search to verify.

## 6   Formal verification and scope

**Definitions.** The Lean predicate `Squares.Line` uses a finite directed graph with asymmetric arc relation and a bijection onto all its arcs. Adjacency is an equivalence with a head-to-tail match in either order. The predicate `Squares.Forbidden` tests every proper induced embedding. No acyclicity condition is imposed on the directed graph. The earlier work [2] treated an acyclic setting.

**Theorems.** The result `Squares.counterexample` refutes the conjecture following Proposition 5.3 of [1]. A second formulation checks that the example is bipartite with no additional intersections. The contradiction concerns minimality. The nonrepresentability in Proposition 5.3 follows here from the induced obstruction.

The theorem `Squares.classification` gives the criterion of Section 3 for the recursive construction with two choices of initial joint and arbitrary bend flags. These parameters suffice because the two adjacent choices in a new square are exchanged by reflection fixing its incoming joint. Theorems `Squares.Example.critical` and `Squares.Example.unique` prove the complete induced subgraph test.

An independent program oriented possible meetings and merged required endpoints. Pruning by heredity reduced the search to 416 vertex sets. It recovered the same twelve-vertex obstruction. A search through December 19, 2026 found no previous resolution of the conjecture. Priority is uncertain.

### References

[1] V. Sivaraman and D. Slilaty. A characterization of line graphs of directed graphs. Journal of Combinatorial Mathematics and Combinatorial Computing 130 (2026), 19–32. [DOI](https://doi.org/10.61091/jcmcc130-02) · [Statement, p. 28](https://combinatorialpress.com/article/jcmcc/Volume%20130/a-characterization-of-line-graphs-of-directed-graphs.pdf#page=10).

[2] V. Sivaraman and D. Slilaty. Line graphs of directed graphs I. Transactions on Combinatorics 14(1) (2025), 1–10. [DOI](https://doi.org/10.22108/toc.2023.137205.2057) · [Abstract](https://research.wright.edu/en/publications/line-graphs-of-directed-graphs-i/).
