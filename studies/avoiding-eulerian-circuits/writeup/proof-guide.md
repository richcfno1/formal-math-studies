# A midpoint criterion for avoiding Eulerian circuits

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

[Problem 6.6](https://amc-journal.eu/index.php/amc/article/download/3220/2200#page=26) asks for non-bipartite doubly Eulerian graphs of minimum edge count on every even number $n\ge14$ of vertices, with $n+2$ edges.

**Lower bound.** A circuit on all edges, listed cyclically, contains every vertex. With at most $n+1$ edges either the list is a simple cycle or it has just one pair of equal entries. Take a closed segment between those entries, using the whole cycle in the first case. Its internal vertices have degree two. Starting at a vertex halfway around this segment, two avoiding tours would have to leave by opposite edges and keep going until they coincide or become adjacent.

**Construction.** Take $k=(n-4)/2$ and paths of lengths $2,5,k-1,k$ between $U,V$, disjoint except for those endpoints. There are $2k+6=n+2$ edges. The first two paths give an odd cycle. Suppose the starting point on path $D$ is $x$ edges from $U$ and $y$ from $V$, along the path, with $x\le y$. For the three other paths $A,B,C$ let $a,b,c$ be their lengths.

One tour first goes to $U$, then follows $A,B,C$, then returns from $V$. The other goes to $V$, follows $B,C,A$, and returns from $U$. With $M=x+y+a+b+c$, the sufficient conditions are

$$2y+2\le M,\quad 2(x+a)+2\le M,\quad |x+a-y|\ge2.$$

They separate the initial and final portions, the opposite traversals of $A$ and the parallel traversals of $B,C$. The two sets of arrival times at each hub are separated by at least two as well. For $D$ equal to the first path take $a=5$. For the second take $a=2$ if $x=0$ and $a=k$ otherwise. In the two remaining cases take $a=2$ if $|y-x-2|\ge2$ and $a=5$ otherwise. These choices meet all three inequalities.

**Necessity in general.** For an internal start the two tours $f,g$ leave in opposite directions. At $s=\lfloor M/2\rfloor$ one has $f(s)\ne g(M-s)$, since equality gives coincidence for even $M$ and adjacency for odd $M$. Comparing one tour with the reverse of the other first gives $y<s$. The two departures after $x$ steps toward the opposite hub use paths of lengths $a,a'$, both with arrival times separated by at least two from $y$. If the paths agree, comparison at the midpoint gives $x+a<s$. Otherwise choose the shorter, and use $2x+2a+2\le x+y+a+a'+2\le M$.

**Classification.** The [technical note](main.md) treats the hubs and reduces all interior tests to at most two candidates per path. The full equivalence is [formalized in Lean](../lean/Classification.lean).
