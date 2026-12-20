# An open and closed covering lemma

In a graph without isolated vertices, let $S$ be any set of vertices. We can find sets $A,B$ meeting all closed and open neighborhoods of the vertices in $S$, respectively, and a standard 2-packing $P\subseteq S$ with $|A|+|B|\le |S|+|P|$.

Remove pairs of vertices of $S$ with a common neighbor, putting the neighbor in both covers. When no such pair remains, the remaining induced graph has maximum degree at most one. For each isolated vertex put it in $A,P$ and any neighbor in $B$. For each edge put one endpoint in $A,P$ and both endpoints in $B$. The vertices in $P$ are nonadjacent and have no common neighbor even in the whole graph. The cost per removed pair, isolated vertex or residual edge is at most two, two or three, respectively.

Let $f$ be any quasi-total Roman dominating function. Take $D$ to be its twos, $J$ its ones adjacent to twos and $S$ its remaining ones. Then $D\cup A$ dominates and $D\cup J\cup B$ totally dominates. Hence
$$\gamma+\gamma_t\le 2|D|+|J|+|A|+|B|\le w(f)+|P|.$$
Minimizing over $f$ proves the [journal conjecture](https://doi.org/10.3390/math9212823) with the standard convention used in Lemma 2 there. If equality holds, every optimal $f$ has a maximum packing inside $S$.

If $G$ comes from attaching a leaf to each vertex of an isolate-free graph $H$ of order $n$, then $\rho(G)=\gamma(G)=\gamma_t(G)=n$ and $\gamma_{qtR}(G)=n+\gamma_t(H)$. For the weight formula use the transfer table in Section 5 of the [technical note](main.md). For $H=K_n$, this proves that the coefficient of the packing number cannot be reduced. For the path on $4m$ vertices the weight is $6m$. Under the conflicting printed condition requiring pairwise intersections of closed neighborhoods, the parameter equals four. The proposed inequality becomes $8m\le6m+4$ and fails by an unbounded margin.
