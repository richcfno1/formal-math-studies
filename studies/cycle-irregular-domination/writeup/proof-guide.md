# Perfect exact-distance covers of cycles

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

For [Conjecture 10 on p. 735](https://comb-opt.azaruniv.ac.ir/article_14870_c288dce3f5a09781bc4edd1e96a1ffce.pdf#page=19), set $N=4n$. The only useful labels are $0,\dots,2n$. The two extreme labels can each cover one vertex, all others two. The total capacity is $4n$. Every useful label must therefore occur, with no overlap. Extra labels larger than $2n$ may be deleted. The required data are distinct centers $y_j$ whose residues $y_j\pm j$ exhaust all vertices. The two signs agree for $j=0,2n$.

On $C_4$ the singleton contributions must be antipodal, forcing the same center. On $C_8$ draw a square on the four vertices of each parity. Labels 1 and 3 occupy edges and 2 occupies a diagonal. Edges on different squares block all diagonals. Disjoint edges on the same square are opposite, forcing the same center for 1 and 3.

For $3\le n\le23$, use [the small tables](../lean/Small.lean). For $n\ge24$ put $n=6q+24+r$ with $0\le r<6$. Use the corresponding [parameter table](../lean/Remainders.lean). A row with coefficients $c,y,a,j,t,k,s$ specifies

$$Y_i=cq+y+si,\qquad J_i=aq+j+2i,\qquad 0\le i<tq+k.$$

There are twelve rows with $s=\pm1$ and $t=1$. Their endpoint progressions have step of magnitude one on one side and three on the other. All other rows are singletons with $s=t=0$ and $k=1$. Read both signs on each row except for labels zero and $2n$ where only the plus sign is read.

The first and last terms of each progression are affine in $q$. Choose the period correction for each endpoint progression at $q=0$ and apply the same multiple of $N$ at every $q$. To check bounds, compare initial values and slopes. To check disjointness of two progressions, compare their extreme terms or verify disjoint residue classes modulo two or three. In the latter case the two steps and the difference of the first-term slopes are divisible by the modulus, while the first-term constants differ modulo it.

The checks succeed in all six tables. The label count is $12q+49+2r$, the endpoint count $24q+96+4r$. Thus all labels and all vertices are represented exactly once. In [Tables.lean](../lean/Tables.lean) the theorem `Cycles.sound` turns these arithmetic tests into the actual graph statement. [Result.lean](../lean/Result.lean) applies this proof to every size. The [technical note](main.md) includes all tables and the counts of pair comparisons.
