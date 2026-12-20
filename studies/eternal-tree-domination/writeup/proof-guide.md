# Tree guards and the order of play

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The [journal paper](https://doi.org/10.61091/ars163-03) asks on p. 47 whether $\gamma_k=E_k$ forces $E_k=\gamma_{\lfloor k/2\rfloor}$ on every tree for $k>2$. The [family definition](https://arxiv.org/pdf/2104.03835#page=4) is represented by `Family`, equivalently `Strategy`. The exact [list quantifiers on p. 31](https://combinatorialpress.com/article/ars/Volume%20163/eternal-distance-2-domination-in-trees.pdf#page=3) are represented by `Responses` and `Schedule`. Both allow repeated positions and arbitrary matchings at each move.

## Packing and movement

Use the tree four-point inequality. Starting at a deepest remaining vertex $b$, go up $k$ steps or to the root, whichever comes first. This position covers every remaining vertex within $2k$ of $b$ by the four-point inequality and maximal depth. Delete those vertices from consideration and repeat. The selected deepest points have disjoint radius-$k$ balls and the constructed cover has the same size as the packing.

At that size every covering position has exactly one guard in each ball. Suppose two successive covering positions occupy $x,y$ in a ball centered at $a$ and $d(x,y)>k$. Let $U$ consist of vertices $u$ with $d(a,u)>k$ and $d(x,u)<d(a,u)$. A move from $u$ into $v$ gives

$$d(x,v)+d(a,u)\le\max(d(x,a)+d(v,u),d(x,u)+d(v,a)).$$

Thus either $d(x,v)\le k$ or $v\in U$. In particular a move to a vertex outside the ball stays in $U$. Within each other ball, passing through its center shows that membership of $U$ is constant. The number of guards in $U$ must therefore stay fixed. Nobody in $U$ can reach $y$, so everyone there stays. The guard at $x$ also has to enter $U$, which is impossible.

All vertices can be attacked and any two can be attacked consecutively. Therefore at static equality the packing balls cover and have diameter at most $k$. Conversely, each ball with that property needs just one dedicated guard. A maximum packing for radius $h=\lfloor k/2\rfloor$ has at most one point per ball if $k$ is even. For odd $k$, any pair sharing a ball is at distance $k$, so at most one point from each bipartition class lies in the ball. The path of length $k$ attains the factor two.

## Known schedules

On a graph of diameter at most $3k$, suppose three guards initially cover at radius $k$ and each can reach every target in two moves. Assign the first attack to a reachable guard. Rotate in that order with the remaining two guards. Three moves are enough between any two assigned attacks for the same guard.

In `Uneven.net m k` two arms have length $k+1$ and $m+1$ arms have length $k$. Start at the hub and one step out on each long arm. The three-guard lemma applies for $k\ge2$. The two long tips and any short tip are a packing for radius $k$. The points at depth $k$ on all $m+3$ arms form a packing for radius $h$. Hence $\gamma_k=F_k=3$ and $\gamma_h\ge m+3$.
