# Proof guide for the revised scattering conjecture

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The formal target in [Source.lean](../lean/Source.lean) uses [the authors’ explicit restatement on page 165](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=7). The first display on [page 163](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=5) has empty ranges as printed. Both readings are recorded. The [definition on page 160](https://combinatorialpress.com/article/um/volume-126/neighbor-isolated-scattering-number-of-graphs.pdf#page=2) requires a nonempty survivor graph with every component complete, counting each such component once.

## Extending an arbitrary strategy

Write $T=V\setminus N[S]$ and let $a(T)$ count the nonisolated vertices in the induced subgraph on $T$. If some component is incomplete, choose an induced three-vertex path $x,y,z$. If $x$ has another neighbor $w$ besides $y$, select $x$. At least $x,y,w$ disappear and $z$ survives. Otherwise select $z$. The vertices $y,z$ disappear and $x$ becomes isolated.

In both cases $a(T)$ decreases by at least three. The number $c(T)$ of components never drops because each previous component keeps a representative and no components can merge. Iteration leaves a nonempty union of cliques after at most $|T|/3$ additional selections. The combined selections delete the same vertices as the sequential process. Thus for $s=\mathrm{NIS}(G)$,

$$3(c(T)-|S|-s)\le |T|.$$

Using $S=\varnothing$ gives $3\le3s+n$. For an optimal ordinary cut, the empty strategy is impossible in a connected noncomplete graph and at least two vertices are deleted. Thus for $v=\mathrm{VNS}(G)$,

$$0\le v-s\le\lfloor(n-2)/3\rfloor.$$

## Six-cycle examples

Let $G=K_b\vee m C_6$ with $b\ge1$ and $m\ge2$. Every legal selection avoids the universal clique and deletes it. Each cycle needs at least two selections to have only clique components left. After two distinct selections in a cycle the remaining vertices are pairwise adjacent. This yields $s\le m-2m=-m$. Selecting vertices zero and two on every cycle leaves vertex four on each and attains equality.

A single selection on the first cycle leaves $m$ components, giving $v\ge m-1$. Every ordinary cut removes the entire clique and at least three cycle vertices. The general bound gives $3(v+m)\le6m-3$, proving equality. For $b=1$ the gap meets the rounded universal bound.

## Consequences for the proposed lower bounds

For $n\ge31$ take $m=\lfloor(n-1)/6\rfloor$ and $b=n-6m$. Since $m\ge5$ and $1\le b\le6$, one has $n\le(m+1)^2$. Hence

$$-m<2-\lceil\sqrt n\rceil\le2-\lfloor\sqrt n\rfloor.$$

Every nonsquare such $n$ satisfies one of the authors’ two ranges on page 165. In particular the second fails at $31$ and the first at $37$. For squares, neither range is active, yet either numerical value is violated.

The same examples have $3(v-s)=6m-3\ge n-9$. Together with the universal upper bound this proves that the maximum gap divided by $n$ tends to $1/3$.
