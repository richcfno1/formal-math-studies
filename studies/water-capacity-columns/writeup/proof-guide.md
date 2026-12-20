# Column capacity and its finite differences

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

For each map $[n]\to[n]$ the depth above a column is the smaller of the two side maxima minus the column height, truncated below at zero. The [conjecture on page 86](https://shahindp.com/Contrib_Math/v12/CM25_v12_pp82-88.pdf#page=5) concerns the sum of these depths over all maps.

1. Use zero-based positions $0,\ldots,N$. Allow an arbitrary finite alphabet of heights and any nonnegative weights invariant under permutations of positions. At a fixed threshold $d>0$, call a column a wall if it is at least $d$ taller than a specified pivot. Depth at least $d$ means that each side has a wall.
2. Let $A(r,k)$ count the mass of words with the first $r$ nonpivot positions required to be nonwalls and the last $k$ required to be walls. By exchangeability, any disjoint sets of these sizes give the same mass. Splitting the first unspecified position into two cases gives $A(r,k)=A(r+1,k)+A(r,k+1)$.
3. By inclusion and exclusion the mass $T(i)$ of depth at least $d$ at position $i$ is $c-A(i,0)-A(N-i,0)$ for a constant $c$. Repeated forward differencing yields

$$\Delta^k T(i)=(-1)^{k+1}A(i,k)-A(N-i-k,k),\qquad k\ge1.$$

Even differences are nonpositive. Odd differences have the sign of the direction toward the midpoint, allowing zero. For positive weights on all words and $d$ below the alphabet size, each admissible entry of $A$ is positive. The first difference is then positive precisely on the steps toward the midpoint. Sum over thresholds to recover the total depth.

For an increasing transform $u$, weight the threshold terms by $u(d)-u(d-1)$. Among positive-weight words and thresholds with positive increments, let $q$ be the smallest number of walls attainable subject to having at least two. For $2i+1<N$, strict increase holds exactly when $i+q\le N$, by the recurrence and exchangeability. If no such count exists every column is a maximum. See [the technical notes](main.md) for the exact tests at all orders.
