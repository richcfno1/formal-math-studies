# A missing-pair inequality

Let $G$ be a connected triangle-free graph. If $D=nm-\sum d_v^2$, then

$$n^4-16\sigma_t(G)=(n^2-8m)^2+16nD.$$

Each edge contributes $n-d_u-d_v\ge0$ to $D$. If every contribution is at least one, completing the square gives a loss of at least $n^2(2n-1)$. Otherwise a zero-contribution edge has disjoint neighborhoods covering all vertices. Its neighborhoods are independent.

For a bipartition with $h$ missing cross-pairs, charge each such pair the sum of its endpoint degrees. The total charge is exactly $D$. At a missing pair $(x,y)$ the two missing degrees sum to at most $h+1$, since that single pair is their only overlap. Consequently

$$D \ge h(n-1-h),\qquad D\ge 2h.$$

The second inequality follows from connectivity. They imply $D\ge 2(n-3)$ for $h\ge 2$. The exact costs for $h=0,1$ are $0,n-2$ respectively.

Minimize $(n^2-8(p(n-p)-k))^2+16nk(n-2)$ over integer $p$ with both parts at least $k+1$. At the change of sign the better of the two adjacent residuals has absolute value at most $4(n-3)$. Comparing the losses, with small orders handled directly, gives precisely the complete bipartite optimizers for $k=0$ and, after all complete bipartite graphs are excluded, the one-edge-deleted optimizers for $k=1$ when $n\ge10$.

The full argument, including small cases, attainment and strict comparisons, is in the [technical note](main.md).
