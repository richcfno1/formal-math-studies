# Induced paths in an alternating blow-up

Fix $k=2r-1\ge5$. Replace the vertices of $C_{2r}$ by independent sets of sizes $s_i$ and join consecutive parts completely. There are $\sum_i s_i s_{i+1}$ edges. The induced paths of order $k$ are counted by

$$\sum_{a=0}^{2r-1}\prod_{i\ne a}s_i.$$

Two vertices of the same part have identical open neighborhoods in any induced subgraph containing them both. No two vertices on a path of order at least four have this property. Thus the copy misses exactly one part and uses one vertex of every other part. Conversely every such choice works.

With sizes $t,1$ alternating, the edge count is $2rt$ and the path count is $r(t+1)t^{r-1}$. The main term in [Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p17/pdf/#page=4) at the same budget is $4t^r$. Their ratio is at least $r/4>1$ if $k\ge9$. Since $t$ is arbitrary the conjectured ratio cannot converge to one. For arbitrary $m$ choose $t=\lfloor m/(2r)\rfloor$ and add an independent matching of $m-2rt$ edges. When $t=0$ the resulting lower bound is immediate.

For optimality in the family require all parts nonempty and at most $2rt$ edges. The cycle edges split into two perfect matchings. In the cheaper matching write $u_i,v_i$ for the paired sizes and $z_i=u_iv_i$. Then $\sum_i z_i\le rt$. Grouping the omitted parts by pair bounds the number of paths by

$$\sum_i (u_i+v_i)\prod_{j\ne i}z_j\le\sum_i(z_i+1)\prod_{j\ne i}z_j.$$

Increasing any entry strictly increases the right-hand side. If $x>t>y$ are two entries, replacing them with $x-1,y+1$ strictly increases it too. Indeed their product increases by $x-y-1>0$, their sum is unchanged and the two summands indexed by these entries together contain the factor $2xy+x+y$. Repeating the transfers decreases the sum of excesses above $t$ until all entries are at most $t$. The bound is therefore $r(t+1)t^{r-1}$ with equality requiring every $z_i=t$.

Equality makes both matchings cost $rt$, so the argument applies to each. In every adjacent pair $u_iv_i=t$ and $u_i+v_i=t+1$, forcing alternating sizes $t,1$. This proves optimality and uniqueness within the stated family.

See the [technical note](main.md).
