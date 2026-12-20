# A local operation for the hitting time index

Start from a connected core $A$ with $d\ge 2$ vertices and total degree $M$. Add $b+1$ leaves at a vertex $o$, distinguish one of them as $w$, and move all other new leaves from $o$ to $w$. Put $R=M+2b+1$.

For a target in $A$, eliminating the new vertices from the first-step equations adds the same term $2b+2$ at $o$ in either graph. The mean hitting times between old vertices are unchanged. For a target outside $A$, the mean from $x$ in the core is the mean time from $x$ to $o$ in $A$ plus the mean from $o$ to the target. Summing the core Laplacian gives the latter term.

| Pair | First directed change | Reverse change | Number |
|---|---:|---:|---:|
| $x,w$ | $-2b$ | $2b$ | $d$ |
| $x,i$ | $M+1$ | $2b+1$ | $db$ |
| $w,i$ | $-1$ | $-R$ | $b$ |

Here $x$ belongs to the core and $i$ is a moved leaf. For $w,i$ the old maximum is $R+1$ and the new one is $R$. Two different moved leaves always have hitting time $R+1$ in both directions. Therefore the total increase is at least

$$-2bd+3db-b=b(d-1).$$

Taking a path on $d$ vertices as the core and $b=n-d-1$ proves the inequality step by step from the star to the path.

The [technical note](main.md) gives full details, including the probabilistic interpretation and convergence.
