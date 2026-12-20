# A guide to the counterexamples

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The [journal conjecture on p. 998](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2481#page=2) concerns all simple graphs of even order with an even number of possible labels at each vertex. The initial labeling is arbitrary, the target is zero, and a press adds one in the closed neighborhood. `Lights.press` and `Lights.Play` formalize this action, while `execute` realizes every vector over the residue ring by nonnegative press counts.

## Construction and obstruction

For $t\ge0$ put $n=12+2t$. Delete the following edges from the complete graph on $0,\ldots,n-1$.

- The edge $01$, the two edges from 0 to $2,3$ and the three edges from 1 to $4,5,6$.
- The five edges from $i$ to $i+5$ for $2\le i\le6$.
- The edges from $12+2j$ to $13+2j$ for $0\le j<t$.

Let $S$ be the sum of all press counts $x_i$ modulo $\ell$. The change at a vertex is $S$ minus its open-neighborhood sum in the deleted graph. If the latter sums are all $s$, then the twelve counts on the tree are

$$s(-2,-1,1,1,1,1,1,3,3,2,2,2).$$

Every other count equals $s$, so $S=(n+2)s$. Zero change gives $s=S$. If $n+1$ is coprime to $\ell$, all counts vanish and the finite change map is injective, hence surjective. Conversely, a constant change of one gives $s=S-1$ and $(n+1)s=1$. This proves the criterion. For $n=16$ the modulus $30030$ yields the finite counterexample.

## The prime sequence

Let $n=p-1$ for a prime $p\ge17$, $\ell=n!$. The first qualifying index in Conjecture 1 is $n/2-1$. The prediction removes $n-1$ edges and our example removes $n/2+5$. It works since $p$ is coprime to $n!$. The error is at least $n/2-6$ and therefore unbounded. An always winnable graph has at most one universal vertex, as two such labels could never lose an initial difference. Its complement thus has at least $n/2$ edges.

## Shape obstruction

Let the deleted graph have $e$ edges and suppose every vertex has degree one or is adjacent to a leaf. For a constant change of one, each vertex $v$ of degree different from one has $x_v=s$ by the equation at a neighboring leaf. Summing $d_vx_v+s=x_v+d_vs$ over all vertices gives $(2n-2e-1)s=1$. For $e\le n-2$ this coefficient lies between three and $n-1$, so it divides $n!$ and cannot be invertible. Thus no complement of a pendant graph can attain the maximum on this prime sequence.
