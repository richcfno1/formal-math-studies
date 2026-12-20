# Dense winnable graphs for neighborhood Lights Out

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Keough and Parker conjectured a formula for the largest number of edges in a graph on which every initial labeling can be cleared. We give a graph with 16 vertices and 107 edges that works modulo 30,030. The formula predicts 105 edges. We construct an infinite family for which the error is unbounded. Each construction is within five edges of the true maximum. We also exclude all proposed extremal graphs on this family of parameters.

## 1   A graph described by its missing edges

Begin with a complete graph. Delete a tree on twelve vertices and a matching on the remaining vertices. The deleted tree has two adjacent central vertices. One has two branches of length two and the other has three.

**Example.** For 16 vertices the deleted matching has two edges, in addition to the eleven edges of the deleted tree.

**Theorem 1.** With $t$ matching edges, the game graph $G_t$ has order $n=12+2t$. For any modulus $\ell\geq2$, every initial labeling can be cleared exactly when

$$\gcd(n+1,\ell)=1.\qquad (1)$$

## 2   The game and the conjecture

All graphs are finite, simple and undirected. Each vertex carries an element of $\mathbb{Z}/\ell\mathbb{Z}$. A press at $u$ adds one at every vertex in the closed neighborhood $N[u]$. The aim is to reach the all-zero labeling. A graph is always winnable if this is possible from every starting position.

Write $M(n,\ell)$ for the maximum edge count among always winnable graphs of order $n$. A pendant graph is obtained from a base graph by adding a separate leaf adjacent to each base vertex.

**Conjecture 1 of [1].** For even $n,\ell\geq2$, let $k$ be the least nonnegative integer for which $\gcd(n-2k-1,\ell)=1$. The conjectured value is

$$P(n,k)=\binom{n}{2}-\left(\frac{n}{2}+k\right).\qquad (2)$$

The structural assertion says the extremal graphs are precisely the complements of pendant graphs with the specified edge count for the game graph. The case $k\leq3$ is established in [1]. The index $n/2-1$ always qualifies since then $n-2k-1=1$.

**The small example.** Take $n=16$ and $\ell=30030=2\cdot3\cdot5\cdot7\cdot11\cdot13$. The integers $15,13,11,9,7,5,3$ all have a factor in common with $\ell$, giving $k=7$ and $P(16,7)=105$.

The deleted graph in the 16-vertex example has 13 edges, so its complement has $120-13=107$. Since 17 is coprime to $\ell$, Theorem 1 disproves (2) as a formula for $M$. The example is outside both the verified range of indices and the minimum-degree range of [1]. The central vertex with three branches has four deleted neighbors, so its degree after taking the complement is eleven.

## 3   A single scalar obstruction

Let $H$ be the deleted graph and let $x_v$ be the press count at $v$, taken modulo $\ell$. Put $S=\sum_v x_v$. The change in the labeling at $v$ equals

$$S-\sum_{u\in N_H(v)}x_u.\qquad (3)$$

Indeed the closed neighborhood in the game graph omits exactly the open neighbors in $H$. Every vector of residues is realizable by taking nonnegative representatives. Presses commute, so the change map is surjective precisely when the graph is always winnable. Since this map is additive on a finite group, injectivity suffices.

**Proof of Theorem 1.** Suppose the open-neighborhood sums in $H$ all have a common value $s$. At leaves $7$ through $11$, these equations force $x_2,\ldots,x_6$ all to equal $s$. The equations at vertices 0 and 1 give $x_1=-s$ and $x_0=-2s$.

The vertices 2 and 3 now force $x_7=x_8=3s$. Vertices 4, 5 and 6 force $x_9=x_{10}=x_{11}=2s$. Thus the sum over the tree is $14s$. Each endpoint of every matching edge has value $s$, so

$$S=(14+2t)s=(n+2)s.\qquad (4)$$

If the change is zero, (3) gives $s=S$. Hence $(n+1)S=0$. Under (1), $S=0$, and all the individual values above vanish. This proves injectivity.

The calculation uses no division by two or three. This matters when the modulus is composite, since either residue could fail to be invertible.

Conversely, if a constant change of one is attainable, $s=S-1$. Equation (4) then yields $(n+1)(S-1)=1$. Thus $n+1$ is a unit modulo $\ell$, proving (1).

## 4   Unbounded error

**Theorem 2.** Let $p\geq17$ be prime. Set $n=p-1$, $\ell=n!$, $t=n/2-6$ and $k=n/2-1$. Then

$$P(n,k)+t=|E(G_t)|\leq M(n,\ell)\leq |E(G_t)|+5.\qquad (5)$$

**Proof.** Both parameters are even. For each $0\leq j<k$ the integer $n-2j-1$ lies between three and $n-1$ and divides $\ell$. Thus $k$ is the first qualifying index. Since $n+1=p$ is prime and exceeds $n$, it is coprime to $n!$. By Theorem 1 the constructed graph works.

The number of missing edges is $11+t=n/2+5$. Formula (2) subtracts $n-1$ edges. Their difference is $n/2-6=t$.

For the other inequality take any always winnable graph $G$ of even order $n$. Two isolated vertices of its complement would be universal in $G$. Their labels would always change together. If the initial labels differed, they could never both become zero.

Thus at least $n-1$ vertices have positive degree in the complement. The degree sum there is even, so it is at least $n$. Every always winnable graph of even order therefore misses at least $n/2$ edges. This proves the upper bound in (5).

For example at $p=29$ the prediction misses the construction by eight edges. Its error relative to the optimum is therefore between eight and thirteen.

Primes can be chosen arbitrarily large. The prediction error is consequently at least $t$ and at most $t+5$ along this sequence, and in particular has no finite upper bound.

## 5   Excluding the proposed extremal class

Say a graph $H$ satisfies the leaf condition if every vertex either has degree one or has a neighbor of degree one. Every pendant graph satisfies this condition.

**Theorem 3.** Suppose $H$ has order $n\geq2$, has $e$ edges and satisfies the leaf condition. If its complement is always winnable modulo $n!$, then $e\geq n-1$.

**Proof.** Take a press vector giving a constant change of one. Again write $S=\sum_v x_v$ and put $s=S-1$. By (3), every open-neighborhood sum in $H$ equals $s$.

For a vertex $v$ with degree $d_v\ne1$, the equation at a neighboring leaf forces $x_v=s$. Therefore, at all vertices including those of degree one,

$$d_v x_v+s=x_v+d_v s.\qquad (6)$$

The sum of all open-neighborhood sums is both $ns$ and $\sum_v d_v x_v$. Summing (6) gives $2ns=S+2es$, or

$$(2n-2e-1)s=1.\qquad (7)$$

If $e\leq n-2$, the integer coefficient in (7) is at least three. Since there are no isolated vertices, $2e\geq n$, so the coefficient is at most $n-1$. It divides $n!$ and cannot be a unit. This contradiction proves Theorem 3.

In Theorem 2 the constructed graph misses fewer than $n-1$ edges. Every extremal graph misses at most $n/2+5<n-1$ edges. Thus no extremal graph there is the complement of any pendant graph, even if we drop the proposed edge count from the structural condition.

## 6   An independent matrix check

The proof of Theorem 1 uses only the vertex equations. For a separate verification, `scripts/example.py` constructs a square integer matrix $A$ with ones on the diagonal and on adjacent pairs of the game graph. It computes the determinant by fraction-free elimination with exact integer divisions.

The table lists the first few prime parameters of Theorem 2. The column for the construction gives the number of edges of $G_t$. In these rows the absolute determinant is $n+1$, in agreement with (1).

| Order | Prediction | Construction |
|---|---|---|
| $16$ | $105$ | $107$ |
| $18$ | $136$ | $139$ |
| $22$ | $210$ | $215$ |
| $28$ | $351$ | $359$ |
| $30$ | $406$ | $415$ |
| $36$ | $595$ | $607$ |

**Executing moves.** On the 16-vertex example modulo 30,030 the program finds $\det A=-17$. For each standard basis labeling $e_i$, the press count for vertex $j$ is obtained from a cofactor,

$$x_j\equiv-(\det A)^{-1}(-1)^{i+j}\det A_{-i,-j}\ (\mathrm{mod}\ \ell).$$

Here $A_{-i,-j}$ deletes row $i$ and column $j$. The program performs each press separately on the closed neighborhood and checks that every final label is zero. By additivity these sixteen tests also give clearing sequences for arbitrary initial labels.

These finite checks do not determine the exact maximum. Theorem 2 gives a uniform interval of width five on its prime sequence.

## 7   Verification and scope

**Definitions.** In the Lean namespace `Lights`, the relation `Play` starts at the given labeling and appends a single press at each step. The theorem `winnable_iff` proves equivalence with surjectivity of the change map. The graph type is Mathlib’s `SimpleGraph`. The function `maximum` takes the supremum of all achievable edge counts at fixed order and modulus. Theorems `upper` and `attained` bound this set and ensure attainment whenever a witness exists.

**Results.** Theorem `Family.criterion` is Theorem 1. Theorems `estimate` and `unbounded` prove (5) and unbounded error. The predicate `Pendant` uses an arbitrary vertex bijection to a base graph with one new leaf per vertex. The results `supported_limit` and `nonpendant` prove the structural exclusion in Section 5.

The two parts of the journal conjecture fail separately by `count_false` and `shape_false`. The combined statement is refuted by `Lights.counterexample`. The explicit finite example is `example16`.

**Audit.** The matrix experiments were not premises of the proof.

A search through December 19, 2026 found no prior resolution of Conjecture 1. Priority remains uncertain. The exact general maximum remains undetermined here.

### References

[1] L. Keough and D. B. Parker. An extremal problem for the neighborhood Lights Out game. Discussiones Mathematicae Graph Theory 44 (2024), 997–1021. [DOI](https://doi.org/10.7151/dmgt.2481) · [Game and Conjecture 1, p. 998](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2481#page=2) · [Matrix formulation, p. 999](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2481#page=3). The [preprint](https://arxiv.org/pdf/1908.03649#page=2) numbers the statement 1.1.

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
