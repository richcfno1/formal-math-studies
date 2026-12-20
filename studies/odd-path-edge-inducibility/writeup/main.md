# Induced paths of odd order and optimal cycle blow-ups

> Technical note for the Lean formalization. The main statement is [`OddPaths.counterexample`](../lean/Refutation.lean). This study has not undergone journal peer review.

**Result.** Wang, Zhao and Lu conjectured a leading constant for the maximum number of induced paths of odd order in graphs with a prescribed number of edges. We disprove their formula for every odd order at least nine. A blow-up of an even cycle gives a gain in the leading term by a factor of at least $(k+1)/8$ for paths on $k$ vertices. We count the paths exactly and characterize all maximizing size vectors among blow-ups of that cycle at each edge budget divisible by its length.

## 1   Main results

For a finite simple graph $G$, let $c(G,P_k)$ count the vertex subsets inducing a path on $k$ vertices. Write $\rho(P_k,m)$ for the maximum over graphs with $m$ edges. Conjecture 10 of [1] predicts, for each fixed odd $k\geq5$,

$$\rho(P_k,m)=(1+o(1))\,4\left(\frac{m}{k+1}\right)^{(k+1)/2}.\qquad (1)$$

**Theorem 1.** Put $k=2r-1$, $r\geq3$. For every integer $m\geq0$, with $t=\lfloor m/(2r)\rfloor$,

$$\rho(P_k,m)\geq r(t+1)t^{r-1}.\qquad (2)$$

For $m=2rt$ and $t\geq1$ the ratio to the main term in (1) is at least $r(1+1/t)/4$. Thus (1) fails for every $r\geq5$.

**Theorem 2.** Let $t\geq1$. Among blow-ups of $C_{2r}$ into nonempty independent parts with at most $2rt$ edges, the maximum number of induced copies of $P_{2r-1}$ is $r(t+1)t^{r-1}$. Equality requires the sizes to alternate between $1$ and $t$.

The argument gives an optimum inside this family. The unrestricted maximum may be larger.

## 2   A cycle with one missing part

Index the $k+1$ parts of a cycle blow-up by residues modulo $k+1$. Let their sizes be $s_0,\ldots,s_k$. Join every pair of vertices in consecutive parts, with no further edges. This gives $\sum_i s_i s_{i+1}$ edges.

**Lemma 3.** For $k\geq4$, the exact count is

$$c(G,P_k)=\sum_{a=0}^k\prod_{i\neq a}s_i.\qquad (3)$$

Two vertices in the same part have identical open neighborhoods in every induced subgraph containing them both. A path of order at least four has no such pair. To see this, number its vertices from zero and consider positions $i<j$. When $i>0$, position $i-1$ distinguishes the pair. When $i=0$, use position 1 unless $j=2$, in which case position 3 works.

An induced copy must therefore use $k$ distinct parts, omitting a unique part $a$. Conversely, one choice in each remaining part induces the path in cyclic order from $a+1$ to $a-1$. This counts each vertex set once, giving (3).

For instance, take alternating part sizes two and one on $C_{10}$. Omitting a singleton and choosing one vertex in each remaining part gives an induced $P_9$.

## 3   An infinite sequence of counterexamples

For $k=2r-1$, give all even parts size $t\geq1$ and all odd parts size one. Each of the $2r$ pairs of consecutive parts contributes $t$ edges. In (3), omission of a singleton gives $t^r$ choices, and omission of a part of size $t$ gives $t^{r-1}$ choices. There are $r$ positions of each parity. Hence

$$c(G,P_k)=rt^r+rt^{r-1}=r(t+1)t^{r-1}.\qquad (4)$$

For an arbitrary budget $m$, use $t=\lfloor m/(2r)\rfloor$. If $t=0$ the bound (2) is immediate. Otherwise add a matching of $m-2rt$ edges on new vertices. This preserves every previously counted induced subgraph, proving (2).

**The first contradiction.** For $k=9$ the cycle has ten parts. Compare the exact count (4) to the proposed main term at the same budget.

| $t$ | Edges | Copies in (4) | Main term $4t^5$ |
|---|---|---|---|
| 1 | 10 | 10 | 4 |
| 2 | 20 | 240 | 128 |
| 3 | 30 | 1,620 | 972 |
| 10 | 100 | 550,000 | 400,000 |

For all $r\geq5$ the comparison on the entire subsequence is

$$\frac{\rho(P_{2r-1},2rt)}{4t^r}\geq\frac{r}{4}\left(1+\frac{1}{t}\right)\geq\frac{5}{4}.$$

Arbitrarily large budgets satisfy this fixed gap from one. This proves Theorem 1. The gain comes from the $r$ possible singletons to omit. The omitted larger parts contribute only lower-order terms.

## 4   Balancing the products of paired parts

We prepare the inequality needed for Theorem 2. For positive integers $z_1,\ldots,z_r$ define

$$\Phi(z)=\sum_{i=1}^r(z_i+1)\prod_{j\neq i}z_j.\qquad (5)$$

**Lemma 4.** If $\sum_i z_i\leq rt$ then

$$\Phi(z)\leq r(t+1)t^{r-1}.\qquad (6)$$

Equality forces every entry to equal $t$.

If every entry is at most $t$, compare (5) term by term with the constant vector. Any strictly smaller entry makes at least its own summand strictly smaller.

Otherwise choose an entry $x>t$. The budget supplies another entry $y<t$. Replace these by $x-1$ and $y+1$. This preserves positivity and the sum. The product increases by

$$(x-1)(y+1)-xy=x-y-1>0.$$

In the terms of (5) indexed by other entries, the two changed factors occur together. Thus these terms cannot decrease. The two summands indexed by the changed entries together equal

$$(2xy+x+y)\prod_{j\ \mathrm{unchanged}}z_j.$$

They strictly increase because $x+y$ is fixed and all remaining entries are positive. The integer $\sum_i\max(z_i-t,0)$ decreases by one at every step. The process reaches the case already treated, proving (6) and its equality criterion.

The strict inequality for this operation will also rule out unequal edge products among the paired parts of a maximizing cycle.

## 5   The optimum and its equality cases

Split the cycle edges into the two perfect matchings of consecutive positions. In one matching write $u_i,v_i$ for the two part sizes of its $i$th pair and put $z_i=u_iv_i$. The two matching sums of the products add to the edge count. At least one matching therefore has $\sum_i z_i\leq rt$.

Group the terms of (3) according to the pair containing the omitted part. For each pair the combined contribution is

$$(u_i+v_i)\prod_{j\neq i}z_j\leq (z_i+1)\prod_{j\neq i}z_j.\qquad (7)$$

Indeed $(u_i-1)(v_i-1)\geq0$ since all parts are nonempty. Summing (7) for the chosen matching and applying Lemma 4 proves the upper bound. Formula (4) gives equality for the alternating sizes.

**Necessity.** Suppose the upper bound is attained. Lemma 4 forces all products in the chosen matching to be $t$. Its cost is exactly $rt$, leaving at most $rt$ for the other matching. The same argument now applies to the other matching.

All factors multiplying $u_i+v_i$ in (7) are positive, so equality requires $(u_i-1)(v_i-1)=0$ for every pair in both matchings. For every position $a$ this gives

$$\{s_a,s_{a+1}\}=\{1,t\}.\qquad (8)$$

For $t=1$ all parts are singletons. When $t>1$, the size at one position determines every subsequent size by alternation. This completes Theorem 2.

The nonempty-part assumption enters precisely in (7) and in the strictness argument. The counting formula (3) itself permits zero sizes.

## 6   Formal statement and checks

**The objective.** The Lean 4 representation stores one orientation of each unordered edge and recovers symmetric adjacency. Any irreflexive symmetric relation on a finite type can be represented by ordering its vertices. The induced-copy predicate requires an injective enumeration of the subset in which adjacency holds exactly between consecutive indices.

The maximum ranges over arbitrary finite vertex types. An induced path of order at least two uses only endpoints of edges, of which there are at most $2m$. Hence at most $2^{2m}$ vertex subsets are relevant, and a matching witnesses nonemptiness of the range. The code proves that the supremum is attained.

**Proof checks.** `OddPaths.exact_count` proves (3) by a bijection. The theorem `OddPaths.all_sizes` gives (2). Theorems `OddPaths.fails` and `OddPaths.counterexample` refute convergence of the ratio in (1) to one. The finite optimum and (8) are `OddPaths.alternating_best` and `OddPaths.alternating_only`.

A separate script checks (3) by testing connectivity and degrees for every selected vertex set in 3,159 small blow-ups. It also checks the optimum at four budgets.

**Scope.** The construction used to motivate [1, Conjecture 10] blows up a path. Our cycle construction leaves the cases $k=5,7$ undecided. The prior disproof mentioned at the end of [1] concerns paths of even order in Conjecture 9 and uses [2]. A search through December 19, 2026 found no previous resolution of Conjecture 10. Priority remains uncertain.

### References

[1] Y. Wang, X. Zhao and M. Lu. Edge Version of the Inducibility via the Entropy Method. Electronic Journal of Combinatorics 33(2) (2026), P2.17. [DOI](https://doi.org/10.37236/14422) · [Conjecture 10, p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p17/pdf/#page=4) · [Preprint, Conjecture 1.10](https://arxiv.org/abs/2509.17502).

[2] T.-W. Chao, A. Cohen Antonir, A. Li and H.-H. H. Yu. Edge inducibility via local directed graphs. [Preprint](https://arxiv.org/abs/2509.24064), 2025.
