# How far can a fast chain be from a tour?

## 1. Two inverse questions

Let $P$ be an irreducible row-stochastic matrix on $n\ge 2$ states. Start at any state, independently sample a target from the stationary law, and stop at the first visit to it. A target equal to the start costs zero. The expected waiting time $K(P)$ is independent of the start. Write

$$
x=2K(P)-(n-1).
$$

A **tour** is a permutation $f$ consisting of a single cycle through all states. It is *supported* if each $p_i=P_{i,f(i)}$ is positive. Against this tour the total variation distance in row $i$ is $1-p_i$. Two natural losses are

$$
D(P,f)=\max_i(1-p_i),\qquad
A(P,f)=\sum_i\frac{1-p_i}{p_i}.
$$

Minimize $D$ over all tours and $A$ over supported tours. For a prescribed $x\in[0,1)$, how large can those minima be? Can **one and the same tour** satisfy both optimal guarantees? These are the questions formulated in this study.

For a quick example, let $n=5$ and $K=2.1$, so $x=1/5$. There is a tour along which every prescribed edge has probability at least $16/21$. Across all five rows the sum of the odds of deviating from the tour is at most $5/16$. A single shortcut of probability $5/21$ makes both estimates exact.

### Result

For every $n\ge2$ and every $0\le x<1$, the two sharp guarantees are

$$
\boxed{R_n(x)=\frac{nx}{n-1+x}},\qquad
\boxed{B_n(x)=\frac{nx}{(n-1)(1-x)}}.
$$

Every chain at that level has a supported tour with $D\le R_n(x)$ and $A\le B_n(x)$. At each level, one chain attains both bounds after optimization over tours. Equivalently, a proposed universal upper bound for a loss works precisely when it is at least the corresponding boxed value. The exact quantified statements are [minimax_tv and minimax_odds](../lean/Envelope.lean). The [random-target formulation](../lean/Main.lean) also proves $x\ge0$ and writes the tour condition using iterates.

The distinction between the two losses matters. A row-by-row bound only limits the worst error. The odds estimate implies $\sum_i(1-p_i)\le B_n(x)$ with no extra factor of $n$. Since $n/(n-1)\le2$, a fixed small $x$ forces the **sum** of the row errors to be small even when the chain has many states.

| Regime | Equality or recovery |
| --- | --- |
| $x=0$ | The chain follows a deterministic tour. |
| $0\le x<1$ | The optimal worst-row error reaches $R_n(x)$ precisely for a tour with a possible single random bypass, defined in Section 5. |
| $0\le x<1$, $n\ne3$ | The same characterization holds for the sum of odds. |
| $0<x<1$, $n=3$ | The odds problem also permits loopless chains supporting both orientations with equal odds. These occur exactly for $2/3\le x<1$. |
| $(2n-1)x<n-1$ | Taking the strict majority entry in each row recovers a tour. This strict threshold is best possible. |
| $x=1$, $n\ge3$, no supported tour | Irreducibility forces one pair of alternative states on the cycle, described in Section 8. |

The proofs use no reversibility, diagonalizability, aperiodicity or uniform stationary distribution. The [proof guide](proof-guide.md) proves the bridge from determinants and forests to the convergent sum of hitting-time tails. The rest of this note explains the quantitative argument.

## 2. A signed count of random mappings

Independently choose one successor at each vertex. A resulting map $g:V\to V$ has weight $w(g)=\prod_i P_{i,g(i)}$. This samples a whole map once. A repeated visit to a vertex in the map follows its fixed edge. The random mapping serves as a finite counting device for the determinant.

Call $i$ a root if every orbit of $g$ reaches $i$. Put $r(g)=\#\operatorname{roots}(g)$, and let $b(g)$ count **ordered** pairs of distinct vertices whose two-element set meets every orbit. The polynomial $\det(XI+I-P)$ has linear coefficient $\sum_g w(g)r(g)>0$ and quadratic coefficient $\tfrac12\sum_g w(g)b(g)$. Their ratio, quadratic over linear, is $K(P)$. Hence setting

$$
C_x(g)=b(g)-(n-1+x)r(g)
$$

gives the identity

$$
\sum_g w(g)C_x(g)=0. \tag{1}
$$

If $r>0$, the root set is the unique cycle and all trajectories enter it. A pair qualifies precisely when at least one of its endpoints is on that cycle. Counting ordered pairs gives $b=r(2n-r-1)$, so $C_x=r(n-r-x)$. If $r=0$, then $C_x=b\ge0$. Maps with several cycles must be retained here. For instance, the identity on two states has no root but contributes two ordered pairs.

At $x=0$ all the individual costs are nonnegative, which also gives the lower bound $2K\ge n-1$ by summation. At $x<1$ all non-tours satisfy $C_x(g)\ge (1-x)r(g)$, and a tour contributes $-nx$. Positivity of the linear coefficient now forces at least one supported tour. Denote their set by $\mathcal H$.

The formalization tests membership using nonempty forward-invariant sets. The [orbit equivalence](../lean/Reach.lean) justifies this choice. [Moments](../lean/Moments.lean) proves the signed identity, including the case $r=0$.

## 3. Recovering the altered row

Fix a supported tour $f$, a row $i$, and $j\ne f(i)$. Replace the edge at $i$ by $i\to j$ to get $g$. The new map has a root at $i$ because every original orbit reaches $i$ before the new edge can matter. The old target $f(i)$ now has no predecessor and cannot be a root. Thus $1\le r(g)\le n-1$.

The key fact is that **different triples $(f,i,j)$ give different maps**, even across different tours. To invert the change, identify the unique missing target and the unique target with two predecessors. The latter is $j$. One of its predecessors is $i$ and is a root. The other cannot be a root, since the map acts injectively on its cycle. Consequently the altered row can be read from $g$, and restoring its edge to the missing target recovers $f$.

The same reasoning handles a redirect to $i$ itself. The new cycle then has length one. Lean proves the injection as [change_inj](../lean/Mutation.lean) without choosing a cyclic labeling of the vertex set.

## 4. Charging the redirects

Write $r_{ij}$ for the length of the cycle created by the redirect from tour $f$. The new weight is $w(f)P_{ij}/p_i$. By the injection, these maps form a disjoint subfamily of the non-tours. Combining their costs with (1) gives

$$
\sum_{f\in\mathcal H}w(f)
\sum_i\sum_{j\ne f(i)}\frac{P_{ij}}{p_i}
r_{ij}(n-r_{ij}-x)
\ \le\ nx\sum_{f\in\mathcal H}w(f). \tag{2}
$$

There is a supported tour with inner sum at most $nx$. This [edge-dependent estimate](../lean/Weighted.lean) keeps track of which states the changed cycle omits. For $1\le r\le n-1$,

$$
r(n-r-x)=(n-1)(1-x)+(r-1+x)(n-1-r). \tag{3}
$$

The second term is nonnegative. It is at least $x$ if $r\le n-2$. Only the bypass $j=f(f(i))$ can give $r=n-1$. Indeed $f(i)$ is missing, and its former successor needs an incoming edge from a root. The only possible provider is the altered row.

If $A_{\rm other}$ sums $P_{ij}/p_i$ over targets other than $f(i)$ and $f(f(i))$, the selected tour therefore satisfies

$$
(n-1)(1-x)A(P,f)+x A_{\rm other}(P,f)\le nx. \tag{4}
$$

Dropping the extra term gives $A\le B_n(x)$. Every summand is nonnegative. Solving $(1-p_i)/p_i\le B_n(x)$ yields $1-p_i\le R_n(x)$ for each row of this very tour. This completes the joint upper bound. The selection and mass accounting appear in [Charging](../lean/Charging.lean) and [Odds](../lean/Odds.lean).

## 5. A sharp family and a recovery threshold

Follow a fixed tour except at a single row $i$. There, choose $f(i)$ with probability $1-q$ and $f(f(i))$ with probability $q$, for $0\le q<1$. For $n=2$ the bypass is a self-loop. The whole tour still has positive probability, so the chain is irreducible.

The two possible mappings have $n$ and $n-1$ roots respectively, and both have $n(n-1)$ ordered pairs. Hence

$$
2K=\frac{n(n-1)}{n-q},\qquad x=\frac{(n-1)q}{n-q}.
$$

Choosing $q=R_n(x)$ realizes any prescribed $x\in[0,1)$. The original tour is the only supported one. Its two losses are $q$ and $q/(1-q)$, giving exactly the claimed sharpness. An unsupported tour has worst-row loss one and cannot improve the first answer. See [Sharp](../lean/Sharp.lean) and [Profile](../lean/Profile.lean).

When $(2n-1)x<n-1$, the radius is strictly below $1/2$. The tour is then recoverable by reading off the strict majority of each row. A row cannot have two such entries. There may still be other tours of positive weight. Setting $q=1/2$ in the sharp family gives a tied row at the boundary.

## 6. Rigidity at equality

Suppose $0<x<1$ and the minimum of $A$ over supported tours equals $B_n(x)$. The proof of (2) then forces both of the following conclusions.

1. **Each positive redirect must be a bypass.** Every supported tour has odds at least $B_n(x)$. The lower estimate from (3), summed over those tours with positive weights, already uses the entire right side of (2). Equality therefore holds term by term for each positive redirect. Since $r-1+x>0$, equation (3) forces $r=n-1$.
2. **Each positive-weight non-tour of positive cost must be a single redirect of a supported tour.** Otherwise its omitted cost would make (2) strict. In particular this applies whenever the non-tour has a root.

These implications are [tight_steps and tight_coverage](../lean/Saturation.lean).

If two distinct supported tours $f,g$ exist, each uses only the successor or second successor of the other at every row. At a disagreement $g(i)=f^2(i)$, injectivity forces $g(f(i))=f^3(i)$ and then $g(f^2(i))=f^4(i)$. Applying the reverse restriction at $i$ gives $f(i)=g^2(i)=f^4(i)$. Thus $f^3(i)=i$. A single cycle of length $n\ge2$ satisfying this condition has $n=3$.

If there is just one supported tour, suppose two distinct rows have positive bypass probabilities. Redirect both. The resulting positive-weight map differs in two places from the only supported tour. For $n\ge3$ it still has a root. To see this, choose the order of the changes so that the first does not skip the vertex of the second change. Such an order exists because the two vertices cannot form a two-cycle under $f$. The second vertex is a root after the first change, and changing a root's own edge preserves that root. For $n=2$ the two changes give the identity map with positive two-root cost. Either way the second conclusion fails. This proves the necessity of a single bypass outside the triangle exception. The sharp family proves sufficiency. See [TwoBypass](../lean/TwoBypass.lean) and [Rigidity](../lean/Rigidity.lean).

For the worst-row problem, if the optimum reaches $R_n(x)$, every supported tour has some row whose odds are at least $B_n(x)$. Choose a tour satisfying the odds upper bound. All odds outside that row vanish, and equality in the sum follows. The first conclusion above forces the exceptional row to be a bypass even if $n=3$. If $x=0$, the upper estimate forces every selected edge to have probability one. These cases are included in [worst_iff](../lean/Radius.lean).

## 7. The three-state exception

Label the states $0,1,2$. There are just two tours, the forward and backward orientations. If both are supported at equality, Section 6 forces the diagonal to vanish. Each tour then attains the same odds by equality in the weighted average. Conversely assume a zero diagonal and positive weights $w_+,w_-$ for the two tours. Put $s=w_++w_-$.

All six other loopless maps are one-edge changes from exactly one tour. They have two roots while the tours have three. All eight maps have six ordered pairs. Thus

$$
2K=\frac{6}{2+s},\qquad w_+A_+ + w_-A_-=1-s.
$$

When $A_+=A_-$ their common value is $(1-s)/s=B_3(x)$, proving sufficiency. [TriangleClass](../lean/TriangleClass.lean) proves the equivalence for positive $x$ on the labeled state space.

Each row contributes reciprocal positive odds to the two sums. Their sum in that row is at least two, with equality precisely for a fair split. Consequently the common value is at least three. This is equivalent to $x\ge2/3$, with equality only for the matrix having every off-diagonal entry equal to $1/2$.

The following family realizes **every** level in $[2/3,1)$.

$$
P(p)=
\begin{pmatrix}
0&p&1-p\\
p&0&1-p\\
1/2&1/2&0
\end{pmatrix},\qquad 0<p\le1/2.
$$

It has equal odds and $s=p(1-p)$. For a requested $x$, take $s=6/(2+x)-2$ and $p=(1-\sqrt{1-4s})/2$. This family supplies witnesses. The full criterion is equality of the two odds sums together with the support and diagonal conditions. See [TriangleThreshold](../lean/TriangleThreshold.lean).

## 8. What happens at the support threshold?

For $x=1$ and no supported tour, (1) forces every positive-weight map with a root to have exactly $n-1$ roots. Suppose $n\ge3$ and the chain is irreducible. Choose such a map, let $C$ be its cycle, let $u$ be the missing state, and let $f$ be the successor on $C$.

A positive edge from $i\in C$ to another vertex in $C$ must already follow $f$. Otherwise changing that row preserves $i$ as a root but loses both $u$ and $f(i)$. A positive loop anywhere is also impossible, since a tree aimed at its vertex could be closed by that loop, leaving only one root. Irreducibility supplies an entrance $i\to u$ and an exit $u\to j$.

Such an entrance and exit must satisfy $j=f^2(i)$. In fact following the two edges instead of $i\to f(i)$ gives a rooted map. The cycle must omit exactly one state. Entering $f(i)$ directly from $u$ would give a tour, and rejoining later than $f^2(i)$ would omit too many vertices. The identity $j=f^2(i)$ forces both the entrance and exit to be unique, since $f$ permutes $C$.

Thus one row chooses between two states with strictly positive probabilities, both chosen states go to the same next state, and all other moves are deterministic along the cycle. Conversely, this construction always has $x=1$ and no supported tour. See [EndpointClass](../lean/EndpointClass.lean). The hypothesis excluding supported tours is essential. The result specializes the known longest-cycle equality theory.

## 9. Relationship to earlier work

- [Kirkland (2010)](https://doi.org/10.1016/j.laa.2010.07.016), Theorems 2.6 and 2.13 and Remark 2.14, bounds $K$ below by $(2n-k-1)/2$ for longest support cycle length $k$ and describes equality. This already gives the minimum, its deterministic minimizers and Hamiltonian support for $x<1$. The two-state class in Section 8 is the $k=n-1$ irreducible equality structure.
- [Kirkland (2014)](https://doi.org/10.13001/1081-3810.1624), Theorems 2.2 and 3.7, concerns optimization subject to a prescribed stationary vector. The objective here is the transition array itself.
- [Kirkland (2025)](https://doi.org/10.4153/S0008439524000419), Theorem 4.5, determines the minimal completion with a prescribed row. It already contains the single-row sharpness value. In its second branch an ordering gives the expression $\sum_{k=1}^n k(n-k)a_k/\sum_{k=1}^n k a_k$ for the doubled excess, where the $a_k$ are reordered row probabilities. For $x<1$ the first branch cannot be the minimum for a feasible chain. Applying (3) to the other $n-1$ terms forces $1-a_n\le R_n(x)$ for that prescribed row. Separate completions need not specify a common cycle. The injection in Section 3 couples all rows and controls their summed odds.
- [Pitman and Tang (2018)](https://doi.org/10.3150/16-BEJ916), Theorem 1.2 and Corollary 1.4, provide the directed forest identities. The [proof guide](proof-guide.md) explains the diagonal convention and our independent formal derivation. The related [Lean Kemeny project](https://github.com/karlesmarin/formalizations) treats constancy of the expectation.

The simultaneous bounds, the one-edit accounting behind (2), and the equality analysis for the two losses are the research focus here. The search recorded in [metadata](../metadata.json) located no equivalent joint result. This is an unreviewed technical note, and mathematical priority remains unverified.
