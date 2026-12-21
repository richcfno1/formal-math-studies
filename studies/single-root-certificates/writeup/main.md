# Single-root tests characterize stable-family inequalities

## 1. Three equivalent tests

Let $V$ be finite. Let $C$ be an extensive, monotone, idempotent map on $2^V$. Its fixed sets form an intersection-closed family $F$ containing $V$. Equivalently, $C(s)$ is the intersection of the rows in $F$ containing $s$. Write $s+i$ for adjoining $i$ and $s-i$ for deleting it.

Fix real weights $\ell_i\ge 0$. Write $\ell(s)=\sum_{i\in s}\ell_i$ and

$$
 b(s)=2\ell(s)-\ell(V),\qquad
 E_j=\{s\subseteq V-j:j\in C(s)\}.
$$

The event $E_j$ is increasing in the cube on $V-j$. For any family $B$ put $\partial_B(t)=\{i\in t:t-i\notin B\}$.

**Theorem.** The following three conditions on the same vector $\ell$ are equivalent.

1. For every intersection-closed $H\subseteq 2^V$ with $x\cap y\in H$ whenever $x\in H$ and $y\in F$,
   $$\sum_{x\in H} b(x)\le 0. \tag{S}$$
2. For every $j$ and every $A\subseteq E_j$ increasing in $2^{V-j}$,
   $$\sum_{t\in A} b(t)\ge 0. \tag{U}$$
3. For every $j$ and every $B\subseteq E_j$,
   $$\ell_j|B|\le \sum_{t\in B}\ell(\partial_B(t)). \tag{C}$$

These are the Lean propositions `StableCheck`, `Tests` and `Cuts`. The final statements are `single_root_iff`, `tests_iff_cuts` and `stable_iff_cuts` in [Main.lean](../lean/Main.lean). Lean uses a linear order on the finite type. No compatibility with the weights is assumed. All sums allow empty families. The theorem also holds when $V$ is empty or the weights vanish.

**Why one root?** Take the family of complements $\mathcal A=\{V\setminus x:x\in F\}$. The sets corresponding to $A$ all contain $j$. With any such set, every subset still containing $j$ is also present. No such set contains a member of $\mathcal A$ containing $j$. Indeed $t\in E_j$ means precisely that $t$ meets each member of $\mathcal A$ containing $j$, with $t\subseteq V-j$. Thus one distinguished point describes a whole family of deletions from the union cube.

**Necessity.** Take $H=2^V\setminus A$. If two of its rows intersect in $A$, at least one omits $j$ and hence belongs to $A$ by upward closure. This is impossible. Since $A$ contains no closed row, $F\subseteq H$, giving stability as well. As $\sum_{s\subseteq V} b(s)=0$ by complementation, (S) yields (U).

## 2. From upper families to directed edges

Work on $W=V-j$. For a nonnegative function $f$ supported on $E_j$ define

$$
 \Delta_i(f)=\sum_{s\subseteq W-i}\big(f(s+i)-f(s)\big)_+.
$$

We first show that (U) implies

$$
 \ell_j\sum_{s\subseteq W}f(s)
 \le \sum_{i\in W}\ell_i\Delta_i(f). \tag{1}
$$

In one direction of the cube apply the same map to every pair of values, lower endpoint first,

$$
 P(x,y)=\big(\min(x,(x+y)/2),\ \max(y,(x+y)/2)\big).
$$

An inverted pair becomes constant. This preserves mass, nonnegativity and support in the increasing event. It preserves the positive difference in the chosen direction. The map is coordinatewise monotone, so previously obtained monotonicity persists. For two pairs $u,v$, putting $z=u\vee v$ coordinatewise gives

$$
 \sum_k(P_k(u)-P_k(v))_+
 \le\sum_k(P_k(z)-P_k(v))
 =\sum_k(u_k-v_k)_+.
$$

Applied on each square, this says no other $\Delta_i$ increases. After one pass we have an increasing function $g$ of the same total mass. Each positive superlevel set is eligible for (U), so $\sum_s g(s)b(s)\ge0$ by summing its layers. Pairing the endpoints of each edge gives

$$
 \sum_{i\in W}\ell_i\Delta_i(g)
 =\sum_{s\subseteq W}g(s)b(s)+\ell_j\sum_{s\subseteq W}g(s).
$$

This proves (1). Taking $f=1_B$ gives (C). Conversely, for increasing $A$ the last identity with $g=1_A$ turns (C) directly into (U).

For a nonnegative decreasing function $w$ on the full cube use $f=w1_{E_j}$. A positive jump can occur only on entering $E_j$, where it is the value at the upper endpoint. Hence

$$
 \ell_j\sum_{t\in E_j} w(t)
 \le \sum_{t\in E_j}w(t)\ell(\partial_{E_j}(t)). \tag{2}
$$

See `pair_contract`, `smooth`, `layer_bound`, `jump_score` and `root_boundary`.

## 3. Distributing mass over generators

Let $a$ be any nonnegative decreasing function on $2^V$. Distribute the mass of a closed row equally over its generators,

$$
 m(x)=|\{s:C(s)=x\}|,\qquad w(s)=a(C(s))/m(C(s)).
$$

Every denominator is positive because $C(s)$ generates itself. For closed $y\subseteq x$ the map $u\mapsto u\cup(x\setminus y)$ sends generators of $y$ injectively to generators of $x$. Intersect the result with $y$ to recover $u$. Thus $m(y)\le m(x)$ and $w$ is decreasing.

For $i\notin s$ write $y=C(s)$, $x=C(s+i)$, $D=x\setminus(y+i)$ and $d(s,i)=|D|$. The key estimate for a fixed direction is

$$
 2\sum_{s\subseteq V-i} w(s+i)d(s,i)
 \le \sum_{s\subseteq V-i}\big(w(s)-w(s+i)\big). \tag{3}
$$

We prove the following local version, with brackets denoting indicators,

$$
 (2d(s,i)+1)w(s+i)+[i\notin y,\ y+i\in F]w(s)
 \le w(s)+[x-i\in F]w(s+i). \tag{4}
$$

If $i\in y$ then $y=x$ and $d=0$. If $i\notin y$ and $y+i$ is closed then $x=y+i$ and both sides coincide. In the remaining case each generator $u$ of $y$ gives $2^d$ generators $u\cup\{i\}\cup T$ of $x$ for $T\subseteq D$, since $C(y+i)=x$. If $x-i$ is nonclosed, its closure is $x$. Then $u\cup D$ is an additional generator omitting $i$. All these generators are distinct by intersection with $y$ and its complement. Hence

$$
 m(x)\ge (2^d+[x-i\notin F])m(y)
 \ge (2d+[x-i\notin F])m(y).
$$

Since $a(x)\le a(y)$ this proves (4).

Sum (4) over the edges in direction $i$. The last term on the right sums to $\sum a(x)$ over closed $x$ containing $i$ with $x-i$ closed. Every generator of such $x$ contains $i$, as a subset of $x-i$ can only generate a subset of $x-i$. The extra term on the left sums to $\sum a(x-i)$ over precisely the same rows. This dominates the right contribution. Cancellation gives (3). The corresponding steps are `fresh_product`, `cell_increase`, `local_density`, `reserve_le` and `edge_estimate`.

## 4. Sufficiency

Sum (2) over $j$. A term $\ell_i w(s+i)$ on the right occurs once for each $j$ newly forced by adding $i$ to $s$, excluding $i$ itself. There are exactly $d(s,i)$ such points. Combining the resulting sum with (3) multiplied by $\ell_i$ and summed over $i$ yields

$$
 2\sum_j\ell_j\sum_{t\in E_j} w(t)
 \le \sum_i\ell_i\sum_{s\subseteq V-i}(w(s)-w(s+i)).
$$

The left side counts the extra score from closure. The right side equals $-\sum_s w(s)b(s)$ by pairing opposite endpoints. It follows that

$$
 \sum_{x\in F}a(x)b(x)=\sum_{s\subseteq V} w(s)b(C(s))\le 0. \tag{5}
$$

See `pivot_swap`, `expand_score`, `density_sum` and `weighted_rows`.

Now let $H$ be any family in (S). Adjoin its members to $F$. The union $F\cup H$ is intersection-closed by stability and its closure is

$$
 C'(s)=C(s)\cap\bigcap_{x\in H,\ s\subseteq x}x.
$$

All forcing events can only shrink, so (U) is inherited. Take $a$ to be the indicator of the downset generated by $H$. Within $F\cup H$ it selects precisely $H$, since a closed row below a member of $H$ is its intersection with that member. Applying (5) to $C'$ and $a$ proves (S). This argument works also for empty $H$. See `refine_tests`, `refine_cut` and `sufficient_from_decr`.

## 5. Consequences outside the Lean statements

**Frankl-completeness.** Suppose $\mathcal A$ is union-closed, contains the empty set and has union $V\ne\varnothing$. Take $F$ to be its family of complements. A nonzero vector as above can be normalized to sum to one. In a union-closed extension of $\mathcal A$, group the rows according to their exact pattern outside $V$. Within each group, take the complements of the inside parts in $V$. These form an eligible $H$ in (S). Summing (S) over the disjoint groups gives average weight at least one half on the union side. Thus some original point is abundant in the extension. The point may depend on the extension.

The converse for existence of a vector is the external weight theorem of [Poonen, Theorem 1](https://doi.org/10.1016/0097-3165(92)90068-6), with [the author's correction](https://math.mit.edu/~poonen/papers/errata.pdf#page=2), also stated in [Pulaj, Theorem 1](https://arxiv.org/pdf/1702.05947#page=4). This stronger property concerning every extension is called Frankl-completeness. A family may fail it and still have an abundant point in its own ground set.

**Flow test.** Fix $j$. Use the vertices of $E_j$, a source and a sink. Send an arc of capacity $\ell_j$ from the source to each vertex $t$. For each $i\in t$ send an arc of capacity $\ell_i$ from $t$ to $t-i$, redirecting it to the sink if $t-i\notin E_j$. For source side $B$ among the event vertices the cut capacity is

$$
 \ell_j(|E_j|-|B|)+\sum_{t\in B}\ell(\partial_B(t)).
$$

Thus (C) says that a maximum flow can saturate all source arcs, by max-flow min-cut. With $n=|V|$ the $n$ networks together use $O(n^2 2^n)$ arcs. To search for weights one can use all flows as variables, imposing capacity and conservation constraints with a common normalized vector. This is polynomial in the size of the explicit cube.

**One witness per point for infeasibility.** Suppose $n>0$. For each $j$ and nonempty increasing $A\subseteq E_j$ define a nonnegative row

$$
 p(j,A)_i=\frac{|\{t\in A:i\in\partial_A(t)\}|}{|A|}.
$$

In particular $p(j,A)_j=0$. For such $A$, (U) is exactly $\ell_j\le p(j,A)\ell$ by the edge identity of Section 2. The normalized system is infeasible if and only if one can choose **one** such row for each $j$ to form a matrix $P$ of spectral radius less than one.

Indeed, for such a choice $\ell\le P\ell$ would imply $\ell\le P^k\ell\to0$, which rules out normalization. Conversely, form the cone generated by the vectors $p(j,A)-e_j$. If this cone misses the open negative orthant, separation gives a nonzero $\ell\ge0$ having nonnegative scalar product with every generator. This would yield normalized weights. Thus a strictly negative vector is a nonnegative combination of the generators. We can use at most $n$ of them. For any longer combination with positive coefficients take a linear dependence, orient it to have some positive coefficient and subtract the largest multiple that keeps all coefficients nonnegative. At least one term disappears.

Every coordinate must occur as a root, since only a row rooted at $j$ can be negative at $j$. There are therefore exactly $n$ terms and the coefficients give $c>0$ with $P^\top c<c$. Conjugating $P^\top$ by the diagonal matrix of $c$ gives row sums strictly less than one, proving the claim. The same argument works with arbitrary nonempty $B$ from (C). If an event is empty, the corresponding unit vector is feasible and there is no such selection.

## 6. A seven-point check

[Pulaj, Section 5, Propositions 11 and 12](https://arxiv.org/pdf/1702.05947#page=19) gives a counterexample to testing just the entire event at each point. Use the union family generated by the empty set and $23467,1234,1346,567,347$, writing strings for sets. The vector $\ell=(7,5,12,12,10,14,16)$ gives the seven full-event scores

$$
 (0,72,0,0,0,4,0).
$$

To check these numbers, take the subsets of $V-j$ that hit each listed generator containing $j$. Each member contributes $+1$ to the coefficient of each point present and $-1$ to each point absent. In particular, writing $\uparrow$ for upward closure in the reduced cube,

$$
 E_3=\uparrow\{4,17,267\},\qquad E_4=\uparrow\{3,17,267\}.
$$

Both contain 42 sets. Remove $267$ and $2567$ from each, leaving $A_3=\uparrow\{4,17\}$ and $A_4=\uparrow\{3,17\}$. The first score is

$$
 32(\ell_4-\ell_3)+8(\ell_1+\ell_7-\ell_3-\ell_4)=-8.
$$

The second exchanges $3,4$ and also equals $-8$. Equivalently the two cuts each have boundary weight $472$ against a demand of $480$.

The average of these two rows is the extra inequality used in Proposition 12. To see directly that **no** normalized vector works, combine the score rows of $E_1,E_2,(A_3+A_4)/2,E_5,E_6,E_7$ with coefficients $19,2,109,16,20,40$, respectively, where the average means the average of the two score rows. This gives

$$
 (-4,-12,-4,-4,-28,-4,-8).
$$

Thus one proper upper family per affected point already suffices to exclude every nonzero nonnegative vector in this example.

## 7. Scope and connections

[Morris, Section 7](https://arxiv.org/pdf/math/0702348#page=18) and [Pulaj, Questions 1 and 2](https://arxiv.org/pdf/1702.05947#page=17) discuss the limits of using one prescribed test per point. Here all upper subfamilies are allowed. [Long, Theorems 1 and 2](https://hexagonmath.org/pdf/2612.01186v1) gives an incidence criterion in the linear case and a sufficient condition allowing more general intersections. Our equivalence allows arbitrary intersections, at the cost of networks built from the subset cube.

The closure conventions, cube splitting and restriction to stable families are adapted from [the uniform closure study](https://github.com/richcfno1/formal-math-studies/pull/144). Here every generator of the same row gets equal mass. The two extra terms in (4) permit a separate estimate in each direction even when the point weights differ.

Sections 1–4 describe the Lean proof. The external characterization, algorithm, spectral argument and example in Sections 5–6 are mathematical explanations. The study establishes a criterion for a stronger extension property and leaves the general Frankl conjecture unresolved.
