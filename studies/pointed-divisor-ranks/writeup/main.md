# What can the rank sequence see?

Consider three measurements on a finite graph. The first is the minimum degree needed to withstand $r$ chips of debt, wherever they are placed. The second counts the divisor classes that do so at minimum degree. The third fixes a divisor and observes how its rank changes as we add or remove chips at one vertex.

For a tree with every edge repeated $m$ times, the first measurement is symmetric in the number of vertices and $m$. The second can distinguish the two parameters already at rank two. The third sees exactly a multiset and one distinguished entry. All three facts follow from the same discrete concave function.

These notes explain the Lean proofs in the namespace `Bundle`. The questions below extend the uniform paths in [Aidun et al., §5](https://arxiv.org/pdf/2002.07753#page=13). They are formulated for this study. We use the convention immediately before Example 5.1 in that preprint, where $B_{n,e}$ has $n$ vertices and multiplicity $e$. The heading of Lemma 5.2 reverses the indices relative to the proof. Our degree result covers both readings by transposition. The orientation matters for class counts.

## 1. Model and statements

Let $G$ be a finite connected simple graph, $n=|V|\ge1$, and let $mG$ stand for the loopless multigraph obtained by giving each edge multiplicity $m\ge1$. Put

$$
g=(n-1)(m-1),\qquad b=|E(G)|-n+1.
$$

The genus of $mG$ is $g+mb$. In particular $g$ is the genus for a tree base. We keep $g$ fixed as a comparison quantity when the base contains cycles.

A divisor is an integer function $D$ on the vertices, with degree $d=\sum_iD_i$. It is effective if all entries are nonnegative. Write $e_i$ for a single chip at $i$. The base Laplacian is

$$
(Lf)_i=\sum_{j\sim i}(f_i-f_j).
$$

Two divisors are equivalent if their difference equals $mLf$ for some integral $f$. Thus a debt $E\ge0$ can be covered if $E\le D+mLf$ coordinatewise. This convention allows intermediate debt. Rank at least $r\ge0$ means that every effective $E$ of degree $r$ can be covered. The Lean definition `RankGE` quantifies over degrees at most $r$. Extending a smaller attack at any vertex proves equivalence in `rank_exact`. The rank is $-1$ when even the zero attack fails. The least degree attaining rank at least $r$ is $\gamma_r$.

### The minimum and its equality cases

Write $R=r+1$. Define a feasible pair to be an integer pair $1\le p\le n$, $1\le t\le m$ with $pt\ge R$. Put

$$
A=\max(\{0\}\cup\{(n-p)(m-t)\mid (p,t)\text{ feasible}\}),\qquad B=g+r-A.
$$

Then $\gamma_r(mG)\ge B$. Equality holds for every tree. For $r\ge1$ and $n\ge2$, equality holds precisely when the base is a tree or

$$
m\ge T(n,r)=n\lfloor R/2\rfloor+(R\bmod 2).
$$

In the latter range $B=nr$. On a connected base with a cycle the unique minimum class there is the class of the constant divisor $r$. These statements are `universal_lower`, `tree_gonality`, `equality_iff` and `constant_unique`.

### How many classes attain the minimum on a tree?

For $r<g$, sum over **all** maximizing pairs, putting $h=pt-R$ separately for each. The number is

$$
\sum_{(n-p)(m-t)=A}\binom{n+h-1}{h},
$$

where the pairs must be feasible. At $r\ge g$ the answer is $m^{n-1}$. We count classes on a labelled vertex set. We do not divide by graph automorphisms. The formal statement `minimum_and_count` uses the equivalent price-vector model of Section 2.

### Which measurements determine a class?

On a tree fix a vertex $w$ and a degree $d$. Sample $\operatorname{rk}(D+ze_w)$ only for the integers satisfying

$$
z\equiv0\text{ or }1\pmod m,\qquad 0\le d+z\le 2g-2.
$$

Two classes give the same samples if and only if their multisets of residues modulo $m$ agree and their residues at $w$ agree. The same criterion governs equality of their rank functions for **all** integer $z$. If $m\ge2$, a set of vertices determines every class of known degree, uniformly over degrees, exactly when it misses at most one vertex. Each observation changes only one vertex. This is `pointed_data`, `sample_complete` and `resolving_iff`.

## 2. From firing to a finite cost problem

### The integral image of the Laplacian

The sum of $Lf$ is always zero. On a tree, deleting an edge leaves two components. The indicator of one component has Laplacian $e_i-e_j$ for the boundary endpoints, up to sign. Summing along paths gives every unit difference. By choosing a root and grouping the remaining coefficients we obtain every degree-zero divisor.

The converse will matter for equality. Suppose $Lf=e_i-e_j$ for adjacent $i,j$, and write $u=f_i-f_j$. Delete that edge to get $H$. Then $L_H f=(1-u)(e_i-e_j)$. The energy identity gives

$$
\sum_{\{v,w\}\in E(H)}(f_v-f_w)^2
=\langle f,L_H f\rangle=u(1-u)\le0.
$$

The last inequality uses **integrality**. The remaining edge differences vanish, forcing $u=1$. The deletion separates the endpoints. If all degree-zero divisors are principal then every edge is a bridge, so the connected graph is a tree. See `bridge_of_send` and `lap_tree`. This also explains why working over a field here would lose the obstruction.

### Prices and packets

Use Euclidean division for signed entries. Put

$$
D_i=mq_i+c_i-1,\quad 1\le c_i\le m,\quad
p=1+\sum_iq_i,\quad d=m(p-1)+\sum_i c_i-n.
$$

We call $c_i$ a price, since removing $c_i$ chips first decreases the quotient at $i$. One unit of quotient decrease is called a packet. At fixed degree on a tree, the vector $c$ is a complete class invariant. Indeed, equal prices make the difference divisible by $m$, and the quotient difference has sum zero. Conversely firing preserves prices and degree. Any $n-1$ prices may be freely chosen. The degree fixes the remaining residue, and a multiple of $m$ at one vertex adjusts the degree exactly. Thus there are $m^{n-1}$ classes at every degree (`equivalent_iff`, `forget_bijective` and `price_count`).

The packet demand of an attack is $a_i=q_i-\lfloor(D_i-E_i)/m\rfloor\ge0$. Coverage is equivalent to $a_i\le q_i+(Lf)_i$ at every vertex. The cheapest way to demand at least $a_i$ packets costs

$$
F_i(a_i)=\max(0,m(a_i-1)+c_i).
$$

For any base graph, `packet_rank` quantifies over precisely the nonnegative integral vectors $a$ with $\sum_i F_i(a_i)\le r$. This change of quantifiers is exact. Each attack pays at least the cost of its demand, and buying the coordinate costs produces an attack with at least the indicated demand.

Ignoring the shape of the base gives the necessary condition $\sum_i a_i<p$ for every affordable demand. This is `FreeRank`. On a tree the condition suffices. Add unused capacity to one coordinate of $a$ until its degree equals that of $q$, then use the degree-zero image theorem. For a base with a cycle the same step can fail.

## 3. Solving the cost problem

Write $x_+=\max(0,x)$ and define

$$
S_D(t)=pt-\sum_i(t-c_i)_+,\qquad t=0,1,\ldots,m.
$$

For any nonnegative integer $a_i$, we have $F_i(a_i)\ge a_i t-(t-c_i)_+$. When $p\ge1$ the minimum cost of demanding $p$ packets therefore dominates every $S_D(t)$. Equality holds at some threshold.

* If $p\le n$, choose $t$ at the $p$-th smallest first price. Take every price strictly below $t$, fill exactly to $p$ among ties, and take no others. Every coordinate inequality is tight. The proof `packet_selection` uses two nested finite sets, avoiding any tie-breaking assumption.
* If $p>n$, take every first packet and place all extra packets at one vertex. The common marginal cost is $m$, so $t=m$ works.

When $p\le0$ the zero demand already fails the free test and the maximum score is zero. Thus on a tree, for every signed divisor,

$$
\operatorname{rk}(D)=\max_{0\le t\le m} S_D(t)-1.
$$

The terms `packet_duality`, `threshold` and `rankValue_iff` prove this without a rank oracle. On general connected bases the same numerical expression is an upper bound on rank. It can overestimate rank because the quotient demand might have the wrong class.

### Reflection before maximization

For $K_i=m\deg_G(i)-2$ the exact identity, even for a base with cycles, is

$$
S_D(t)-S_{K-D}(m-t)=d-g+1-2b(m-t).
$$

To see this, use temporary prices $m-c_i$ and quotients $\deg_G(i)-q_i-1$ for $K-D$. A zero temporary price is legitimate in the score because replacing $(q,0)$ by $(q-1,m)$ leaves $qt-(t-c)_+$ unchanged for $0\le t\le m$. The new quota is $n-p+2b$ by the degree sum formula. Substituting and using $(x)_+-(-x)_+=x$ gives the identity.

For a tree, all maximizing thresholds reflect bijectively, including ties. Taking maxima gives $\operatorname{rk}(D)-\operatorname{rk}(K-D)=d-g+1$. This is a proof of the tree-thickening case of [Baker–Norine, Theorem 1.12](https://arxiv.org/pdf/math/0608360#page=7). The stronger identity in `score_reflection_general` concerns the score function. For $t<m$ the vanishing of its correction detects trees among connected bases.

## 4. The degree identity and all minimizers

If the rank is at least $r$, choose a witnessing threshold $t$ with $S_D(t)\ge R$. Necessarily $p,t\ge1$ and $pt\ge R$. A direct rearrangement of the degree formula gives the key identity `degree_gap`.

$$
d-B=\big[A-(n-p)(m-t)\big]
      +\big[S_D(t)-R\big]+\sum_i(c_i-t)_+.
$$

All three terms are nonnegative. In the first bracket either $p\le n$ and the pair is feasible, or $p>n$ and the comparison area is nonpositive. The formula gives a quantitative statement even away from equality. With degree at most $B+\epsilon$, the area loss, score slack and excess price together are at most $\epsilon$.

Positive area is possible exactly when $R\le (n-1)(m-1)$, by taking $(n-1,m-1)$ and comparing with any pair strictly inside the box. At zero gain, `score_top` gives $S_D(m)=d-g+1$. Consequently at degree $g+r$ every tree class qualifies, even when no rectangle is feasible. The one-vertex case and $m=1$ both give degree $r$ and one class.

Suppose now $A>0$. For a maximizing feasible pair set $h=pt-R$. Then

$$
0\le h<\min(p,t).
$$

Otherwise decreasing one side by one preserves feasibility and strictly increases the opposite area. Positivity of $R$ rules out a zero side after the decrease. At the minimum all three losses vanish. Hence $c_i\le t$ and the numbers $x_i=t-c_i$ are nonnegative integers of total $h$. Conversely, take any weak composition of $h$ indexed by $V$. Each $x_i\le h<t$, so $c_i=t-x_i$ is a valid price. Put the entire quotient $p-1$ at any one vertex. The score is exactly $R$ and the degree is $B$.

There is no overlap when several pairs tie. At fixed degree the price vector determines $p$ from $d=m(p-1)+\sum c_i-n$. Since $A>0$ forces $p<n$, the equation $(n-p)(m-t)=A$ fixes $t$. Then all defects are known. This proves the disjoint parametrization `winnerEquiv`. The function `weakEquiv` identifies the labelled compositions with multisets of $h$ vertices. Stars and bars yields the stated count. In particular the count measures classes, even if a class contains many effective representatives.

### Example with a tie

For $n=m=r=4$, $g=9$ and $R=5$. The two maxima are $(2,3)$ and $(3,2)$, each with $A=2$ and $h=1$. A single deficit may be placed at any vertex.

| Pair | Prices up to permutation | Quotient sum | Degree | Classes |
|---|---|---:|---:|---:|
| $(2,3)$ | $(2,3,3,3)$ | 1 | 11 | 4 |
| $(3,2)$ | $(1,2,2,2)$ | 2 | 11 | 4 |

For the first row place the quotient at the first vertex, giving $D=(5,2,2,2)$. Its cheapest two packets cost $2+3=5$. It withstands every attack of degree four and fails against the attack $(2,3,0,0)$.

### Transposition and the bidegree comparison

Swapping $n,m$ and $p,t$ preserves feasibility, area and $h$. Hence the tree minima agree at **every** rank under transposition. When $n<m$ and $r<g$, the transposed count is at least the original one, with strict inequality exactly when some optimal pair has $h>0$. Indeed, each of its summands uses $m$ labels instead of $n$, and the binomial coefficient increases strictly for positive defect. This comparison applies in the special range. The tail uses the full class-group orders.

For $n\ge3$ and $m=n+1$, at rank two the maximizing pairs are exactly $(1,3)$ and $(2,2)$. Both have opposite area $(n-1)(n-2)$. Any width at least three gives at most $(n-3)n$, smaller by two. The two rows contribute one class and $n$ classes, respectively. The common minimum degree is $2n$ and the transpose has $n+2$ classes. See `counts_order`, `transpose_sequence` and `rank_two_separation`.

There is also a numerical coincidence across graph families. In the range $0<r<g$, substitute $a=t-1$, $b'=p-1$ into the bidegree formula of [Cools et al., p. 324](https://www.numdam.org/item/10.5802/alco.47.pdf#page=3). Their constraint becomes $r=(a+1)(b'+1)-1-h$, and

$$
an+b'm-h=g+r-(n-p)(m-t).
$$

Thus the same numbers occur for unit-length metric complete bipartite graphs in their Theorem 1.4. [Fessler et al., Lemmas 3.2 and 3.3](https://arxiv.org/pdf/2306.11118#page=5) also record the discrete bipartite formula and the first two path values. The comparison here is by substitution into cited results. Lean proves the formula directly for the thickened trees. It makes no identification of the two families' Picard groups or minimum loci.

## 5. Why a cycle usually prevents equality

The main issue is to turn equality in a numerical relaxation back into an integral statement about $L$. This step works also in the zero-gain range, where the defect classification is unavailable.

Suppose $D$ attains $B$ and survives on the actual graph. Removing a chip at **any** vertex $i$ must destroy the free test by the lower bound. We can thus choose an attack $E$ of degree at most $r$ that fails the free test against $D-e_i$. Equivalently $E+e_i$ fails against $D$. This equivalence concerns the residual quotients, since the quota itself may change under removal.

The demand $b'$ of $E+e_i$ has exactly $p$ packets, includes one at $i$, and costs at most $r+1$. Indeed the old demand of $E$ was strictly below $p$. Adding one chip changes only the $i$-th coordinate and increases it by at most one. This is `critical_packet`.

Assume $p\ge2$. Fix a vertex $w$ with cheapest first price. For each $i$ there are two affordable demands of size $p-1$ differing by $e_i-e_w$.

1. If $b'_w>0$, omit the last packet at $i$ or at $w$. Either saves at least one.
2. If $b'_w=0$, remove a packet at $i$ and then one at a still occupied vertex $j$, possibly $i$ itself. Put one at $w$. This last insertion costs at most what the second removal saved. The resulting demand costs at most $r$, as does the demand obtained by omitting only the packet at $j$.

Both demands have degree exactly $\deg q$. Each is covered by some $q+Lf$, so equality holds at every coordinate. Subtraction makes $e_i-e_w$ principal. Varying $i$ gives the entire degree-zero image, hence $G$ is a tree. The argument uses `pivot`, `packet_exact` and `tree_of_quota`.

On a connected non-tree, equality therefore forces $p=1$. Each first price must exceed $r$, or an affordable one-packet attack would already fail. Now $d\ge nr$. The constant divisor $r$ works on every graph, so equality forces every price to be $r+1$. Exact coverage of the zero demand makes $q$ principal. Thus the class is uniquely the constant one.

### Locating the transition

It remains to decide when $B=nr$. Subtract $nr$ from the zero-area candidate and from the candidate given by $(p,t)$. The respective differences are

$$
(n-1)(m-R),\qquad (p-1)m+(n-p)t-(n-1)R.
$$

Take $n\ge2$, $r\ge1$, and write $R=2a+\epsilon$, $\epsilon\in\{0,1\}$. If $m<R$, the first candidate is negative. For $m\ge R$, width one at height $R$ gives zero and width two at height $a+\epsilon$ gives $m-na-\epsilon$. Hence $m\ge na+\epsilon$ is necessary. It is sufficient as well. It implies $m\ge R$, and for $p\ge3$ the second expression is bounded below by

$$
2m+n-3-(n-1)R\ \ge\ 2a+n-3-(n-3)\epsilon\ \ge\ 0.
$$

The first inequality in the comparison with the candidate uses $(p-3)(m-1)\ge0$ and $(n-p)(t-1)\ge0$. This proves `transition_iff`, including $n=2$. For instance at $n=4,r=2$ the transition occurs at $m=5$. At multiplicity four every tree needs degree seven and every connected non-tree needs at least eight. At multiplicity five all need degree eight.

## 6. Recovering classes from rank measurements

Write $D[z]=D+ze_w$. First vary $z$ through multiples of $m$. The prices stay fixed and the quota changes by $k$ at $z=mk$, so

$$
\operatorname{rk}(D[mk])+1=\max_{0\le t\le m}(S_D(t)+kt).
$$

This maximum transform can be inverted **at every integer threshold**. Define $C(t)=\#\{i:c_i<t\}$. Each summand gives a supporting inequality, and summing gives

$$
\sum_i(s-c_i)_+\ge\sum_i(t-c_i)_+ + C(t)(s-t).
$$

Take $k=C(t)-p$. The threshold $t$ then maximizes the shifted score. Thus $S_D(t)$ is the minimum of $\operatorname{rk}(D[mk])+1-kt$ over $k$. The witness is in the degree-dependent window

$$
-1\le k+\lfloor d/m\rfloor\le 2n-2.
$$

Indeed $0\le C(t)\le n$ and $0\le\lfloor d/m\rfloor-(p-1)\le n-1$ by the bounds on the residues. This is `invert_score`.

For two divisors of the same degree we can discard all observations outside the range of resulting degrees $[0,2g-2]$. Negative degrees have rank $-1$. Degrees above $2g-2$ have rank $d-g$ by reflection and the negative-degree case, also derived directly in `high_rank`. Apply the inversion a second time with starting divisor $D[1]$, whose degree is $d+1$. Together the two retained sets of shifts form `SameSamples`. For $g\ge1$ there are at most $2\lceil(2g-1)/m\rceil$ sampled ranks per marked vertex. For genus zero the range is empty and each degree has only one class.

### What the two score curves reveal

The discrete second difference

$$
2S_D(s)-S_D(s-1)-S_D(s+1)=\#\{i:c_i=s\}
$$

recovers the price frequencies. At the endpoint $s=m$, extend algebraically by $S_D(m+1)=S_D(m)+S_D(1)-n$. This is the value of the defining expression, outside the maximization interval. Conversely the frequencies and degree determine $p$ and every score. See `scores_histogram`.

For $1\le t\le m$ the single-chip difference is

$$
S_{D[1]}(t)-S_D(t)=
\begin{cases}
1 & c_w=m\text{ or }c_w<t,\\
0 & \text{otherwise}.
\end{cases}
$$

If $c_w=m$, adding one chip wraps the price to one and raises the quota. This gives a difference of one even at the first threshold. Otherwise the first jump occurs at $c_w+1$. The two cases distinguish every possible price.

Finally any integer shift $z$ updates the quota by $\lfloor(c_w-1+z)/m\rfloor$ and replaces exactly one price by $1+((c_w-1+z)\bmod m)$. Consequently the original histogram, degree and marked price determine the entire shifted rank function, including negative shifts. This proves both directions of the one-vertex classification.

### The sharp number of marks

With at most one vertex unmarked we recover all marked prices. The degree congruence fixes the possible missing one. If $i,j$ are both unmarked, the two divisors $e_i,e_j$ have identical price multisets and identical prices at every marked vertex. For $m\ge2$ their labelled prices differ, so they are inequivalent. The same pair defeats **all** integer shifts at all marks. The example has degree one. The necessity statement concerns a set of marks that works for every degree. It does not assert minimality at every separately fixed degree.

## 7. Verification and boundaries

The [Lean entry module](../lean/Main.lean) imports the independent classification, rigidity and reconstruction arguments. The [audit output](../verification/audit.txt) displays the operative definitions and theorem dependencies. All quotient and remainder operations on divisor coefficients use signed integers with a positive divisor. The only conversions of defects to natural numbers in the class formula are applied to feasible pairs, where $pt\ge r+1$. The exponent $n-1$ uses a nonempty vertex set. Zero gain is handled separately, including empty feasible sets.

The [independent Python test](../scripts/crosscheck.py) deletes the last row and column of the thickened Laplacian to obtain $M$. At a fixed degree, record the first $n-1$ coordinates $x$ by $\operatorname{adj}(M)x\bmod\det M$. Equality of keys is equivalent to integrality of $M^{-1}(x-y)$. Effective classes are built by weak compositions, and the attack test subtracts every effective class at the desired degree. This computation uses neither the tree image theorem nor the threshold criterion to decide rank.

The test checks one representative of every connected simple graph on one through four vertices, $1\le m\le9$ and $0\le r\le4$, giving 450 triples. It also checks all 236 degree-zero classes across the tree cases on two through four vertices with $2\le m\le4$. It compares 12,215 ranks of twists and 19,666 pairs at marked vertices, and checks 39 choices of all but one vertex. This provides small-instance checks of the mathematical model outside the proof chain.

The broader questions of nonuniform edge multiplicity and metric divisors require different arguments. [Beougher et al., Lemma 2.2](https://arxiv.org/pdf/2510.03499#page=4) explain legal adjacency moves on general banana trees, and [Ferudun](https://eulersolve.org/papers/amr-029-0087/) studies their first gonality. Our uniform costs make the single threshold possible. [Pflueger's marked chains](https://arxiv.org/pdf/1603.07364#page=3) concern ramification on metric graphs. Here even the unknown divisor lives on the original finite vertex set. No literature search establishes priority, and these technical notes have not undergone peer review.
