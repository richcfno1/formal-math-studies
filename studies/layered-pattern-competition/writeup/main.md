# A weighted packing problem with a singular change in support

## 1. Objects and scope

Consider a linear combination of patterns, 132 with weight one and 213 with weight $t\in[0,1]$. The other order of the weights follows on exchanging the patterns. A layered permutation consists of decreasing runs in which every entry in an earlier run is smaller than every entry in a later one. Think of layers with proportions $x_1,\ldots,x_m>0$ of total mass one. Define

$$
F_t(x)=\sum_{i<j}x_ix_j(x_j+t x_i).
$$

With independent sampling of layer indices, a 132 copy uses one point from an earlier layer and two from a later one. There are three placements of the single draw. For 213 the multiplicities are reversed. The usual density thus has the factor three. Let $V(t)$ be the supremum of $F_t$ over finite lists of arbitrary length. When attained, let $m(t)$ be the shortest maximizing length.

We study attainment at positive weight, the exact transition to two layers, the growth of $m(t)$ near zero, sensitivity of the value and the analogous problem on oriented graphs. This is a specific case of [Bastos and Coregliano, Problem 1.2](https://arxiv.org/pdf/1510.07312#page=3), with additional questions about support and perturbations. Their Theorem 1.3, attributed to Albert et al., gives layered extremizers for nonnegative combinations of layered patterns. Their [Proposition 2.1 and Corollary 2.2](https://arxiv.org/pdf/1510.07312#page=6) discuss the Price algorithm. The single-pattern density $2\sqrt3-3$ and the geometric construction are classical, as summarized in [Vatter's packing notes](https://vincevatter.com/talks/2004-rutgers-packing-densities-notes/). [Huang, Lemma 2.1](https://arxiv.org/pdf/1303.3101#page=3) supplies the cloning strategy for directed stars. We use these as background and do not claim priority for the reductions or the zero-weight value.

The formal objects are finite lists of reals, lists of nonnegative integers, and finite asymmetric relations with vertex weights. The external reduction for arbitrary ordinary permutations and the translation from runs to patterns are used in this exposition. The Lean theorem `density_bounds` proves both estimates on integer lists directly. Section 7 also gives the connection through oriented graphs. No assertion of a unique extremizing permutation, digraph or layer sequence at general $t$ is needed.

## 2. Compactness and the local equation

In [Profiles](../lean/Profiles.lean), `value` evaluates $F_t$ without normalization. Prepending $a$ to a suffix of mass $P$ and square sum $Q$ adds $aQ+t a^2P$. Fix a layer budget $n\ge1$. To obtain compactness, adjoin entries from $[0,1]$ and keep the triple (total mass, square sum, value). At each step the set of triples is a continuous image of a compact product. Intersect at mass one and maximize the third coordinate. Remove zeros and minimize the length among maximizers. The predicate `Best` requires this last condition. It makes every merger strictly detrimental.

Take adjacent masses $a,b$ with total mass $X$ to their left and $Y$ to their right. Denote $C=2(X+tY)$. The gain over merging the two is exactly

$$
ab(b+ta-C).
$$

Consequently the bracket is positive on a shortest optimizer for its budget. Differentiation with $a+b$ fixed gives

$$
(b-a)(b+ta-C)=(1-t)ab,\qquad
b^2-2(1-t)ab-ta^2=C(b-a). \tag{1}
$$

Thus $a\le b$, strictly for $t<1$. If $0<t\le1/2$ the stronger fact $b>C$ follows from

$$
(b-a)(b-C)=(1-2t)ab+t a^2>0.
$$

These are `split_value`, `local_pair` and `gap_bound` in [Variation](../lean/Variation.lean). Differentiation is used only on the open interval of legal redistributions of two positive masses. It gives a necessary equation. The subsequent budget comparisons are global.

## 3. Attainment at any positive reverse weight

For the first two layers the positive merger gain gives $a+b\ge t/2$. For any adjacent pair as above, $2X<b+ta\le2b$, so $b\ge(X+a)/2$. Each step after the first two multiplies the prefix mass by at least $3/2$. A budget of at least two always beats a single layer by using the equal pair. Consequently every shortest budget optimizer of length $m$ at such a budget satisfies

$$
(3/2)^{m-2}\,t/2\le1.
$$

Take any integer $k$ with $(3/2)^k>2/t$. Maximizing with budget $k+2$ already gives the unrestricted maximum. Indeed, any competitor is bounded above by the shortest optimizer for a budget accommodating that competitor and at least two layers. This optimizer fits back inside the chosen budget. See `finite_search` and `finite_optimum` in [Finite](../lean/Finite.lean).

At zero weight no finite list suffices. Splitting its positive first layer into two positive pieces gives a strict improvement. The positive-weight conclusion therefore describes a change in attainment.

## 4. The two-layer threshold

Write

$$
P_t(b,c)=c^2-2(1-t)bc-tb^2,\qquad
H(t)=1-4t+4t^2-4t^3.
$$

Suppose a shortest budget optimizer has at least three layers $a,b,c$ followed by mass $Y$. Its first equation implies $b>2tc$ for $t\le1/2$. In the other range equation (1) of the first pair rearranges to

$$
(2t-1)(b-a)^2+(1-t)a^2+2t(b-a)(c-b+Y)=0.
$$

For $1/2<t<1$ this is impossible. For $t=1$ even the strict merger condition fails since $a+b\le2c$. On the second pair (1) gives $P_t(b,c)\ge0$. Factoring

$$
P_t(b,c)-c^2 H(t)=(2tc-b)\big(2(1-t)c+t(2tc+b)\big)
$$

now forces $H(t)>0$. This proves sufficiency of $H(t)\le0$ for global two-layer optimality, because it rules out longer shortest optimizers at every budget.

Conversely, let $(a,b)$ be optimal among at most two layers. Both are positive and $P_t(a,b)=0$, so

$$
b/a=1-t+\sqrt{(1-t)^2+t}.
$$

If $H(t)>0$ the same factorization gives $a>2tb$. Split the first layer into $(a-2tb)/2$ and its complement within that layer. The gain is strictly positive. Thus two layers suffice exactly for $H(t)\le0$. The root in $(0,1)$ is unique. For example, $H'(t)=-4(1-2t+3t^2)<0$. The formal proof uses a polynomial difference instead. The optional script brackets the root in a dyadic interval of width $2^{-60}$ around $0.319448459736$.

[Transition](../lean/Transition.lean) proves `first_ratio`, `three_forces`, `unique_phase`, `optimal_ratio`, `triple_improves` and `two_transition`.

## 5. The sharp growth constant for the minimum support

Let $s=\sqrt3$ and $0<t\le1/4$. The coarse prefix multiplier gives only an upper bound of logarithmic order. To find the coefficient we compare each extension to multiplying by $1+s$ and sum the errors.

Use the variables of (1), put $P=X+a$ and $Q=P+b$. For a shortest global optimizer, the mass $P_2$ of its first two layers satisfies

$$
t/2\le P_2\le10t.
$$

The lower bound was proved above. If the first mass exceeded $2t$ times all later mass, splitting would improve the score. Hence the first mass is at most $2t$. Equation (1) yields $b\le3a+C$ for any adjacent pair, so the second mass is at most $8t$.

Consider any step with $P\ge t/2$. Then

$$
4P/5\le b\le7P.
$$

Indeed $b>2X$ by the gap bound, and $b\ge2(1-t)a\ge3a/2$ by the second equation in (1). The upper bound follows from $b\le3a+C$, $Y\le1$ and $2t\le4P$. The useful cancellation is

$$
\begin{aligned}
(b-sP)(b+(s-2)P)
&=-(a-sX)\big((3-2s)a+(2-s)X\big)\\
&\quad+t\big(a^2-2ab+2Y(b-a)\big).
\end{aligned}
$$

The multiplier $b+(s-2)P$ is at least $P/2$. The first bracket on the right has absolute value at most $P/2$ and the other at most $2b$. Consequently

$$
P|b-sP|\le P|a-sX|+4tb.
$$

Define $\Phi(X,a)=(4|a-sX|+28t)/(X+a)$. The inequality $\log z\le z-1$ applied to both ratios of $Q$ and $(1+s)P$ bounds the absolute logarithmic error by $3|b-sP|/Q$. Using $7P\le4Q$ gives the telescoping estimate

$$
|\log Q-\log P-\log(1+s)|+\Phi(P,b)\le\Phi(X,a).
$$

This is `step_potential` in [Scale](../lean/Scale.lean). Starting at the second layer, the initial potential is at most $64$. The final prefix mass is one, and $|\log P_2-\log t|\le9$. Summing proves

$$
\big|(m(t)-2)\log(1+\sqrt3)-\log(1/t)\big|\le73.
$$

See `cumulative`, `layer_asymptotic` and `count_estimate` in [Asymptotic](../lean/Asymptotic.lean). The leading coefficient is sharp because the error stays bounded as the logarithm diverges. The constant $73$ is a uniform estimate, with no optimality claim.

## 6. Value and stability

For each mass $b$ write $P$ for the preceding prefix mass and $e=b-sP$. Set

$$
A=(2s-3)/3,\qquad B=(7s-12)/3,\qquad \rho=2s-3,
\qquad T=\sum b|e|,\quad D=\sum b e^2.
$$

For any positive list of total mass $S$, let $Q_2$ be its square sum and $R=F_1-F_0$. Three estimates in [Stability](../lean/Stability.lean) are

$$
AS^3-F_0=AD,\qquad |\rho S^2-Q_2|\le T,\qquad |BS^3-R|\le ST.
$$

The first identity follows by adding $b$ to a prefix and using
$A((P+b)^3-P^3)-Pb^2=Ab(b-sP)^2$.
For the second, the change of $\rho S^2-Q_2$ is $-(1-\rho)b(b-sP)$. For the third, the change of $BS^3-R$ is

$$
b(\rho P^2-Q_{2,\mathrm{old}})+bB(b+(s+3)P)(b-sP).
$$

Apply the second estimate to the old prefix and use $B(s+3)\le1$. This gives the third estimate by induction. Weighted Cauchy gives $T^2\le SD$.

For $S=1$, the resulting upper bound is

$$
F_t+AD\le A+Bt+tT,\qquad F_t\le A+Bt+\frac{t^2}{4A}.
$$

For the reverse inequality, begin with one layer of mass one and repeatedly append $u>0$ times the current mass. Normalize at the end. With $q=u/(u+2)$ the unnormalized square sum is $qS^2+1-q$. The value is

$$
G(u,t)(S^3-1)+t(1-q)(S-1),\qquad
G(u,t)=\frac{u(u+2+t)}{(u+2)(u^2+3u+3)}.
$$

Since $S=(1+u)^k$ after $k$ extensions, any upper bound for all normalized finite lists is at least $G(u,t)$. [Geometric](../lean/Geometric.lean) proves this using growth of powers, with no infinite list in the model.

The choice $u=s$ gives $A+Bt$. To see why the remainder has genuine quadratic size, take $u=s-t/8$ and put $W=(u+2)(u^2+3u+3)$. Then

$$
W(G(u,t)-A-Bt)=-A(s-u)^2(u+2)
+t(s-u)\left[B(u^2+(5+s)u+12+5s)-1\right].
$$

For $3/2\le u\le2$ the bracket is at least $1/4$, $A(u+2)\le1$ and $0<W\le64$. This proves, for $0<t\le1$,

$$
\frac{t^2}{4096}\le V(t)-A-Bt\le\frac{t^2}{4A}.
$$

Moreover every maximizer satisfies $AD\le tT$, hence $T\le t/A$ and $D\le(t/A)^2$. These estimates are about the mass sequence and its prefixes. [Expansion](../lean/Expansion.lean) gives `quadratic_lower`, `quadratic_upper`, `value_expansion` and `optimizer_stability`. The remainder constants are explicit bounds.

## 7. Oriented hosts

A host is any finite asymmetric relation with nonnegative vertex weights summing to one. Draw a root and two ordered leaves independently with replacement. Score one when both arcs go from the root to the leaves and the leaves are nonadjacent. Score $t$ in the reverse case and zero otherwise. The two leaves may coincide. The weighted mean is `starScore`. This convention is essential for a positive atom to represent an entire independent class.

Suppose $i,j$ are nonadjacent, with masses $a,b$. Let $S_i$ be the score after moving both masses to $i$ and $S_j$ the analogous score at $j$. For root $x$ define

$$
d_x=\left|\mathbf1_{x\to i}-\mathbf1_{x\to j}\right|
+t\left|\mathbf1_{i\to x}-\mathbf1_{j\to x}\right|.
$$

For the original score $S$ the following exact formula holds.

$$
aS_i+bS_j=(a+b)\left(S+ab\sum_x w_xd_x\right).
$$

For a fixed outside root this is the quadratic expansion in the two leaf weights. The common-neighbor term is subtracted twice. For roots $i,j$ the leaf changes leave their conditional scores fixed, so the root contribution is linear. See `bend_eq` and `merge_identity` in [Stars](../lean/Stars.lean). Thus for any upper bound $M$ at this vertex budget, $M-S$ dominates $ab\sum_x w_xd_x$. At equality, positive nonneighbors have identical incoming and outgoing neighborhoods on the positive support when $t>0$.

At least one of the two mergers preserves or increases the score. Iteration on the size of the support leaves a tournament, where only repeated leaves can contribute. An arc with tail mass $a$ and head mass $b$ contributes $ab(b+ta)$. For $t\le1$ orientation from lower to higher mass is optimal for every pair simultaneously. The exact penalty for the other orientation is $(1-t)ab[a-b]_+$ on the given arc. Ordering the masses therefore gives a list of at most the original size with value at least the original score. Conversely a strict order realizes each list exactly. [Tournament](../lean/Tournament.lean) proves these comparisons at every vertex budget.

It follows that the smallest size of a weighted host attaining the unrestricted maximum equals $m(t)$. Zero-weight vertices cannot reduce this size. [Main](../lean/Main.lean) formalizes the threshold and growth law again in this model as `host_transition` and `least_host_law`.

## 8. From real masses to finite patterns

For a list $k$ of integer layer sizes of sum $n\ge3$, define

$$
U_t(k)=\sum_{i<j} k_i k_j\big((k_j-1)+t(k_i-1)\big),\qquad
d_t(k)=\frac{3U_t(k)}{n(n-1)(n-2)}.
$$

The two raw counts are obtained by choosing one point of one layer and two distinct points in the other. Zero entries can be discarded. If $x_i=k_i/n$, direct expansion gives

$$
n^3F_t(x)=U_t(k)+(1+t)\sum_{i<j}k_i k_j.
$$

This yields the upper bound below. The opposite inequality uses a simultaneous rounding of the cubic objective and the number of within-layer ordered pairs. In the first split, distribute $n$ positions by independent binary draws between the first layer and the rest. Falling factorials of order two and three average to the corresponding powers of the split probabilities times $(n)_2$ and $(n)_3$. Some split is at least as good as its mean. When recursing on the rest, include the number of positions assigned to the first layer in the coefficient of within-layer pairs. This accounts for the cross term that would be lost by optimizing the remaining cubic alone. [Discrete](../lean/Discrete.lean) proves the strengthened induction as `tilted_round`.

In particular, for every $n\ge3$ and $0<t\le1$,

$$
3V(t)\le\max_{\sum_i k_i=n}d_t(k)
\le 3V(t)\frac{n^2}{(n-1)(n-2)}.
$$

The lower witness uses at most $m(t)$ nonempty layers. This is an existence result at each order. It need not be an exact finite maximizer. The bounds imply convergence to $3V(t)$. By the layered extremizer theorem cited in Section 1, the same limit applies to unrestricted permutations. There is also an elementary upper comparison with Section 7. For a permutation put an arc from position $i$ to $j$ if $i<j$ and the value increases. The distinct-draw out- and in-stars are precisely 132 and 213 with two orders of their leaves. At uniform weights, dropping terms from repeated draws only decreases the score.

The optional [finite tests](../scripts/check_small.py) compare the two ways of counting explicitly, check finite maxima at six weights and exercise the graph reduction at fixed masses. They are separate from the formal proofs. The claims leave open the locations of all subsequent layer transitions and the optimal constants in the error bounds.
