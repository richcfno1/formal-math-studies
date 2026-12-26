# Equilibrium redistribution at a fixed stationary profile

## 1. The inverse and range questions

On a finite set let $a_i,K_i$ be positive. Write

$$
F_i(x)=a_i x_i(K_i-x_i),\qquad
D_i(w,x)=\sum_j(w_{ij}x_i-w_{ji}x_j).
$$

An admissible matrix has nonnegative entries and equal row and column sums at each index. A positive steady state satisfies $F_i(x)=D_i(w,x)$ for every $i$. Reversible means symmetric in these coordinates. Full means symmetric with all entries positive. Diagonals may be set freely. Write $[u]_+=\max(u,0)$.

The model in [Elbetch, Benzekri, Massart and Sari, equation (2.1)](https://arxiv.org/pdf/2103.13144#page=3) has an equivalent description for a fixed positive stationary profile $\pi$. If the physical stocks are $X_i$, capacities $C_i$, local growth $\alpha_i X_i(C_i-X_i)$ and rates from $i$ to $j$ are $m_{ij}$, set

$$
x_i=X_i/\pi_i,\quad K_i=C_i/\pi_i,\quad a_i=\alpha_i\pi_i^2,
\quad w_{ij}=\pi_i m_{ij}.
$$

Stationarity of $\pi$ is exactly balance. Detailed balance gives symmetry. A physical price per unit becomes $\pi_i$ times that price in reference units. This coordinate change is explanatory. All formal statements use the displayed $F,D$.

Three questions motivate the formalization.

1. Which prescribed positive vectors occur if the network is free?
2. For arbitrary real vectors $p,d$, when is the score
   $S(x)=\sum_i a_i\big(p_i[x_i-K_i]_+-d_i[K_i-x_i]_+\big)$ nonnegative for every such network?
3. For positive prices, what values can the quotient of the two sums take? Does restricting all rates to be positive and reversible change the range?

The cited paper studies, among other things, how total population compares to the sum of capacities. See its Propositions 4.1 and 4.2 and the [symmetric predecessor](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2021025). The three formulations above are our own. The velocity equivalence in the next section is known from [Gorban, Theorem 1 and Section 2.2](https://arxiv.org/pdf/1205.2052#page=8). The added content of the proof is an explicit strict-level matching for direct currents and its use in the price and range problems. No priority claim is made.

## 2. Prescribing the state

The following argument works with arbitrary real levels $x$ and net currents $f$, even before logistic growth is imposed. Put $A_i=[f_i]_+$, $B_i=[-f_i]_+$. The exact conditions are

$$
\sum_i f_i=0,\qquad
\sum_{x_j\ge t} B_j\le \sum_{x_i>t} A_i\quad(t\in\mathbb R).
$$

Only levels of positive requests need testing. The two different comparisons are essential. A tie cannot transport any net current by a symmetric edge.

For necessity, let $u_i$ be one above the threshold, zero below, and at the threshold take one precisely for negative $f_i$. By balance,

$$
\sum_i u_i D_i(w,x)=\sum_{i,j} w_{ij}(u_i-u_j)(x_i-t)\ge0.
$$

The sign holds term by term. Choosing the indicated subset of a tied level charges every request there and credits no donor there. Summing the currents gives conservation.

For sufficiency, choose a highest remaining request $j$. Distribute $B_j$ among donors strictly above $x_j$ in proportion to their residual mass. Their total is at least $B_j>0$. This cannot overdraw a row. For every threshold at most $x_j$ both sides of the cut lose exactly $B_j$. For higher thresholds no requests remain. Induction gives a nonnegative matrix $q$ with row sums $A$, column sums $B$ and

$$
q_{ij}>0\ \Longrightarrow\ x_i>x_j.
$$

Conservation forces all rows to be exhausted. A symmetric realization is obtained by adding $q_{ij}/(x_i-x_j)$ to each orientation of the edge for each positive shipment. A term with zero numerator contributes zero, including on ties. In particular no intermediate site is needed, and nodes with zero current can be isolated. This equivalence concerns a single state, with no assertion of matching trajectories, support, total rate or spectrum.

The proof uses `match_levels` in [Threshold](../lean/Threshold.lean) and `necessary`, `realization` and `direct_realization` in [Network](../lean/Network.lean). Substituting $f=F(x)$ solves the inverse problem.

## 3. A well-defined continuous equilibrium

[Steady](../lean/Steady.lean) treats disconnected networks too. On a nonempty set let $m=\min_i K_i$, $M=\max_i K_i$. Put $s_i=\sum_jw_{ij}$. The map

$$
T_i(x)=\frac{\sum_j w_{ji}x_j+a_i x_i(K_i+2M-x_i)}
{s_i+2a_i M}
$$

is order preserving on the box $[m,M]^I$. Indeed the difference of its local quadratic numerators at $y_i\ge x_i$ is $a_i(y_i-x_i)(K_i+2M-y_i-x_i)\ge0$. The constant lower corner is a subsolution and the upper corner a supersolution, by balance. The map therefore preserves the box. The complete lattice fixed point theorem yields a positive equilibrium. For the empty type existence is immediate.

For positive sub- and supersolutions $x,y$, take a maximal ratio $\lambda=x_i/y_i$. If it exceeds one, then
$D_i(w,x)\ge\lambda D_i(w,y)$ while
$F_i(x)<\lambda F_i(y)$, a contradiction. This proves comparison and uniqueness.

For entrywise continuous balanced networks on any real parameter set, freeze a state $x$ at a parameter value. At this value the residual at $rx$ is
$r a_i x_i^2(1-r)$. For $0<r<1$ it is strictly positive at every index, hence so nearby by finiteness. For $r>1$ it is strictly negative nearby. Comparison now squeezes every coordinate. [Continuity](../lean/Continuity.lean) proves this directly in the relative topology. This argument works at zero weights. It avoids any regularity hypothesis on the equilibrium map.

## 4. The complete signed test

For all ordered pairs with $K_i>K_j$ impose

$$
d_i\le p_j,\qquad d_iK_j\le p_jK_i. \tag{1}
$$

These inequalities are necessary and sufficient for $S\ge0$ on all admissible networks. Testing just full networks gives the same criterion.

For sufficiency let $q$ be a direct plan for $F(x)$. Every active pair satisfies

$$
K_i>x_i>x_j>K_j.
$$

The outer inequalities follow from the signs of the logistic currents at positive states. Expanding the row and column sums gives the identity

$$
S(x)=\sum_{i,j}q_{ij}
\left(\frac{p_j}{x_j}-\frac{d_i}{x_i}\right).
$$

For an active pair multiply the bracket by $x_i x_j$. The resulting $p_j x_i-d_i x_j$ has the sign of the affine function $p_j z-d_i$ at $z=x_i/x_j\in(1,K_i/K_j)$. Conditions (1) test both endpoints. In particular the proof does not rely on a sign choice for either price. Equality occurs exactly when every active pair has $d_i=p_j=0$. It suffices to check one direct plan, and the same conclusion then holds for every direct plan. The formal statements are `accounting`, `interior_rate` and `equality` in [Accounting](../lean/Accounting.lean).

To test necessity choose any ordered pair and any interior ratio $z$. Keep all other coordinates at capacity and set

$$
x_j=t=\frac{a_i zK_i+a_jK_j}{a_i z^2+a_j},\qquad x_i=zt.
$$

Then $K_j<t<zt<K_i$ and $F_i=-F_j>0$. A single symmetric edge realizes the state. Its score is $a_i(K_i-zt)(p_j z-d_i)$. If an endpoint fails, the affine function is negative just inside that endpoint. This gives an actual finite counterexample. Adding a common sufficiently small positive number to every entry of its network preserves the strict sign by continuity. Thus a full reversible counterexample also exists. See [Witness](../lean/Witness.lean) and `perturb` in [Cone](../lean/Cone.lean).

For all balanced networks the strict criterion, restricted to $x\ne K$, is (1) plus exclusion of pairs with $K_i>K_j$ and $d_i=p_j=0$. The extra condition follows by testing the same isolated edge. This strict statement uses the entire class of networks.

## 5. No gaps for positive prices

Let $p,d$ be strictly positive and write $G=\sum_i a_i p_i[x_i-K_i]_+$, $L=\sum_i a_i d_i[K_i-x_i]_+$. If $x\ne K$ then $L>0$ by the strict test for $L$. For at least one ordered pair define

$$
A=\min_{K_i>K_j}\frac{p_j}{d_i},\qquad
B=\max_{K_i>K_j}\frac{p_jK_i}{d_iK_j}.
$$

Then $A<G/L<B$. Indeed apply the endpoint test to $G-rL$ and to $rL-G$. Strictness at either endpoint follows from positivity. If no pair exists, $K$ is constant on any nonempty type, so no changed state exists. The Lean predicate `window` avoids extrema on empty sets by requiring an ordered pair witnessing each strict inequality.

Conversely, fix $A<r<B$. The two signs of $G-rL$ are both achieved on full networks by the failed-test construction. Their line segment stays full. For a nonconstant capacity vector, a full network never has state $K$. At a maximum capacity its outflow at $K$ is strictly positive, using an edge to any smaller site. The score varies continuously along the segment, so it vanishes somewhere with $L>0$. This proves the exact range, including full networks. See `interpolate` in [Cone](../lean/Cone.lean) and `attainable_ratios` and `full_ratios` in [Range](../lean/Range.lean).

A three-site example illustrates why interpolation matters. Take $a=(1,1,1)$, $K=(3,2,2)$, $p=(4,1,4)$ and unit loss prices. The isolated-edge ranges are $(1,3/2)$ and $(4,6)$. Every value between $1$ and $6$ occurs on a full network. [Main](../lean/Main.lean) verifies the interior example $2$ and its exclusion from every pair formula.

## 6. Ordinary weighted totals

For positive $b$, set $d_i=p_i=b_i/a_i$. The score becomes $\sum_i b_i(x_i-K_i)$. The two unconditional comparisons reduce to the following rules for every pair $K_i>K_j$.

| Desired comparison on every network | Necessary and sufficient condition |
| --- | --- |
| Weighted total at least its zero-migration value | $b_i/a_i\le b_j/a_j$ |
| Weighted total at most its zero-migration value | $b_i/(a_iK_i)\ge b_j/(a_jK_j)$ |

These are `universal_increase` and `universal_decrease`. They compare individual equilibria against the zero-network baseline. They do not assert monotonicity along a ray of migration matrices. The formal work addresses equilibrium algebra and continuity only. Dynamical convergence, restrictions to a fixed support or budget, and changes of stationary profile lie outside the claims.
