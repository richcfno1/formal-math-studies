# Traversal time, directed cuts and interlacing

## Scope of the problem

[Cassel, Mannor and Tennenholtz](https://arxiv.org/pdf/2007.13232#page=2) consider the permutation of left-step probabilities on a finite line with reflection at the left end and absorption at the right end. They solve the maximum problem. In [Section 6.3](https://arxiv.org/pdf/2007.13232#page=11) they discuss the minimum problem, where simulations suggest spacing effects and the optimal permutation depends on the numerical values.

We address two versions of that minimum problem.

1. For **two** distinct interior left-step probabilities in $(0,1)$ and any counts, designate the larger value as background. The smaller value gives the marked sites. Every arrangement of the multiset corresponds to one placement.
2. For **multiple** values, prescribe the left-to-right sequence of marks. Their positions are free. All unmarked sites have the same background odds. This includes arrangements with a fixed order of unequal reinforcements.

The classification in the second case does not select the optimal permutation of the unequal marks. The global value for a multiset can be obtained by running the fixed-order procedure for every such permutation, but that enumeration gives no structural solution of the remaining order problem.

## Model and exact functional

Let $K<N$ and take integers

$$
0=x_0<x_1<\cdots<x_K<x_{K+1}=N.
$$

Use left/right odds $\tau>0$ at unmarked interior sites and $\tau r_i$ at the marks $x_i$ for $1\le i\le K$, with $0\le r_i\le1$. Odds $a$ mean probability $a/(1+a)$ to the left and $1/(1+a)$ to the right. Zero reflects deterministically to state one and $N$ absorbs. The initial state is zero. The parameters in the source satisfy $N=d+1$ and $p_j=a_j/(1+a_j)$. Formally `Layout` constrains a sequence only through $K+1$. `Field` supplies the odds and ratios. `at_marker` and `background` check the actual placement. `Strict` assumes all ratios in $(0,1)$, including unused indices which can be extended arbitrarily inside that interval. The cut test and stability bound allow $r_i=0$ or $1$.

In [Passage](../lean/Passage.lean), `capped` is the expected number of steps up to absorption or the time cap, given by finite first-step averaging. It is zero at cap zero. With one additional step, the value at an interior state $s$ is

$$
1+\frac{v(s+1)+a_s v(s-1)}{1+a_s}.
$$

At zero the value is $1+v(1)$, and at $N$ it is zero. These identities also follow directly by conditioning the capped hitting time on the first move. The supremum over caps is `expected`. Lean uses this finite-horizon definition of expected time. There is no separate measure on infinite sample paths in the development.

Write $h_0=1$, $h_i=1+a_i(1+h_{i-1})$ for $i\ge1$, and $G(n)=\sum_{i=0}^{n-1} h_i$. The profile $G(N)-G(s)$ solves the above recursion on the states, so it bounds all capped values. These are monotone in the cap. Taking limits gives a solution of the same recursion. Differences of consecutive values are forced to be $h_i$, by induction from reflection. Telescoping to absorption proves `expected_cost`. Denote this traversal time at a given placement by $F(x)$.

## A positive sum over spans

Let $H(d)$ be the traversal time at constant background odds over length $d$. It has first difference

$$
s(d)=H(d+1)-H(d)=1+2\sum_{\ell=1}^d \tau^\ell
$$

and $s(d)-s(d-1)=2\tau^d$ for $d\ge1$. These identities follow from the edge recursion. The crucial reduction is that **the coefficients of the span costs are independent of all mark positions**.

For a function $f(i,j)$ of two endpoint indices, keep endpoints $0,K+1$ and independently retain each mark $i$ with probability $1-r_i$. Sum $f$ over successive retained indices, then average. Write the resulting linear functional as $B(f)$. Put $r_0=r_{K+1}=0$ for the next formula only. The coefficients are

$$
B(f)=\sum_{0\le i<j\le K+1} w_{ij} f(i,j),\qquad
w_{ij}=(1-r_i)(1-r_j)\prod_{i<\ell<j}r_\ell .
$$

Indeed, that product is exactly the probability of a consecutive retained pair. In [Blend](../lean/Blend.lean) the definition is recursive. With marks $1,\ldots,k$ and terminal index $j>k$,

$$
B_{0,j}(f)=f(0,j),\qquad
B_{k,j}(f)=r_k B_{k-1,j}(f)+(1-r_k)\big(B_{k-1,k}(f)+f(k,j)\big).
$$

Conditioning on the last mark gives this recursion, or one can expand the coefficients by induction. In Lean, `blend` uses the recursion throughout, proving positivity, additivity and strictness directly. The explicit coefficients and independent-retention interpretation are equivalent descriptions in these notes.

Write $d_{ij}(x)=x_j-x_i$. The formal theorem `representation` is

$$
F(x)=B\big(H(d_{ij}(x))\big).
$$

To see this, consider the last mark before a terminal site. Before reaching the mark, traversal costs are unchanged by its introduction. At the mark, the next crossing increment is $r_k$ times the unmodified increment plus $(1-r_k)$ times one. In the homogeneous region after the mark, the same interpolation propagates by the affine recursion for increments. Summing gives `mixed_cost`, interpolating between the original walk and a walk whose final mark acts as a reflecting boundary. Repeating yields the displayed representation. This is an identity for means. No mixture identity for the distribution of passage times is used.

## Global tests and a quantitative certificate

A feasible unit move selects a subset of interior indices, shifts all selected marks by one site in the same direction and retains strict order. Write $e_i$ for the displacement. Thus either every $e_i$ is zero or one, or every $e_i$ is zero or minus one. Endpoints are fixed. For a span of length $d$ and $v=e_j-e_i$, its cost change equals

$$
s(d-1)v+2\tau^d\max(0,v).
$$

This follows separately for $v=-1,0,1$. By `cut_identity` the total change is $B$ applied to this expression. **A placement minimizes $F$ if and only if every feasible unit move has nonnegative change** (`local_iff` and `cut_criterion`).

Each direction has the usual binary cut interpretation. For positive moves the nonlinear part charges an arc $j\to i$ when $j$ is selected and $i$ is unselected, with capacity $2w_{ij}\tau^d$. For negative moves reverse the arc. Linear terms are unary costs, represented by source or sink arcs after subtracting a constant if needed. When neighboring marks are one site apart, positive moves must respect $e_i\le e_{i+1}$, and the same inequality holds for signed negative moves. A forbidden cut can be excluded by an arc costing more than the sum of finite capacities. Pin both endpoints to zero. This gives two ordinary cut optimizations for checking a layout. Lean proves the objective identity and the optimality criterion. The auxiliary network description here does not require a formal implementation of a flow solver.

For the proof, put $\kappa_N=\min(1,\tau)^N$. For layouts $x,y$ at the same horizon, define

$$
L(x,y)=\kappa_N B\big(D_{ij}(D_{ij}-1)\big),\qquad
D_{ij}=|d_{ij}(x)-d_{ij}(y)|.
$$

This nonnegative loss has integer span differences. Suppose $x$ passes the local tests. We prove

$$
F(y)-F(x)\ge L(x,y).
$$

Take the set of indices where $y_i>x_i$. If nonempty, form $u$ by incrementing $x$ on that set and $v$ by decrementing $y$ there. Both remain feasible. For example, if $x_{i+1}=x_i+1$ and $y_i>x_i$, strict increase of $y$ forces $y_{i+1}>x_{i+1}$. The other constraints follow the same way. If the set is empty but $y$ differs from $x$, transfer the opposite way at indices with $x_i>y_i$.

A span either stays unchanged in both layouts or one unit is transferred from the longer span to the shorter. If the two initial lengths are $a<b$, moving to $a+1,b-1$ saves $s(b-1)-s(a)\ge2\kappa_N(b-a-1)$. This is precisely the decrease in the scalar penalty when the competitor moves one step toward the reference span, or a lower bound on the saving if the curvature is larger. Thus [Curvature](../lean/Curvature.lean) gives

$$
F(x)+F(y)-F(u)-F(v)\ge L(x,y)-L(x,v).
$$

Now $F(u)\ge F(x)$ by the local test and $v$ is closer to $x$ in the sum of coordinate distances. Induction proves `local_loss` and `stability`. This is a direct quantitative specialization of the discrete convexity principle for sums of convex functions of differences.

## Rigidity, length sensitivity and an exact search rule

For $0<r_i<1$, every pair of indices has positive coefficient. Two optimal placements therefore have $D_{ij}\le1$ for every span. In particular the coordinate changes relative to the fixed left endpoint are each $0$ or $\pm1$. If both signs occurred, some span would change by two. Hence one placement is coordinatewise below the other and they differ by a unit move.

The sum of the $K$ interior coordinates separates distinct members of this chain and ranges over an interval of width at most $K$. So there are at most $K+1$ optima. In [Rigidity](../lean/Rigidity.lean) the finite object counted is the set of valid optimal codes on $K+2$ indices, each in $0,\ldots,N$. This both proves existence for $K<N$ and removes irrelevant choices of values past the endpoint.

There is also a comparison across **different horizons**. Fix the same parameters and same number of marks. Let $x$ and $y$ be any optima at $N<M$. Then

$$
0\le y_i-x_i\le M-N
$$

for every index. To rule out $x_i>y_i$, transfer one unit from $x$ to $y$ wherever that strict inequality holds. The endpoints are unchanged. The span from $i$ to the right endpoint has a discrepancy of at least two. Its transfer strictly improves the sum by positive curvature and positive pair weight, contradicting optimality. To rule out $y_i>x_i+(M-N)$, transfer from $y$ to $x$ where this holds. Now the span from zero gives strict improvement. This proves `interlacing`. For $M=N+1$ the next search is contained in the unit cube above **any** current optimum (`extend_iff`). Starting at $N=K+1$, the completely filled line, one can obtain exact successive solutions by minimizing within these cubes.

Write $V(N)$ for the minimum. Take optima at $N$ and $N+2$ and apply the first positive transfer toward the longer layout, now including the right endpoint. Both new lengths are $N+1$. Retaining just the full-span contribution to the savings gives `growth`,

$$
V(N)+V(N+2)-2V(N+1)\ge2\tau^{N+1}\prod_{i=1}^K r_i.
$$

This implies strict growth of successive differences under the interior assumptions. With no marks the bound is attained.

## Sharp multiplicity for every K

Choose integers $b,t\ge1$. Take neutral background $\tau=1$ and identical ratios $r=b/(b+1)$. Set $C=2b+1$ and $N_0=K+C$. Define the anchor $a_0=0$, $a_i=i+b$ for $1\le i\le K$, $a_{K+1}=N_0$. In the neutral background, $H(d)=d^2$.

The bilinear identity behind [Attainment](../lean/Attainment.lean) is

$$
B\big(d_{ij}(a)d_{ij}(x)\big)=C N.
$$

For its induction, put $A_0=0$ and $A_k=(bA_{k-1}+x_k)/(b+1)$. For $k<j$ the prefix functional applied to the product is $(a_j-k)x_j-(a_j-k-C)A_k$. Substitution in the two-branch recursion proves the prefix formula. Set $k=K,j=K+1$ to obtain the identity. Also $B(d_{ij}(x))=N$ by telescoping.

With $D=d_{ij}(x)-t d_{ij}(a)$, expansion gives `residual`,

$$
F(x)=(2tC+1)N-(t^2 C+t)N_0+B\big(D(D-1)\big).
$$

The last term is nonnegative for integer spans. At $N=tN_0+1$, take each $s=0,\ldots,K$ and set $x_i=t a_i+[i>s]$. This puts one extra site into gap $s$. Every residual span is zero or one. All $K+1$ placements are distinct and attain the same lower bound. `count_sharp` proves that they exhaust the optima by the earlier upper bound. For example, $K=3,b=t=1$ gives $N=7$ and four optimal mark triples $(3,4,5),(2,4,5),(2,3,5),(2,3,4)$, each with mean traversal time $25$.

## Why subsets are needed

Take $N=8$, $\tau=2/3$, and ratios $(1/3,2/3)$ in that order. The placement $(4,6)$ has cost $429440/19683$. Moving the first mark left or right alone adds $32/729$ or $16/27$. Moving the second alone adds $128/2187$ or $2984/6561$. All four individual moves are feasible. Moving both marks left to $(3,5)$ gives the global minimum $427568/19683$.

The [independent checker](../scripts/check.py) verifies that example by exact elimination of the first-step equations. It compares linear systems with the explicit pair formula for 1,914 layouts on horizons through eight, tests all feasible unit moves, checks the loss, compares all pairs of optimal horizons and checks the growth bound. A separate enumeration checks the full set of optimizers in the multiplicity construction across 5,279 layouts. These computations illustrate the results and supply no premises to Lean.

## Relation to prior results

[Procaccia and Rosenthal, Proposition 2.2](https://arxiv.org/pdf/1109.0832#page=4) derive a quadratic objective and aligned equality cases for identical drifts on neutral background. The anchor in our sharp family has that continuous alignment. The extra site, integer residual and complete count concern the off-alignment case. [Lampert and Shapira, Theorem 3](https://arxiv.org/pdf/1210.6846#page=2) address asymptotic optimization with two different right biases. The [cyclic rearrangement setting](https://arxiv.org/abs/2609.11774) has different boundary conditions. Local tests for convex differences have a general basis in [Murota, Discrete Convex Analysis, Chapter 7](https://epubs.siam.org/doi/10.1137/1.9780898718508.ch7). The walk representation is what makes that approach available here.

The targets of this development are the finite characterization for the stated classes, the span-weighted quantitative bound, the full-chain example and the all-optima comparison across horizons. Literature coverage is incomplete and priority has no independent review.
