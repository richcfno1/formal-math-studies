# Sharp ordinal harm frontiers under noncompliance

## Question and scope

An encouragement trial records assignment, treatment received and a finite ordered outcome. A treatment may help one individual and hurt another. What fraction of the entire population could have a treated outcome below a threshold that depends on the same person's untreated outcome?

[Gabriel, Sachs and Jensen (2024)](https://academic.oup.com/biomet/article/111/4/1429/7644298) study the strict and weak benefit probabilities for the instrumental-variable model in Figure 1(c). In Section 3, immediately before Result 1, they write “General valid and tight symbolic bounds may exist in this setting”. Their Results 1–4 give answers separately for small alphabets through seven levels, with and without a no-defier assumption. The general question here is prompted by that discussion. It is not a numbered conjecture from the article.

The construction below uses eight maxima over outcome levels, followed by two eliminations on a system of fixed size. It works for **every nondecreasing threshold** and **every interval of defier shares**. The key step is to keep just two masses of never-takers and always-takers that can escape the event. They control both switcher tables at once.

Write $K=n+1$ with levels $0,\ldots,n$. The source's general notation counts levels, while the set displayed in Results 1–4 runs from zero through $K$. Either indexing convention is covered because $n$ is arbitrary, including zero. For any nondecreasing $d$ with values in $\{0,\ldots,K\}$, define

$$
H_d=\Pr\{Y(1)<d(Y(0))\}.
$$

Larger outcomes are better. The source's $\psi$ and $\theta$ equal $1-H_d$ with $d(i)=i$ and $d(i)=i+1$, respectively. An interval $[L,U]$ for $H_d$ thus gives $[1-U,1-L]$ for the corresponding benefit probability. The signed shift $d(i)=\min(K,\max(0,i+\delta))$ gives $\Pr\{Y(1)-Y(0)<\delta\}$ for any integer $\delta$, proved in `IV.gain_event`. On an ordinal scale, a fixed shift presupposes a meaningful choice of coding. Arbitrary monotone thresholds allow uneven spacing.

Each interval is sharp **for one event at a time**. Combining endpoints across events may require incompatible latent laws. In particular the relative effect $\Pr\{Y(1)>Y(0)\}-\Pr\{Y(1)<Y(0)\}$ requires a joint optimization. The study addresses population identification with exact data. Sampling uncertainty and inference are separate issues.

## Model and compatibility

Let assignment $Z$ be binary with both arms present. It is independent of the complete response type $(D(0),D(1),Y(0),Y(1))$. Receipt is $D=D(Z)$ and the observed outcome is $Y=Y(D)$. These equations encode consistency and exclusion. No ordering of the two potential outcomes is imposed. For each level, define the conditional **joint** probabilities

| Receipt and outcome | $Z=0$ | $Z=1$ |
| --- | --- | --- |
| $D=0,Y=i$ | $R_i$ | $r_i$ |
| $D=1,Y=i$ | $s_i$ | $S_i$ |

All entries must be nonnegative. Denote the sum of a vector by $|p|$. The two column totals are $|R|+|s|=|r|+|S|=1$. These are the only assumptions in `IV.Valid`. In particular, the instrument need not be relevant and the first stage may have either sign.

Use four nonnegative tables indexed by $(Y(0),Y(1))$. Their names indicate $(D(0),D(1))$.

| Table | Type | Entries observed as margins |
| --- | --- | --- |
| $C$ | Complier $(0,1)$ | Row under $Z=0$, column under $Z=1$ |
| $F$ | Defier $(1,0)$ | Row under $Z=1$, column under $Z=0$ |
| $N$ | Never-taker $(0,0)$ | Row under both arms |
| $A$ | Always-taker $(1,1)$ | Column under both arms |

Set $p_N=\operatorname{row}N$ and $q_A=\operatorname{col}A$. The two remaining tables have margins

$$
C:(R-p_N,S-q_A),\qquad F:(r-p_N,s-q_A).
$$

The same $p_N,q_A$ must work in both pairs. Require $l\le f\le h$ for the total defier mass $f=|F|$. In particular $[0,1]$ leaves defiers unrestricted and $[0,0]$ enforces monotone receipt. These finite linear conditions are exactly [`IV.Fits`](../lean/Model.lean). Their total mass is one by `IV.Fits.mass`. A response law gives the displayed equations by marginalizing. Conversely a solution gives the probabilities of all $4K^2$ response types. Assigning an independent binary $Z$ to that law recovers both conditional data columns. Lean starts at the finite table equations.

Define

$$
u_i=\min(R_i,r_i),\quad v_i=\min(S_i,s_i),\qquad
P=|r|,\quad Q=|s|.
$$

Then $0\le p_N\le u$ and $0\le q_A\le v$ componentwise. Their masses are $P-f$ and $Q-f$. Consequently the full compatible interval of defier shares is

$$
\boxed{\quad \max(l,P-|u|,Q-|v|)\le f\le\min(h,P,Q).\quad} \tag{1}
$$

Sufficiency follows by filling each capacity to the required mass and coupling equal residual margins. [`IV.share_iff`](../lean/Identification.lean) proves both directions. This compatibility interval agrees with [Noack, Section 5.1.1, equations (14)–(15)](https://claudianoack.github.io/LATE_2026.pdf#page=15), since the supremum of the signed mass of a subset of a finite alphabet is the sum of its positive coordinates.

If (1) is empty, the identified set is empty. This includes reversed windows. Computing endpoint numbers without checking (1) would then have no inferential meaning.

## Formula

For a margin $p$, write $p^-(k)=\sum_{i<k}p_i$ and $p^+(k)=\sum_{i\ge k}p_i$. Let $m$ be the first index with $d(m)=K$, with $m=K$ if there is none. Put $b=d(0)$.

A never-taker in row $i<m$ can avoid the event by setting its unobserved treated value to $K-1$. Rows from $m$ onward incur loss for every possible treated value. An always-taker in column $j\ge b$ can avoid loss by setting its untreated value to zero. Earlier columns always incur loss. The two useful masses and their capacities are

$$
x=p_N^-(m),\quad y=q_A^+(b),\qquad
X=u^-(m),\ E=u^+(m),\ Y=v^+(b),\ G=v^-(b).
$$

The feasible triples $(f,x,y)$ satisfy

$$
l\le f\le h,\quad 0\le x\le X,\quad 0\le y\le Y,\quad
0\le P-f-x\le E,\quad 0\le Q-f-y\le G. \tag{2}
$$

Eliminating $f$ gives the following eleven inequalities, denoted by $W$.

$$
\begin{aligned}
&l\le h,\qquad 0\le x\le X,\qquad 0\le y\le Y,\\
&P-h-E\le x\le P-l,\qquad Q-h-G\le y\le Q-l,\\
&P-Q-E\le x-y\le P-Q+G.
\end{aligned} \tag{3}
$$

Indeed, a feasible $f$ runs from $\max(l,P-x-E,Q-y-G)$ to $\min(h,P-x,Q-y)$. In particular the two diagonal inequalities preserve the common defier mass.

For $k$ ranging over all $K$ levels set $a_k=\min(k,m)$ and $b_k=d(k)$. For each of $(p,q)=(R,S),(r,s)$ compute four intercepts indexed by $(i,j)\in\{0,1\}^2$.

$$
B_{pq}^{ij}
=\max_k\left[
 -p^-(a_k)-q^+(b_k)
 +i\{u^-(a_k)-X\}
 +j\{v^+(b_k)-Y\}
\right]. \tag{4}
$$

Define the two envelopes and their combined value

$$
M_{pq}(x,y)=\max_{i,j}(B_{pq}^{ij}+ix+jy),
\qquad
J(x,y)=1-x-y+M_{RS}(x,y)+M_{rs}(x,y).
$$

**Exact reduction.** Every feasible triple in (2) admits a complete law with $H_d=J(x,y)$, and every law with those masses has $H_d\ge J(x,y)$. Thus $H_d\le z$ is attainable exactly when (3) and the following sixteen inequalities have a solution.

$$
(i+i'-1)x+(j+j'-1)y
 \le -1-B_{RS}^{ij}-B_{rs}^{i'j'}+z
 \qquad (i,j,i',j'\in\{0,1\}). \tag{5}
$$

The Lean statements are [`IV.Fits.lower`, `IV.Cell.lift` and `IV.frontier_iff`](../lean/Reduction.lean) and [`IV.system_iff`](../lean/Formula.lean). Only the prefix sums and maxima in (4) depend on the alphabet size once the capacities have been computed.

### Removing the last two unknowns

Write a row of (3) or (5) as $(a,b,c,t)$ meaning $ax+by\le c+tz$. Keep rows with $a=0$ as $(b,0,c,t)$. For every pair $a_i<0<a_j$ generate

$$
(a_j b_i-a_i b_j,\ 0,\ a_j c_i-a_i c_j,\ a_j t_i-a_i t_j).
$$

All remaining rows can be discarded. This is Fourier–Motzkin elimination. The generated comparison says the lower bound on $x$ from row $i$ lies below the upper bound from row $j$. Apply the same operation again to eliminate $y$. For compatible data all final rows with $t=0$ hold automatically, as some sufficiently large budget is feasible. The lower endpoint is

$$
L_d=\max\left(\{0\}\cup\{-c/t:\ t>0\text{ in a final row}\}\right). \tag{6}
$$

All budget coefficients are nonnegative throughout. A witness can be found by setting $z=L_d$, choosing a feasible $y$ from the once-eliminated system and then a feasible $x$ from the original one. [`IV.projection_iff`](../lean/Eliminate.lean) handles general finite systems, including empty sets of lower or upper constraints. The specialized [`IV.threshold`](../lean/Formula.lean) proves that a budget is realizable precisely when it is at least (6).

The expression requires $O(K)$ arithmetic and comparisons for a given threshold using cached prefixes and suffixes, followed by a fixed number of row operations. This arithmetic count describes the formula and the endpoint part of the [Python implementation](../scripts/check.py). The directly formalized sums do not cache repeated evaluations. Explicitly displaying all four dense latent tables takes $O(K^2)$ space.

## Why the reduction is sharp

### One switcher table

For any equal-mass margins $p,q$ with total $T$, the minimum over couplings of the mass of $j<d(i)$ is

$$
\lambda=\max_{0\le k<K}\{q^-(d(k))-p^-(k)\}. \tag{7}
$$

A cut at $k$ proves necessity. Of the column mass below $d(k)$ at most $p^-(k)$ can come from rows below $k$. The rest incurs loss because $d$ is nondecreasing. The cut at zero ensures $\lambda\ge 0$, and $\lambda\le T$.

For sufficiency form row intervals $I_i=[p^-(i),p^-(i+1))$ and column intervals $J_j=[q^-(j),q^-(j+1))$. The entry at $(i,j)$ is

$$
|I_i\cap(J_j-\lambda)|+|I_i\cap(J_j+T-\lambda)|.
$$

Here bars denote interval length. The two translates partition the required mass, giving exactly the two margins. In the first copy every column $j<d(i)$ ends at or before $p^-(i)$, by (7). Only the second copy can incur loss, and its total mass is $\lambda$. No normalization is needed, even when $T=0$. [`IV.transport_iff`](../lean/Transport.lean) proves this with differences of minima and telescoping sums. This is the ordered coupling step. Related strict and weak comparisons with known margins appear in [Lu, Ding and Dasgupta (2018)](https://doi.org/10.3102/1076998618776435).

### Shared margins

Apply (7) to the residual pair $p-p_N,q-q_A$ with common mass $T_{pq}$. The cut expression equals

$$
T_{pq}-p^-(k)-q^+(d(k))+p_N^-(k)+q_A^+(d(k)).
$$

For $k>m$ the threshold equals $K$ and replacing $k$ by $m$ only increases this expression, since the residual row margin is nonnegative. This justifies $a_k$ in (4) even when $d$ reaches the top early. For $m=K$ the original cuts remain unchanged.

For every admissible pair of shared margins,

$$
\begin{aligned}
p_N^-(a_k)&\ge [x-X+u^-(a_k)]_+,\\
q_A^+(b_k)&\ge [y-Y+v^+(b_k)]_+.
\end{aligned} \tag{8}
$$

Here $[t]_+=\max(0,t)$. The first inequality holds because the capacity of the rows from $a_k$ through $m-1$ is $X-u^-(a_k)$. The second uses the capacity of columns from $b$ through $b_k-1$.

Crucially, **one pair of margins attains (8) for every cut in both switcher tables**. Fill $x$ into rows below $m$ from right to left up to capacity $u$. Fill the remaining $P-f-x$ in rows from $m$ onward in the same direction. Fill $y$ into columns from $b$ onward from left to right up to capacity $v$, and fill $Q-f-y$ in earlier columns. Condition (2) guarantees that all four fills exist. The prefix and suffix identities are [`IV.attain_pre` and `IV.attain_post`](../lean/Fill.lean).

The two positive parts in (8) are maxima over the two binary choices in (4). Interchanging finite maxima gives minimum switcher loss $T_{pq}+M_{pq}(x,y)$ for these simultaneous fills. [`IV.envelope_lower` and `IV.envelope_upper`](../lean/Cuts.lean) prove the comparison and attainability.

### Combining the types

Put every unobserved treated value of never-takers at the top, and every unobserved untreated value of always-takers at zero. This yields exact stayer loss $P-f-x+Q-f-y$. Use the two explicit rotations for the switcher tables. The four table masses sum to one, so the switcher mass terms and stayer losses sum to $1-x-y$. Adding the two envelopes proves the formula for $J$. The construction also works when a stratum is absent or an entire side of a fill is empty.

### Upper endpoint and interior

Reverse treatment and assignment simultaneously and exchange the two potential outcomes. On data this sends $(R,r,S,s)$ to $(S,s,R,r)$, denoted by $o^\star$. The complier and defier tables are transposed, and the two stayer tables exchange places and transpose. In particular the defier fraction is preserved. Define the dual threshold by

$$
d^\star(j)=\#\{i:d(i)\le j\}.
$$

Monotonicity gives $i<d^\star(j)$ exactly when $d(i)\le j$. Thus the two events are complementary, $d^\star$ is nondecreasing and $d^{\star\star}=d$. These statements include empty and full events. The proof in [Ordinal.lean](../lean/Ordinal.lean) uses finite suprema of initial segments to express their lengths.

The sharp upper endpoint is $U_d(o)=1-L_{d^\star}(o^\star)$. Mix the two full latent laws for the endpoints entrywise. Because the observable equations are linear and the defier interval is convex, the mixed law remains admissible. This proves the exact identified interval [`IV.identified`](../lean/Identification.lean). [`IV.fixed_iff`](../lean/Identification.lean) gives the joint region for a specified defier fraction and probability. The interpolation proof treats coincident endpoints separately before any division.

### No-defier check against the small-alphabet formulas

For a compatible window $[0,0]$, the entire defier table vanishes. Then $p_N=r$, $q_A=s$ and the complier margins are $p=R-r$, $q=S-s$. The strict benefit interval specializes to

$
\left[
\max_{0\le k\le K}\{p^-(k)-q^-(k)\},\
1-r_{K-1}-s_0-\max_{0\le k<K}\{q^-(k+1)-p^-(k)\}
\right].
$

For the lower endpoint, the stayers can tie and the complier lower bound is the transposed version of (7). For the upper endpoint, the only unavoidable stayer failures are the top control row and bottom treated column. Subtract their mass and the minimum complier failure from one. For $K=4$ this expands to the four-level no-defier $\theta$ expressions in the [source authors' code example](https://github.com/sachsmc/ordinal-bounds#example-usage). The exact script checks the specialization on 120 compatible synthetic inputs, including ten at $K=4$.

## Sensitivity and optimality of the constant

Let $I=[\max(P-|u|,Q-|v|),\min(P,Q)]$. Assume $I$ is nonempty. Write $V_d(f)$ for $L_d$ computed with $l=h=f\in I$.

1. **Convexity.** Mixing the minimizing laws at $f,g$ interpolates both their shares and their costs. Hence $V_d$ is convex. Formula (6) gives a piecewise affine description, since the elimination coefficients on unknowns and budget are independent of $f$ and the constants are affine in $f$.
2. **Window phases.** Choose any optimal share $t$ from the unrestricted problem. For every compatible $[l,h]$ an optimal share is $\max(l,\min(h,t))$. To see this, the clipped share lies between $t$ and every constrained minimizer. A mixture of their laws can reach it without increasing the constrained minimum. Thus the value is $V_d(h)$ when $h<t$, $V_d(l)$ when $l>t$, and $V_d(t)$ when the window contains $t$. [`IV.phase`](../lean/Sensitivity.lean) proves that a single $t$ works for all compatible intervals even when the optimum is nonunique.
3. **Uniform sensitivity.** Move from $f$ to $g$ starting with a minimizing law at $f$. Replace $x$ by $\min(X,\max(0,x+f-g))$ and $y$ by $\min(Y,\max(0,y+f-g))$. Condition $g\in I$ guarantees (2) at $g$. Each usable mass changes by at most $|g-f|$. Every slope in (5) belongs to $\{-1,0,1\}^2$, so $J$ increases by at most $2|g-f|$. Lifting at $g$ and reversing the roles gives
   $$
   |V_d(g)-V_d(f)|\le 2|g-f|.
   $$
   The Lean proof is [`IV.fixed_lipschitz`](../lean/Sensitivity.lean). Complementation transfers the same modulus to the upper endpoint.

**The constant two is necessary.** On two levels let $R=r=(0,1/2)$ and $S=s=(1/2,0)$, and count strict harm. For any $0\le f\le 1/2$, both switcher tables have mass $f$ at $(1,0)$. Every switcher is harmed. The never-takers and always-takers can all tie, or all be harmed, by the missing-outcome choices. The exact interval is $[2f,1]$. [`IV.binary_example`](../lean/Main.lean) proves both endpoints for the entire continuum of $f$, including both endpoints of its domain. The first stage here is zero, which the model explicitly permits.

## Worked example

Use counts in units of $1/13$ with three levels.

| Level | $R$ | $r$ | $S$ | $s$ |
| --- | ---: | ---: | ---: | ---: |
| 0 | 4 | 3 | 3 | 4 |
| 1 | 0 | 1 | 4 | 3 |
| 2 | 2 | 2 | 0 | 0 |

The overlaps are $u=(3,0,2)$ and $v=(3,3,0)$. Let $t=13f$. Equation (1) gives $1\le t\le6$, so the observations rule out a no-defier model. For strict harm $d=(0,1,2)$ all stayer mass is usable, forcing $13x=6-t$ and $13y=7-t$. In mask order $00,01,10,11$ the two intercept vectors in counts are $(-4,-7,-6,-12)$ and $(-4,-7,-6,-11)$. Substituting in $J$ gives

$$
13V_d(t/13)=\max(2-t,0,2t-8).
$$

The minimum is attained throughout $2\le t\le4$. At $t=4$ an explicit minimizing law has the following nonzero cells in counts.

| Type | Cells $(Y(0),Y(1))$ and masses |
| --- | --- |
| $C$ | $(0,1)$ with mass 4 |
| $F$ | $(0,0)$ with mass 1, $(0,1)$ with mass 2, $(1,1)$ with mass 1 |
| $N$ | $(2,2)$ with mass 2 |
| $A$ | $(0,0)$ with mass 3 |

All four margins reproduce the displayed data. No one is harmed. With unrestricted defiers the harm interval is $[0,9/13]$ and the strict benefit interval is $[0,7/13]$. The discontinuous rule $d=(0,3,3)$ instead counts $Y(0)\ge1$ and gives $[3/13,9/13]$. The [exact script](../scripts/check.py) checks these numbers and half-unit defier shares against the formula. The numerical example illustrates the general theorems and is separate from the Lean binary sharpness result.

## Independent checks and limits

The script builds the formula in rational arithmetic and reconstructs both latent witnesses, checking all observed cells, nonnegativity, total defier mass and realized cost. Its independent oracle expands integer observations into two equal lists of individuals, one for each assignment arm. A permutation pairs individuals across arms. Pairs with unchanged receipt must agree on the observed outcome. For changed receipt both potentials are known, and for unchanged receipt every missing outcome can be tried.

The oracle retains the defier count and minimum and maximum loss for each compatible permutation. Splitting a transport plan into individual units yields a doubly stochastic matrix. A permutation decomposition preserves the forbidden edges because those entries are zero. Thus the convex hull of recorded points gives the unconstrained two-dimensional set. Intersecting its segments with each window boundary also tests fractional restrictions. This oracle uses no threshold cut or fill argument.

There are 1,014 exact comparisons, including all monotone rules on the sampled one-, two- and three-level tables, fractional windows, incompatible observations and reversed windows. Nine larger cases through $K=64$ check the direct witnesses. These tests are outside the proof trust chain. The [audit](../lean/Audit.lean) exposes all definitions and theorem signatures. [Nanoda](../verification/nanoda.json) independently checks the exported dependencies of all named declarations. The Lean proof works over real masses, including zero. Clipped thresholds use integer arithmetic before conversion to naturals, and every division in the endpoint formula has a strictly positive denominator.

### Relation to earlier work

The four-stratum model, complete-margin coupling bounds, compatibility test and Fourier–Motzkin elimination all have prior uses. [Kamat](https://arxiv.org/abs/1807.01661) studies identifying content of monotonicity for binary outcomes. [CausalSmith, CSWP-2026-019](https://causalsmith.org/papers/pid_slate_benefit_partialtransport_v1/) uses ordinal threshold methods under selection for survivor compliers. Here the target is the full population, including both kinds of stayers and potentially positive defier mass. The claim of interest is the simultaneous two-margin optimization for arbitrary monotone events and the resulting fixed-size elimination, explicit lifts and sensitivity results.

The [metadata](../metadata.json) records sources and search scope. The search found no matching general formula. That is a limited search result. Lean checks the mathematical statements given the table model. It does not certify historical priority, substantive instrument validity or external interpretation of an outcome coding.
