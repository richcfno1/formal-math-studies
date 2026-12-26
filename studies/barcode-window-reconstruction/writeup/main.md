# Recovering an interval multiset from short queries

## What the instrument sees

Take a multiset of closed integer intervals in $\{0,\ldots,n-1\}$. A bar may be a singleton. Store its multiplicity at its left endpoint and its endpoint separation. A rank query counts covering bars, including multiplicities.

$$
R(i,d)=\sum_{a\le i}\sum_{e\ge 0\,:\,a+e\ge i+d} B(a,e).
$$

All indices are natural numbers. The table is extended by zero whenever $i+d\ge n$. Fix $w\ge0$. Only entries with $d\le w+1$ are observed, including the prescribed zero padding. Thus even the narrowest instrument sees both singleton and adjacent queries. In Lean the input is a total integer table. All results ignore its values outside the observed strip.

We ask for the entire family of exact completions, its one-coordinate projections and a single feasible representative minimizing the worst sup error in rank. The width convention excludes observation of singleton counts alone. That last problem motivates this one but has different boundary data.

### Example

On four vertices use singleton counts $(3,3,3,3)$ and adjacent counts $(2,2,2)$. For the three missing queries $[0,2],[1,3],[0,3]$ the two extreme vectors are $(1,1,0)$ and $(2,2,2)$. A least radius-one centre is $(1,1,1)$. One barcode realizing it consists of one copy each of $[0,3],[0,0],[0,1],[1,2],[2,3],[3,3]$. Any radius smaller than one fails on the last coordinate.

The vector $(2,2,1)$ lies in the coordinate box and has the same radius. It violates $2+2\le2+1$, a necessary inequality for counting covering intervals. Thus even a plausible rule for rounding a centre can give an impossible answer. This vector is precisely $\min(U,L+1)$ in the missing coordinates. The negative test is formalized in `asymmetry`.

## Local feasibility and inversion

A nonnegative zero-padded table is a rank table exactly when it decreases on extending either endpoint and satisfies the diamond inequalities

$$
R(i,d+1)+R(i+1,d+1)\le R(i+1,d)+R(i,d+2).
$$

To invert, set $S(0,d)=R(0,d)$ and $S(i+1,d)=R(i+1,d)-R(i,d+1)$. Then $B(i,d)=S(i,d)-S(i,d+1)$. The first difference counts the bars starting at a specified vertex and covering a specified endpoint. The second selects an exact end. At row zero nonnegativity follows from monotonicity. On other rows it follows from a diamond. The finite sums telescope in both directions. [Intervals](../lean/Intervals.lean) proves both identities on signed tables under the support condition, as well as the positive characterization.

It suffices to impose just those tests which lie entirely in the observed strip. To prove this, shift the origin of the offset by $w$ and write

$$
X(i,k)=R(i,w+k),\qquad H_i=X(i,0),\qquad E_i=X(i,1).
$$

The residual chain has length $\max(n-w,0)$. A bar of separation at least $w$ contributes as if its right endpoint had been moved left by $w$. Shorter bars have disappeared from this part of the table. The boundary conditions are $0\le E_i\le\min(H_i,H_{i+1})$, with the final heights zero. Any valid residual table with this boundary can be glued back. Indeed a diamond starting at $d<w$ lies entirely in the strip, and one starting at $d\ge w$ lies entirely in the residual table. The same check works for the one-step inequalities. This proves the sufficiency step once we construct a residual solution. The support condition is automatic by extending to the right endpoint and using its zero height.

## Independent transition choices

For each $i$ choose any nondecreasing integer function $F_i$ of Lipschitz constant at most one, with $F_i(0)=0$ and $F_i(H_{i+1})=E_i$. Propagate by

$$
X(i,0)=H_i,\qquad X(i,k+1)=F_i(X(i+1,k)).
$$

The functions preserve order, fix zero and can only contract consecutive drops. Those facts give both monotonicities and the diamond. For the converse, let $m$ be the residual length. A canonical extension of the forced values is

$$
F_i(x)=\min_{0\le k\le m}
\left(X(i,k+1)+\max(0,x-X(i+1,k))\right).
$$

It is a minimum of nondecreasing contractions. Summing diamonds along a row shows that the drop from any sampled value to a later one bounds the corresponding drop of the prescribed outputs. At a sample point this makes every term at least the required output and makes the corresponding term equal to it. The zero sample at $m$ covers all padding. This proves surjectivity of the construction. The choices off the samples need not be unique. See [Flows](../lean/Flows.lean) and `representations` in [Windows](../lean/Windows.lean).

Taking all the smallest and all the largest admissible rules on the visited range gives two simultaneous extremes. On the residual chain they obey

$$
L(i,k+1)=\max(0,L(i+1,k)+E_i-H_{i+1}),\qquad
U(i,k+1)=\min(U(i+1,k),E_i).
$$

Both start from $H$. These formulas give feasible tables without searching. Every other table lies between them by induction. Patching back keeps every inequality and both equalities on the strip. Henceforth $L,U$ denote the patched tables when used at the original offsets. Uniqueness of the barcode is equivalent to $L=U$ by rank inversion.

## The erosion argument

For any feasible $X$ and nonnegative integer $s$ define $T_s X=\max(L,X-s)$. This table is feasible and $T_sT_t=T_{s+t}$. The boundary and both monotonicities are immediate. The diamond is the issue.

Work on the shifted table, and label its diamond by $A=X(i,k+1)$, $B=X(i+1,k+1)$, $M=X(i+1,k)$ and $D=X(i,k+2)$. Use subscripts to denote the corresponding entries of $L$. If both terms on the left come from the same table, use that table's diamond. For a mixed choice $A_L+B-s$, put $g=H_{i+1}-E_i$. Then $A_L=\max(0,M_L-g)$ and $D\ge B-g$ by the drop inequality. If $A_L>0$ we have

$$
A_L+B-s=M_L-g+B-s\le M_L+D-s.
$$

The two terms on the right are bounded by the clipped right side. If $A_L=0$, use $B\le M$ and nonnegativity. For the other mixed choice reverse the direction. Specifically $B_L=\max(0,M_L-h)$ with $h=H_{i+k+1}-E_{i+k+1}$, and $D\ge A-h$. The reverse recurrence for $L$ follows inductively from its forward recurrence because each subtracted gap is nonnegative. This proves `erode_fit` in [Envelopes](../lean/Envelopes.lean).

Two geometric consequences are useful.

* $T_sX$ is the least point of the feasible closed sup ball about $X$ of radius $s$. Any member must dominate both $L$ and $X-s$.
* These least points trace a discrete geodesic until they reach $L$. If some coordinate has slack at least $t$, its decrease between $s$ and $t$ is exactly $t-s$ for $0\le s\le t$. No coordinate can decrease faster. This is `geodesic` in [Main](../lean/Main.lean).

Taking $X=U$ visits every integer in every individual coordinate interval. A query value $z$ is reached at time $U(i,d)-z$. Different queries can require different times.

## Minimax and perturbations

A feasible centre $Y$ has worst rank error at most $s$ exactly when $U-s\le Y\le L+s$. Necessity follows from the two attained extremes. Sufficiency follows by sandwiching all feasible tables. Thus every gap must be at most $2s$. When this holds, $T_sU$ meets both inequalities and is the least such centre. Decode it to obtain a genuine barcode. The rank argument and its transfer to barcode quantifiers are in [Fibre](../lean/Fibre.lean). Zero padding covers the empty chain and the case where the whole triangle is observed.

Now compare two feasible strips differing by at most $\delta$ in each entry. At offset $w+k+1$ the upper change is at most $\delta$. The lower change is at most $(2k+1)\delta$. Both bounds start at $\delta$ on the last observed diagonal. The minimum recurrence preserves the first bound, while each further lower transition introduces one more edge and one more height error. Clipping $U-s$ against $L$ at two possibly different times $s,t$ gives the bound

$$
\max\{(2k+1)\delta,\ \delta+|s-t|\}.
$$

For sharpness take $w=0$, $n=k+2$, and $m=(2k+1)\delta$. Compare constant valid heights and edges $(m,m)$ with $(m+\delta,m-\delta)$, zero padded at the end. Both strips pass all local tests. Across the entire chain the lower ranks are $m$ and zero. [Stability](../lean/Stability.lean) proves this for every natural depth and nonnegative integer error. This sensitivity comparison requires both input strips to be feasible. Arbitrarily corrupted, inconsistent strips would require a separate projection step.

## Context and checks

[Ashley, Bjerkevik, Curry, Decker and Green](https://arxiv.org/pdf/2602.09011#page=2) study how many barcodes share a Betti curve. Our question fixes more data and optimizes error inside the fibre. Rank inversion has extensive precedents, including [Kim and Mémoli](https://arxiv.org/abs/1810.11517) and [Botnan, Oppermann and Oudot](https://arxiv.org/abs/2107.06800). The finite inversion here is included to connect the formal statements about tables to statements about actual intervals.

There is also a coupling interpretation. The surviving bars have prescribed start counts $H_i-E_{i-1}$ and end counts $H_i-E_i$, with $E_{-1}=0$. Couple a start $a$ to an end $b$ with $a\le b$. The query at $i\le j$ counts $a\le i$ minus the joint cumulative count at $(i,j-1)$. Thus maximizing all ranks amounts to minimizing this cumulative distribution, as in the directional coupling of [Nutz and Wang, Theorem 2.2 and Corollary 2.4](https://arxiv.org/pdf/2002.08717). Pairing ordered starts with ordered ends gives the opposite extreme. The study develops the integer transition parametrization and the geometry between these extremes. No priority claim is made.

[Direct enumeration](../scripts/exhaust.py) checks all multisets of at most four bars for $1\le n\le6$ and $0\le w<n$. The bar count equals the sum of singleton counts minus the sum of adjacent counts because each bar contributes one more vertex than edge. Each tested fibre is therefore exhaustive despite the limit of four bars. At $n=6$ the script checks 12,650 multisets and 65,482 fibres across the six widths, of which 6,662 have multiple elements. It independently tests projections, clipping from every member and least centres against all members of each fibre.
