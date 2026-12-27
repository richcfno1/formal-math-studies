# Which weighted geometric medians are attainable?

## A finite sample question

Three reports of weight one are each constrained to a closed ball of radius three. An additional report has weight $12/5$ and can be placed anywhere. A projection argument gives an upper bound of five on the distance of a geometric median from the center. Does some sample attain five?

In $\mathbb R^3$ the answer is yes. At a median five units away, the three constrained reports can contribute unit vectors whose axial components are $4/5$ and whose transverse components form an equilateral triangle of side $3/5$. In $\mathbb R^2$ the answer is no. Three signed lengths $3/5$ cannot cancel. To justify the latter conclusion one must rule out a different way to attain the bound, such as reducing one length by moving a report towards the axis. More generally, one must decide whether such a move could improve the *corrected* bound when exact cancellation is impossible.

Here we solve this optimization for individual ball radii and arbitrary nonnegative weights, then use its proof to control the positions of reports in every sample close to the threshold. The key step is a one-coordinate improvement with an explicit remainder. This leads to a weighted partition problem in one transverse dimension and a linkage construction in two.

## 1. Model and statement

Let $E$ be a real inner product space and fix a unit vector $u$. The proposed median is $m=D u$ with $D>0$. A finite set $I$ labels reports $z_i\in E$ of weights $w_i\ge0$ with independent constraints $\|z_i\|\le R_i$. The radii are nonnegative. One more report $b\in E$ has weight $B\ge0$ and no location constraint. Write

$$
f_J(y)=\sum_{i\in J}w_i\|y-z_i\|.
$$

We ask whether there exist locations $z_i,b$ satisfying all constraints and

$$
f_I(m)+B\|m-b\|\le f_I(y)+B\|y-b\|\qquad\text{for every }y\in E .
$$

The definition `Reach` in [Reports](../lean/Reports.lean) uses $r_i=R_i/D$. Its input is a finite set in an arbitrary label type, so labels can have the same location or weight. There is no tie-breaking convention or assumption that the minimizer is unique.

Use the strict set $S=\{i\in I:r_i<1\}$ and put

$$
H=B+\sum_{i\in I\setminus S}w_i,\quad
c_i=\sqrt{1-r_i^2},\quad
a_i=w_i c_i,\quad b_i=w_i r_i,\quad
A=\sum_{i\in S}a_i,\quad L=\sum_{i\in S}b_i.
$$

Only labels in $S$ enter $c_i,a_i,b_i$. Here $b_i$ is a scalar length, while $b$ denotes the location of the unrestricted report. For a family of nonnegative lengths $s_i$ on $S$ define

$$
\begin{aligned}
P_S(s)&=\min_{T\subseteq S}\left|2\sum_{i\in T}s_i-\sum_{i\in S}s_i\right|,\\
U_S(s)&=\max\left(\{0\}\cup\left\{2s_j-\sum_{i\in S}s_i:j\in S\right\}\right).
\end{aligned}
$$

Both numbers are zero for an empty family. For $S\ne\varnothing$ the first can be computed by listing subset sums, the second from the largest entry and total.

**Exact reach criterion.** The following table gives an equivalence in each row.

| Geometry of $u^\perp$ | Necessary and sufficient condition |
| --- | --- |
| No unit vector | $\sum_{i\in S}w_i\le H$ |
| Unit vectors consist of one pair $v,-v$ | $A^2+P_S(b)^2\le H^2$ |
| Two orthogonal unit vectors exist | $A^2+U_S(b)^2\le H^2$ |

See `line_threshold`, `plane_threshold` and `space_threshold`. The three cases exhaust all spaces with the given unit axis. After choosing a transverse unit $v$, any transverse unit outside $\{v,-v\}$ has a nonzero component orthogonal to $v$. Normalization gives the second transverse unit. This is `dimension_split` in [Dimensions](../lean/Dimensions.lean). The argument needs neither completeness nor finite dimensionality.

## 2. Pooling and a force criterion

For fixed labels and locations, say that weight $H$ holds $m$ if

$$
f_S(m)\le f_S(y)+H\|y-m\|\qquad(y\in E).
$$

Any number of additional free reports of total weight $H$ can make $m$ a median exactly when this inequality holds. Indeed, their combined change in cost from $m$ to $y$ is at most $H\|y-m\|$ by the triangle inequality. Placing all the free reports at $m$ attains the upper bound simultaneously for all $y$. The same placement is allowed for each $i\notin S$, including when $r_i=1$. This proves the two reductions `pooled` and `reduce_core`. The holding inequality on $S$ is also necessary for the **original strict report locations** in every feasible sample.

All strict reports avoid $m$. Define $n_i=(m-z_i)/\|m-z_i\|$ and $F=\sum_{i\in S}w_i n_i$. Then $H$ holds $m$ exactly when $\|F\|\le H$.

[Forces](../lean/Forces.lean) proves both directions using two inequalities valid for $x\ne0$,

$$
0\le\|x+h\|-\|x\|-\left\langle\frac{x}{\|x\|},h\right\rangle
\le\frac{\|h\|^2}{2\|x\|}.
$$

The lower bound is Cauchy–Schwarz. For the upper bound, expand the nonnegative square $(\|x+h\|-\|x\|)^2$. Summing the lower bounds gives

$$
f_S(m)+(H-\|F\|)\|y-m\|\le f_S(y)+H\|y-m\|.
$$

Thus $\|F\|\le H$ suffices, and strict inequality gives a unique minimum for the pooled placement (`strict_growth`). Conversely substitute $y=m-tF$ with $t>0$ into the holding inequality and apply the upper bounds. With $C=\sum_{i\in S} w_i/(2\|m-z_i\|)$ we obtain

$$
\Delta=\|F\|^2-H\|F\|\le t\|F\|^2 C .
$$

If $\Delta>0$, taking $t=\Delta/(1+\|F\|^2 C)$ gives a contradiction. This proof also handles $F=0$.

## 3. Which unit forces can occur?

Fix one strict report, suppress its index and let $x$ be a unit vector. A location producing $x$ must be $m-tx$ with $t>0$. The identity

$$
\|D u-tx\|^2=D^2(1-\langle u,x\rangle^2)+(t-D\langle u,x\rangle)^2
$$

gives the complete answer. For an admissible location $z$, the projection $\langle u,m-z\rangle$ is at least $D(1-r)>0$. Consequently the unit force satisfies

$$
\langle u,x\rangle\ge c=\sqrt{1-r^2}.
$$

Conversely any unit $x$ with this projection bound arises at the location

$$
p(x)=D u-D\langle u,x\rangle x.
$$

Indeed $t=D\langle u,x\rangle>0$ and the identity gives $\|p(x)\|\le D r$. This point minimizes distance to the origin on the line of sight. At $\langle u,x\rangle=c$ the line is tangent to the bounding sphere, with unique feasible location $p(x)$. The case $r=0$ gives the single location zero.

It follows from `reach_caps` in [Caps](../lean/Caps.lean) that the strict problem is to attain a norm at most $H$ for a weighted sum of unit vectors from these caps. If $u^\perp$ contains no unit vector, each cap consists of $u$ alone. This proves the first row of the criterion.

## 4. A simultaneous tangency argument

Suppose a transverse unit exists. For a vector $y$ write $y_\perp=y-\langle u,y\rangle u$. For a cap vector $x$ we have $\|x_\perp\|\le r$. Let $y$ be the sum of all the *other* weighted forces. Choose a transverse unit $v$ antiparallel to $y_\perp$, or any transverse unit when $y_\perp=0$. Set $x'=cu+rv$. This belongs to the cap, lies on its boundary and satisfies

$$
\langle x,y\rangle-\langle x',y\rangle
\ge \langle u,y\rangle(\langle u,x\rangle-c),
$$

since $\langle x_\perp,y_\perp\rangle\ge-r\|y_\perp\|$. Both vectors have norm one. For weight $w\ge0$ the resulting quantitative comparison is

$$
\|y+wx'\|^2+2w\langle u,y\rangle(\langle u,x\rangle-c)
\le \|y+wx\|^2. \tag{1}
$$

The second term is nonnegative for the chosen $y$, because all the other forces stay in their caps. The direction of the chosen transverse unit can depend on $y$. Once a coordinate has been moved to its cap boundary it stays there throughout the remaining steps. Finite induction on the set of labels to be processed therefore produces an all-boundary configuration of no larger resultant norm. No limit, compactness or stationarity argument is needed.

By orthogonality this reduces the exact problem to

$$
\exists\, v_i\in u^\perp,\quad \|v_i\|=1,\quad
A^2+\left\|\sum_{i\in S} b_i v_i\right\|^2\le H^2.
$$

See `push_excess` and `push_boundary` in [Projection](../lean/Projection.lean), followed by `round_subset`, `all_tangent` and `reach_tangent` in [Tangency](../lean/Tangency.lean).

## 5. Two transverse geometries

### One transverse direction up to sign

In the plane $v_i$ must equal $v$ or $-v$. Write $T$ for the positive signs. The transverse sum is then $(2\sum_{i\in T}b_i-L)v$. Every subset is allowed, so the minimum norm is $P_S(b)$. [Plane](../lean/Plane.lean) formalizes both the lower bound and selection of a minimizing subset from the finite powerset.

In particular the least holding weight equals $A$ exactly when there exists a subset whose transverse lengths sum to half the total. This equivalence is `planar_partition` in [Parity](../lean/Parity.lean). The partition involves $w_i r_i$, which can differ from both the original weights and the radii.

### A transverse plane

Every resultant of lengths $b_i$ has norm at most $L$ and at least $U_S(b)$. For the lower bound isolate any one length $b_j$ and use the triangle inequality, obtaining $b_j\le t+(L-b_j)$ for resultant norm $t$.

In two available transverse directions **every** length $t$ between these bounds occurs. This is the classical robot arm annulus [described by O’Rourke, Chapter 1](https://beckassets.blob.core.windows.net/product/readingsample/3842090/9780521145473_excerpt_001.pdf#page=5). The constructive proof in [Triangle](../lean/Triangle.lean) and [Arms](../lean/Arms.lean) treats an empty list, zero lengths and collinear configurations as well.

Use as induction hypothesis the existence of a realization along the first coordinate, with target $(t,0)$, whenever

$$
0\le t\le L,\qquad 2b_j\le L+t\quad(j\in S).
$$

Remove a final arm of length $s$ and let $M=L-s$. Choose as predecessor length $p=\min(M,t+s)$. For every remaining $j$,

$$
2b_j\le 2M,\qquad 2b_j\le M+s+t,
$$

hence $2b_j\le M+p$. The proposed predecessor lies in the shorter annulus. Also $s\le M+t$ and $t\le M+s$ imply $s\le p+t$ and $t\le p+s$. Together with $p\le t+s$ these are precisely the triangle inequalities.

If $p,s,t>0$, set

$$
x=\frac{p^2+t^2-s^2}{2t},\qquad y=\sqrt{p^2-x^2}.
$$

We have $-p\le x\le p$. Rotate the shorter realization by the unit pair $(x/p,y/p)$ and use $((t-x)/s,-y/s)$ for the last arm. The sum is $(t,0)$. When $t=0$ the two lengths are equal and opposite directions work. When either $p$ or $s$ vanishes, align both along the first coordinate. This completes the induction. Embedding these two coordinates into $u^\perp$ gives `frame_reach`, and taking $t=U_S(b)$ proves the last row of the criterion in [Space](../lean/Space.lean).

The two transverse answers need not agree even when no single arm dominates. For example, lengths $2,3,4$ have zero polygon residual but minimum signed discrepancy one. Conversely when one length exceeds the sum of all others, taking it with one sign and every other length with the opposite sign already attains the polygon residual.

## 6. Contact stability

For the rest of this section consider the strict reports of a feasible sample and its effective holding weight $H$. Put $d_i=\langle u,n_i\rangle$ and define the nonnegative loss of contact

$$
E_i=\|z_i-p(n_i)\|^2+(D r_i)^2-\|z_i\|^2.
$$

The first term measures distance along the line of sight from its point closest to the origin. The other two terms give the slack in the squared radius constraint. Completing the square as in Section 3 gives

$$
E_i=D^2(d_i^2-c_i^2)\le 2D^2(d_i-c_i).
$$

Since $A\le\langle u,F\rangle\le\|F\|\le H$, `force_stability` in [Stability](../lean/Stability.lean) yields

$$
\|F_\perp\|^2\le H^2-A^2,\qquad
\sum_{i\in S}w_i E_i\le 2D^2(H-A).
$$

In particular at $H=A$ every positive-weight report in $S$ saturates its own constraint at $p(n_i)$.

A nonzero transverse obstruction makes $H=A$ unattainable. We can still deduce individual tangency at the actual threshold. Suppose a transverse unit exists. Let $K$ be a lower bound on the squared norm of **every** feasible cap resultant, where each vector is allowed to vary independently within its cap. In particular, `floor_plane` and `floor_space` permit $K=A^2+Q^2$ for the respective optimal correction $Q$.

Apply (1) to report $i$. The modified resultant has squared norm at least $K$, while the axial projection of the other forces is at least $A-a_i$. Therefore

$$
2w_i(A-a_i)(d_i-c_i)\le \|F\|^2-K.
$$

Combining with the identity for $E_i$ gives the bound of `sharp_contact` in [SharpContact](../lean/SharpContact.lean),

$$
w_i(A-a_i)E_i\le D^2(H^2-K). \tag{2}
$$

If $H^2=K$ and there are at least two positive-weight strict reports, every such report has $w_i(A-a_i)>0$ since $c_j>0$ on $S$. Thus all these reports must lie exactly at their tangent contacts (`threshold_contact`). Away from equality, for each $i$ with $w_i(A-a_i)>0$, the two nonnegative summands in $E_i$ are separately bounded by $D^2(H^2-K)/(w_i(A-a_i))$.

The second positive weight is essential. With one positive strict report of weight $w$ and $0<r<1$, the norm of its force equals $w$ for any location. Free mass $w$ at the proposed point holds it even when that report is at zero. There is then no requirement of tangency.

## 7. Exact outer radius and parity

Take a common physical radius $R\ge0$ for all constrained labels, and put $W=\sum_{i\in I}w_i$. For $D\le R$ all reports can coincide at the proposed point. For $D>R$ every label is strict and

$$
A=W\sqrt{1-(R/D)^2},\qquad Q=(R/D)Q_0,
$$

where $Q_0=P_I(w)$ in the plane or $U_I(w)$ in higher dimension. The homogeneity of these two finite extrema is proved in [Common](../lean/Common.lean). The resulting common-radius criterion is

$$
D\le R\quad\text{or}\quad
(W^2-B^2)D^2\le(W^2-Q_0^2)R^2.
$$

As $0\le Q_0\le W$, reach is unbounded when $B\ge W$. When $B<W$, `sharp_radius` identifies the exact upper endpoint as

$$
D_*=\max\left(R,\sqrt{\frac{(W^2-Q_0^2)R^2}{W^2-B^2}}\right).
$$

A positive $D_*$ is attained. If $D_*=0$ there are no positive distances and the origin itself is trivially possible. When $B<W$, the condition $B\le Q_0$ prevents any enlargement beyond $R$. At $B=Q_0=W$ reach is unbounded, as it is for every $B\ge W$. In a line, the original test directly gives $D\le R$ or $B\ge W$.

For $n$ unit weights the discrepancy is $n\bmod 2$. A subset of size $\lfloor n/2\rfloor$ attains it, and the parity of $2|T|-n$ rules out improvement. For $n\ge2$ the polygon residual vanishes. Thus the planar answer for odd $n$ replaces $n^2$ in the numerator of the square root by $n^2-1$, subject to the same maximum with $R$. See `parity_threshold` and `uniform_space`.

Returning to $n=3$, $R=3$, $D=5$ and $B=12/5$, we have $A=12/5$. The squared planar correction is $9/25$ while the spatial correction vanishes. [Main](../lean/Main.lean) proves `gap_example` about the original minimum predicate in the concrete Euclidean spaces on two and three coordinates. It also checks the line hypothesis on $\mathbb R$.

### Relation to the classical estimate

[Minsker, Bernoulli 21(4), 2015, Lemma 2.1(a), equation (2.2), p. 3 of the reprint](https://arxiv.org/pdf/1308.1334#page=3) gives a projection estimate in a Hilbert space with constant $(1-\alpha)/\sqrt{1-2\alpha}$ for $0<\alpha<1/2$. To compare constants, take $W=n$ unit constrained observations and integer $0<B<n$ free unit observations. With $\alpha=B/(n+B)$ the constant becomes $n/\sqrt{n^2-B^2}$, exactly the ratio $D_*/R$ in the higher-dimensional case with $R>0$. The present question fixes the number, weight and constraint of each label and asks for attainability. The equal-radius estimate itself and the linkage annulus are established results. We have not verified priority of the combined dimension tests and contact stability bounds.

## 8. Formalization and checks

The statements about positive distances require $D>0$. A label with $R_i=D$ passes into the pooled part before any normalization. The force calculation divides only by distances known to be positive. In the geometric constructions the triangle cases with a zero length are separated before division, and the square root arguments are proved nonnegative. The ratio in `sharp_radius` is used only under $0\le B<W$. Parity uses a natural remainder modulo two and a subset of size given by division by two. The signed sums, differences of squares and costs are real.

The [numerical exploration](../scripts/check.py) compares signed sums with polygon residuals, builds planar polygon witnesses and checks 50 random configurations per profile in each of dimensions two and three. It includes zero weights, zero radii, radii close to the proposed distance and identical radii. All 410 profiles passed. The floating-point comparisons are separate from the proof. The [audit](../lean/Audit.lean) prints 29 definitions, checks selected statements and prints the axiom dependencies of all 102 theorems. The independent [Nanoda run](../verification/nanoda.json) used these same 102 targets and checked 20,841 declarations including dependencies.

These are technical notes for the Lean formalization. They do not claim a solution for general norms, a distributional error probability or uniqueness at threshold. The fixed-axis theorem presupposes a unit direction. The zero-dimensional space has no such direction.
