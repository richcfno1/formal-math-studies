# Three subspaces under constrained edits

## The inverse question

In a three-arm representation, each arm injects into the same finite-dimensional space $V$. Identify its image with a subspace. Hold two arms $B,C$ fixed. Suppose we know the relative ranks of the remaining arm $A$ and receive a new request for those ranks. How much of $A$ can survive the change? Could we choose representatives once and for all, so that any two requests share the largest possible subspace?

These questions have different answers. Every request has an optimal lift from any given source. A simultaneous choice for all requests can already fail in dimension three. The same rank analysis yields an exact local-to-global criterion for families of requests and a sharp repair rule for the three distributive identities.

Throughout, $V$ has dimension $N$ over an arbitrary commutative field, and $rX=\dim X$. Write $W=B\cap C$ and $H=B+C$. The sum symbol for subspaces denotes linear span, with no independence assumption. Define the **frame**

$$
f=(K,O,L,R,0)=(rW,N-rH,rB-rW,rC-rW,0).
$$

Thus $N=K+O+L+R$. The four capacities can vanish separately or together. The formal theorem `frame_exists` realizes every such composition in any space of the right dimension. First choose $B$ of rank $K+L$ using the two full anchors. Next choose $C$ relative to the two identical anchors $B,B$ with $K$ dimensions inside and $R$ dimensions outside.

## Five measurements and six inequalities

Write $p=P(A)=(k,o,b,c,d)$, where

$$
\begin{aligned}
k&=r(A\cap W), &o&=rA-r(A\cap H),\\
b&=r(A\cap B)-k, &c&=r(A\cap C)-k,\\
d&=r(A\cap H)-k-b-c.
\end{aligned}
$$

The size $|p|=k+o+b+c+d$ is $rA$. In particular these five integers are an invertible recoding of the five ranks in the question. The last coordinate measures a failure of distributivity,

$$
d=r(A\cap(B+C))-r((A\cap B)+(A\cap C)).
$$

Inclusion of the second space in the first gives $d\ge0$, with equality exactly when they coincide. For example, three distinct lines in a plane have $d=1$ over any field. The combinations $u=b+d$ and $v=c+d$ are the ranks of the images of $A\cap H$ in $H/C$ and $H/B$ respectively.

Define $p\preceq q$ by componentwise comparison of

$$
I(p)=(k,o,b,c,u,v).
$$

This explains why one additional comparison is useful. Enlarging a diagonal line to its supporting plane changes $(b,c,d)$ from $(0,0,1)$ to $(1,1,0)$. The projections retain their ranks throughout, although $d$ falls. The relation is monotone for inclusion. For $Y\subseteq Z$ the difference $r(A\cap Z)-r(A\cap Y)$ is the rank of the image in $Z/Y$, so it is monotone in $A$. The Lean proof `slice_mono` derives this directly by modularity of dimension. All six components have this form. The identities

$$
|p|=k+o+u+c=k+o+b+v
$$

show that size increases strictly along a strict comparison. Equality of sizes forces all six components to agree.

**Lifting theorem.** A profile occurs exactly if all five entries are nonnegative and $p\preceq f$. Call this condition fitting the frame. For every $A$ and every fitting $q$,

* $P(A)\preceq q$ exactly when some $T\supseteq A$ has $P(T)=q$.
* $q\preceq P(A)$ exactly when some $S\subseteq A$ has $P(S)=q$.

These are assertions about the given representative, so an orbit transitivity theorem is unnecessary.

### Constructing a line extension

For $x\notin A$ put $A'=A+\langle x\rangle$. The rank $r(A'\cap Y)$ increases by one exactly when $x\in A+Y$. Indeed $rA$ gains one, while $r(A+Y)$ gains one precisely in the complementary case. Apply the rule to $W,B,C,H$ simultaneously. The feasible moves used in `LineMoves` are as follows.

| Room needed | Witness | Nonzero increments |
| --- | --- | --- |
| $k<K$ | $x\in W\setminus A$ | $k$ gains one |
| $o<O$ | $x\notin A+H$ | $o$ gains one |
| $u<L$ | $x\in B\setminus(A+C)$ | $b$ gains one |
| $v<R$ | $y\in C\setminus(A+B)$ | $c$ gains one |
| $u<L,\ v<R$ | the sum of the preceding two witnesses | $d$ gains one |
| $d>0$ | $x\in (A+B)\cap(A+C)$ outside $A+W$ | $b,c$ gain one and $d$ loses one |

For the fifth row, $x+y\in A+B$ would give $y\in A+B$, and the other side is symmetric. For the last row the quotient of the indicated intersection by $A+W$ has dimension $d$ by two applications of the rank sum formula. These arguments also work in characteristic two.

To reach a larger fitting profile, first address a strict $k$ or $o$ inequality. If the target has smaller $d$, both $b,c$ must have room by the projection inequalities. Use the last row. Otherwise increase $b$ or $c$ when it falls short, and use the diagonal move when only $d$ falls short. Each move stays below the target. The size gap falls by one, proving extension by induction. Starting from the zero space gives realizability.

For restriction, take annihilators. The profile with respect to the two annihilator anchors becomes

$$
M_f(p)=(O-o,K-k,R-c-d,L-b-d,d).
$$

The new frame is $M_f(0)$. The map is injective, preserves fitting, and reverses the six comparisons. The rank identity $rX+rX^\circ=N$ and exchange of sums and intersections prove the formula. Extend in the dual space and take the preannihilator. This proves restriction without choosing a pairing on $V$.

## Optimal overlap and the distance formula

For two fitting profiles $p,q$, denote the six coordinatewise minima by $\bar k,\bar o,\bar b,\bar c,\bar u,\bar v$. They need not be the incidence data of a single profile. For example, the minima for $(0,0,1,1,0)$ and $(0,0,1,0,1)$ would impose two different values for $d$.

Take the profile

$$
z=\left(\bar k,\bar o,\bar b,\bar c,
\min(\bar u-\bar b,\bar v-\bar c)\right).
$$

This is nonnegative and below both profiles. Every common lower profile has size at most

$$
\Omega(p,q)=\bar k+\bar o+
\min(\bar u+\bar c,\bar v+\bar b)=|z|,
$$

by the two expressions for size. Thus $z$ maximizes size. This claim of optimality requires neither uniqueness nor a greatest lower bound.

Let $P(A)=p$. Restrict $A$ to $S$ of profile $z$, then extend $S$ to $T$ of profile $q$. The intersection $A\cap T$ contains $S$. It cannot be larger, since its own profile is a common lower profile. This proves `optimal_meet`. In particular, if

$$
\ell(A,T)=rA-r(A\cap T),\qquad
D(A,T)=\ell(A,T)+\ell(T,A),
$$

then deletion and insertion allowances $x,y$ suffice exactly when $|p|-\Omega\le x$ and $|q|-\Omega\le y$. Both minima are attained by the same target. This is a statement about upper bounds on the losses.

The distance between the fibers, realized from any prescribed source, is

$$
\begin{aligned}
\rho(p,q)&=|p|+|q|-2\Omega(p,q)\\
&=|\Delta k|+|\Delta o|+
\max\left\{|\Delta u|+|\Delta c|,\ |\Delta v|+|\Delta b|\right\}.
\end{aligned}
$$

Here $\Delta$ subtracts the second profile's coordinate from the first. Expand $a+b-2\min(a,b)=|a-b|$ in each of the two expressions for $\Omega$. Each branch is an ordinary sum of absolute differences. Together they separate all profiles, giving a metric. In the other direction the metric recovers the order,

$$
\rho(p,q)=|q|-|p|\quad\Longleftrightarrow\quad p\preceq q.
$$

The proof compares $|p|$ to the size of $z$ using strict monotonicity.

Theorem `lift_path` starts from a prescribed $A$ and recursively chooses a nearest lift for each subsequent profile of a sequence indexed by the natural numbers. All consecutive distances are exact. For a sequence with additive distances on every ordered triple of successive segments, triangle inequalities and the lower bound $D\ge\rho$ force equality between any two chosen lifts. This is `geodesic_path`. A repeated request on an arbitrary path may receive a different representative on its next visit.

## When one choice works for every pair

A section selects one representative $F(p)$ for each fitting profile. It preserves all distances exactly if and only if it preserves the order. The forward direction follows from the order test above and its elementary analogue for $D$. Conversely $F(z)$ lies under both chosen representatives, giving equality in the optimal overlap bound.

**Selection theorem** (`global_section`). An isometric section exists exactly when

$$
L=0\quad\text{or}\quad R=0\quad\text{or}\quad L=R=1.
$$

For necessity suppose $L\ge2,R\ge1$. Suppress the zero $k,o$ entries and consider the four triples

$$
a=(1,0,0),\quad b_0=(0,0,1),\quad
p=(1,1,0),\quad q=(1,0,1).
$$

Both $a,b_0$ are below both $p,q$. An ordered section would put both smaller spaces inside the intersection of the larger ones. The intersection profile would have $b\ge1$ from $a$, $c+d\ge1$ from $b_0$, $c\le0$ from $q$, and $b+d\le1$ from $p$. This is impossible. Exchanging the anchors gives the other obstruction.

For sufficiency choose nested chains realizing the pure $k$ and $o$ coordinates. Choose a space $X$ of profile $(0,0,L,R,0)$. Inside it choose nested chains for pure $b,c,d$, with maximum lengths $L,R,\min(L,R)$. The restriction theorem supplies all these chains by stepping down from the top of each chain. The two terminal pure side spaces span $X$, as their join already has size at least $L+R$.

Map a profile to the sum of its five chain entries. In each allowed frame either $d=0$ or $b=c=0$. The five individual lower bounds therefore force the profile of the sum to dominate the input in all six coordinates. The sum of the ranks is an upper bound, so equality follows. Monotonicity is immediate unless $d$ decreases. In that case $L=R=1$, the new profile has both side ranks full, and the earlier diagonal lies in their span $X$. This finishes the construction.

The obstruction in dimension three and the positive case in dimension four below illustrate that the two quotient ranks matter independently of the ambient dimension.

## Arbitrary families and the sharp Helly number

Consider a nonempty family $(p_i)_{i\in I}$ of fitting profiles. Representatives may be chosen freely, with one exception. Prescribe any representative of one distinguished profile $p_a$. For which $t$ can the intersection of all chosen representatives have dimension at least $t$?

The expression for $\Omega$ remains valid using six minima over $I$. Each minimum exists because the coordinates are nonnegative integers, even when $I$ is infinite. The maximizing profile is obtained by the same formula for $z$. Restrict the prescribed representative to a space of that profile and extend independently to every other request.

An equivalent formulation in `intersection_test` uses only the inequalities

$$
t\le k_i+o_j+\min\{u_l+c_m,v_l+b_m\}
\qquad(i,j,l,m\in I).
$$

Repetitions are allowed. To see sufficiency, choose witnesses minimizing $k$ and $o$, then use one pair minimizing $u,c$ and another minimizing $v,b$. The two inequalities give the bound on $\Omega$. To test whether the span can have rank at most $t$, apply this intersection test to $M_f(p_i)$ at threshold $N-t$. This follows by taking annihilators of sums in `span_test`. The optimizing families for intersection and span can be chosen separately.

### The exact number of requests to inspect

Set $a_f=\#\{j:f_j>0\}$ among the four capacities $K,O,L,R$. For each $1\le t\le N$ put

$$
h_f(t)=\min\{a_f,N-t+1\}.
$$

**Threshold theorem** (`sharp_threshold`, `threshold_witness`). An intersection of dimension at least $t$ can be realized, even with the distinguished representative prescribed, if and only if every subfamily of at most $h_f(t)$ requests separately permits such an intersection. The local choices can vary by subfamily, with no preassigned representative. This uniform bound cannot be reduced for any frame and any indicated $t$.

For the upper bound, suppose the four-index test fails. One of the two decompositions of size,

$$
X_1(p)=(k,o,u,c),\qquad X_0(p)=(k,o,b,v),
$$

has a choice of witnesses $w_j$ for its four coordinates whose sum is less than $t$. The witnesses need not be distinct. In this decomposition define the four deficits

$$
\delta_j=f_j-X(p_{w_j})_j.
$$

They are nonnegative integers with sum greater than $N-t$. Keep only positive deficits. There are at most $a_f$ of them. If there are more than $N-t+1$, retain any $N-t+1$ of them. The sum retained still exceeds $N-t$ by integrality. A common lower profile of the retained witnesses must lose at least this much size from the frame. Taking the image of the retained coordinates under $j\mapsto w_j$ produces a failing subfamily of the asserted cardinality. This proves `small_obstruction`.

For the lower bound let $s$ be any set of $h_f(t)$ positive capacity positions. Reserve one unit in each selected position. The remaining capacities sum to $N-h_f(t)\ge t-1$, so fill them greedily to a vector $x$ of size exactly $t-1$. Append a zero diagonal to each of the following four-coordinate vectors. For $i\in s$ request

$$
p_i=x+\sum_{j\in s\setminus\{i\}} e_j.
$$

All requests fit the frame and have the same size. Any common lower profile has all four entries of $X_0$ bounded by $x$, since each reserved position is omitted once. Even a positive diagonal cannot raise its size above $t-1$. After omitting any request $p_i$, the profile $x+e_i$ witnesses feasibility for the others. The argument includes a one-request obstruction, where the intersection over no requests is the whole ambient space.

`shared_iff` proves the bridge to actual subspaces for each finite set of indices, including the empty set. `threshold_witness` uses labels in $\mathrm{Fin}\,4$ and a subset $s$ of the exact required size. Unused labels receive fitting profiles and impose no intersection condition.

For instance, take $K=O=L=R=1$ and $t=1$. Use the four requests obtained by omitting one of the four units from $(1,1,1,1)$. Every triple permits a line. All four together do not. By the selection theorem an isometric section nevertheless exists. The two phenomena coexist over every field, as shown by `four_space`.

## Which defects and ranks can be reached?

Define $\operatorname{def}(A,B,C)=d$. Vary $A$ alone and fix nonnegative deletion and insertion budgets $x,y$. Let $e$ be the requested new defect.

**Defect interval** (`defect_range`). A target exists precisely for the integers in the following closed interval,

$$
\begin{aligned}
\max(0,d-x-y)&\le e,\\
e&\le\min(d+x+y,\ u+y,\ v+y,\ L-b+x,\ R-c+x,\ L,\ R).
\end{aligned}
$$

Call these inequalities the window $W_f(p,x,y,e)$. For necessity let $z=P(A\cap T)$, $q=P(T)$. Along a comparison of profiles, each of the six monotone coordinates changes by at most the size gap, since each is a summand in one of the two decompositions of size. The difference $d=u-b$ then changes by at most that gap in either direction. Applying this twice gives $|e-d|\le x+y$. Also $u(q)\le u+y$ and $b(q)\ge b-x$, with the corresponding bounds for $v,c$. Combining these with $e\le u(q)\le L$ and $e\le L-b(q)$, and the right-hand versions, proves every upper bound.

For sufficiency there are two constructions.

* If $e\le d$, write $d-e=\alpha+\beta$ with $\alpha=\min(x,d-e)$ and $\beta\le y$. Use the target $(k,o,b+\beta,c+\beta,e)$. A common lower profile $(k,o,b,c,d-\alpha)$ costs at most $\alpha$ deletions and $\beta$ insertions. Geometrically, remove $\alpha$ diagonal directions and split $\beta$ of the remaining ones.
* If $e\ge d$, put $s=e-d$ and choose
  $$
  \alpha=\max(0,s-y,b+e-L),\qquad
  \beta=\max(0,s-y,c+e-R).
  $$
  The upper bounds imply $\alpha\le\min(b,s,x)$ and $\beta\le\min(c,s,x)$. Use the target $(k,o,b-\alpha,c-\beta,e)$. It fits by the capacity terms in the maxima. A common lower profile is
  $$
  (k,o,b-\alpha,c-\beta,d+\min(\alpha,\beta)).
  $$
  The associated costs are $\max(\alpha,\beta)$ and $s-\min(\alpha,\beta)$. Both meet their limits.

These lower profiles certify feasibility through `budget_iff`. They need not prescribe the exact intersection rank of every possible lift.

### Prescribing the output dimension

Let $n=|p|$ and prescribe rank $m$ in addition to defect $e$. Necessarily

$$
n-x\le m\le n+y,\qquad e\le m\le N-e.
$$

The second bound follows by using $d\le rA$ both in the original and the dual space. The two directed costs differ by $n-m$, so the exact effective budgets are

$$
x'=\min(x,y+n-m),\qquad y'=\min(y,x+m-n).
$$

**Joint inverse theorem** (`rank_and_defect`). The two displayed rank bounds together with $W_f(p,x',y',e)$ are necessary and sufficient. No congruence restriction is missing.

For sufficiency first lift any target $T$ of defect $e$ using the effective budgets. They satisfy $n-x'=m-y'$. If $rT>m$, hold its diagonal rank at $e$ and decrease the other four coordinates to a total of $m-e$. The new profile is below the old one and can be realized by a subspace $S\subseteq T$. If $rT<m$, apply this argument to annihilators and return to obtain $S\supseteq T$.

In the shrinking case $\ell(S,A)\le\ell(T,A)$, since the rank of the image modulo $A$ cannot grow. In the enlarging case $\ell(A,S)\le\ell(A,T)$ by monotonicity of intersection. At rank $m$, the equality of the effective residual ranks guarantees the other budget automatically. This is the key step of `adjust_rank`.

For example, take complementary three-spaces as anchors and let $A$ be a two-plane in the right anchor. It has profile $(0,0,0,2,0)$. Two deletions without insertion cannot produce positive defect. One exchange at fixed rank can realize defect one. Defect two is still impossible because $u+y=1$. See `asymmetric_example` for the arithmetic and `frame_exists` and `realized_iff` for realization.

## Repair when all three arms can move

Allow each arm its own deletion and insertion limits $(x_i,y_i)$ and its own choice to preserve rank. Define

$$
w_i=
\begin{cases}
x_i+y_i & \text{if the rank may vary},\\
2\min(x_i,y_i) & \text{if the rank is fixed}.
\end{cases}
$$

The defect is cyclically invariant. Expanding by the modular dimension identity gives

$$
d=rA+rB+rC+r(A\cap B\cap C)
-r(A\cap B)-r(B\cap C)-r(C\cap A)-r(A+B+C).
$$

Hence the three equations typified by $A\cap(B+C)=(A\cap B)+(A\cap C)$ hold simultaneously exactly at defect zero.

**Repair theorem** (`repair`, `exact_repair`). For $e\le d$ the final defect can equal $e$ exactly when $e\ge0$ and $d-e\le w_1+w_2+w_3$. In particular the least attainable defect is $\max(0,d-\sum_i w_i)$.

Indeed each arm can reduce the current defect by any integer through the smaller of its allowance $w_i$ and the current defect. For free rank this is the lower half of the interval theorem. For fixed rank use $m=n$ in the joint inverse theorem, where both effective budgets become $\min(x_i,y_i)$. All upper constraints already hold at the current defect. They continue to hold for any smaller nonnegative value. This includes odd reductions at fixed rank.

For necessity change one arm at a time in any proposed solution. At each step the decrease is at most $w_i$ by the same inequalities. For sufficiency, change the arms cyclically, reducing by the largest amount allowed without falling below $e$. The hypotheses of the single-arm theorem are valid for each updated pair of anchors. The sum condition forces the last step to reach $e$. This argument avoids assumptions about compatible decompositions of all six original and edited spaces.

## Prior work

* Ian Seong's [two-vertex stabilizer study](https://doi.org/10.37236/13188), [preprint abstract and Section 1](https://arxiv.org/pdf/2407.06239v1), starts with two vertices in the finite Grassmann graph of equal-rank spaces. It assumes $N>2k\ge6$ and anchor distance strictly between $1$ and $k$. Its local problem concerns the stabilizer action on neighbors of one vertex. The questions here use all ranks, arbitrary anchor positions and arbitrary fields. No statement about the structure constants of the local graph is needed.
* The three-injection diagram is the inward-oriented $D_4$ quiver. The Boolean pieces and double triangle in the three-subspace problem are classical. See Y. Watatani, [Theorem 1, p. 126](https://www.kurims.kyoto-u.ac.jp/`kyodo/kokyuroku/contents/pdf/1935-14.pdf#page=2), reporting Brenner's finite-dimensional classification. P. Magyar, J. Weyman and A. Zelevinsky record the [equivalent distributive identities before Lemma 2.2](https://www.math.utah.edu/`ptrapa/math-library/magyar/magyar-weyman-zelevinsky-Sp.pdf#page=10). The formal argument uses no classification theorem and makes no claim of a new classification of triples.
* P. Magyar's [Bruhat order for two flags and a line](https://arxiv.org/abs/math/0201104) gives rank criteria for a degeneration order. The comparison here is about subspace inclusion inside one ambient space, including changes of dimension.
* The distance $D$ is the usual subspace distance. See R. Kötter and F. R. Kschischang, [Section 3](https://arxiv.org/pdf/cs/0703061v2). The inverse questions here ask for optimal representatives under prescribed relative ranks.

The search through 2026-12-26 is recorded in [metadata](../metadata.json). Related classifications may yield other proofs of individual ingredients. No claim of priority follows from a search.

## Checks and boundaries

The Lean proofs use integer ranks with nonnegativity established for actual profiles. The arithmetic proof steps also apply at zero capacities. The unrestricted threshold test assumes a nonempty index type with a distinguished index, while the small subfamily test permits the empty subfamily. The sharpness construction assumes $1\le t\le N$. At $t\le0$ every fitting family qualifies, and at $t>N$ none does. Statements about simultaneous realizations allow choosing representatives of each request. To see why two fixed representatives would change the problem, let both anchors be zero and prescribe two distinct lines in a plane. The lines have identical profiles. One fixed line and a free request could share that line, whereas the two prescribed representatives intersect in zero.

The [finite search](../scripts/check.py) represents each binary subspace as a set of vectors, enumerates spaces by repeatedly extending by a line and compares actual intersections with the formulas. For every capacity composition through dimension four, and three selected compositions in dimension five, it checks realization, upward and downward inclusion, optimum overlap, and all boxes of directed budgets from zero through the ambient dimension. Through dimension four it also intersects sets of possible lower profiles for every family of at most four distinct requests at each nontrivial threshold. Counts are 73 frames, 56,759 source and target-profile pairs, 104,620 source and budget pairs, and 128,408 family and threshold pairs. The script also tests isometric selection by backtracking on all 70 frames through dimension four and varies three arm limits independently in 512 cases for a two-dimensional diagonal in binary four-space. These computations are independent tests. Generality over fields, unbounded dimensions, infinite index sets and every frame comes from the [Lean development](../lean/Main.lean).
