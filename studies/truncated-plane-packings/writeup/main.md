# Fractional matching after deleting edges of a truncated projective plane

Technical notes for the [Lean formalization](../lean/Main.lean).

## 1. The inverse problem

How much can a fractional matching recover by redistributing weight after edges disappear? Does the answer detect geometry in the missing set? Fix $q\ge 2$. Our setting is a linear intersecting $(q+1)$-partite hypergraph with one vertex from every part in each edge. Distinct edges meet in exactly one vertex. The packing problem has one variable $w_x\ge0$ per edge, with capacity one at each vertex. Write $\nu^*$ for the maximum total weight.

[Zoltán Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica 1 (1981), Corollary 5, p. 158](https://www.renyi.hu/~furedi/PUBS3/furedi_007_cca1981_fractional_matchings.pdf#page=4) gives the bound $\tau^*\le(r-1)\nu$ for $r$-partite hypergraphs. By fractional matching-cover duality this gives $\nu^*\le q$ here. The classical extremal example is a truncated projective plane. See [Francetić, Herke, McKay and Wanless, Introduction, pp. 1–2](https://arxiv.org/pdf/1508.00951v3). Our proofs derive the inequalities directly from incidences.

We ask for the value after deleting a specified set of edges, the two extremes as the location of the deletions varies, the complete equality conditions and the inverse statement for dense families given without a plane. These questions are formulated in this study. The integral covering number and the general Ryser conjecture are outside its scope.

### Coordinate convention

Write an edge as a row $x$ of symbols $x_i$ with $i$ ranging over the $q+1$ parts. The pair $(i,v)$ is a vertex. A *fiber* consists of rows with $x_i=v$. Symbols can be reused in different parts. Each family is a finite set of rows. The ambient symbol alphabet can be larger than the active symbols.

A nonstar family has no vertex in all rows. Its degrees are at most $q$. To see this, choose a row avoiding a given vertex and assign each row through the vertex its unique intersection part with the chosen row. These parts are distinct and avoid the given part. Lean packages the dimension, linear intersection and degree cap as `Family`, so the results also apply whenever these conditions are supplied directly. A star has $\nu^*\le1$.

An order-$q$ plane $P$ is a family of $q^2$ rows. Each part has exactly $q$ active symbols, each occurring $q$ times, and any two distinct parts realize every pair of active symbols exactly once. These conclusions follow in [Margins](../lean/Margins.lean). In the dual affine interpretation, rows are points, parts are directions and fibers are lines. In the hypergraph these are edges, parts and vertices respectively. Adding a point at infinity per direction and their common line recovers the usual projective-plane picture.

### Main result

Choose nonempty $H\subseteq P$ with $t=|H|$. Write

$$
 k_{iv}=|\{x\in H:x_i=v\}|,\qquad
 k_i=\max_v k_{iv},\qquad K=\sum_i k_i .
$$

The following are verified in [Main](../lean/Main.lean), [Budget](../lean/Budget.lean), [Allocation](../lean/Allocation.lean) and [Transfer](../lean/Transfer.lean).

1. For every deletion pattern,
   $$
   q-\frac tq \le \nu^*(P\setminus H)\le q-\frac{t}{K-t}.
   $$
   The upper expression is **exact if $K\ge t^2$**, in particular if $t(t-1)\le q$.
2. The lower value is attained exactly when in each part all *positive* occupancies $k_{iv}$ are equal. For any violation there is a constructive gain of at least $1/q^2$ over uniform packing. These statements need no smallness assumption.
3. Throughout $K\ge t^2$, the largest possible expression for a given $q,t$ is bounded by
   $$
   q-\frac{t}{q+1+\binom t2-t}
   =q-\frac{t}{q+\binom{t-1}{2}}.
   $$
   Equality holds precisely when no two distinct unordered pairs of deleted rows agree in the same part. Both extreme patterns exist in a common plane at every prime order $q>t^3$ and therefore at arbitrarily large orders for each positive $t$.
4. For a feasible packing $w$ on the surviving rows, let $X$ be its total weight and $a_{iv}$ the unused capacity at an active vertex of $P$. Put $U=q-t/(K-t)$. We have the exact identity
   $$
   (K-t)(U-X)=\sum_{i,v}(k_i-k_{iv})a_{iv}.
   $$
   In particular the unused capacity on vertices with $k_{iv}<k_i$ totals at most $(K-t)(U-X)$. In the exact regime this is a stability estimate for every near-optimum and it characterizes *all* optimal packings.
5. If only a nonstar family with $q^2-t$ rows is given and $t^2<q$, it extends uniquely to a plane on the same symbols. For $t>0$ the above exact formula and both equality tests therefore apply without guessing any embedding.

One deleted row costs $1/q$ and two cost $2/q$. Three deletions already distinguish collinear and noncollinear triples. For $q\ge6$, the losses are $3/q$ and $3/(q+1)$ respectively. In the second case the three pairs use distinct directions. At order seven the gain from moving the deletions out of a line is $3/56$.

The formal predicate `Exact F r` consists of an upper bound for every feasible packing and a witness attaining $r$. The universal bounds use that same direct language. In the informal notation, maxima exist by compactness of the finite packing polytope since each variable is between zero and one.

## 2. The first two gaps below the ceiling

Let $F$ be a family of size $b$, write $m_{iv}$ for its ordinary degrees and $B_{iv}$ for its weighted loads. For a packing of mass $X$ put $d=q-X$. Double counting against a fixed row $x$ gives

$$
\sum_i m_{i,x_i}=b+q,\qquad
\sum_i B_{i,x_i}=X+qw_x .
$$

Indeed every other row is counted once, and the row itself $q+1$ times. Consequently $b\le q^2$, the sum of count deficits $q-m_{i,x_i}$ on every row is $q^2-b$, and the sum of load deficits is $1+d-qw_x$. Keeping a single load deficit gives $qw_x\le d+B_{i,x_i}$. Summing this along a fiber of size $m$ and load $B$ gives

$$
(q-m)B\le md.
$$

For a nonempty family this forces $d\ge0$. If $qd\le1$, then $qB\le m$ on every fiber, using the displayed inequality for $m<q$ and the capacity for $m=q$. Summing in any part gives $qX\le b$. This has three consequences.

* If $d<1/q$, the family is a plane.
* If the family is incomplete and $d\le1/q$, then $b=q^2-1$ and $d=1/q$. Every fiber has $qB=m$, so the two double counts force $qw_x=1$ on every row. Conversely the uniform weights $1/q$ attain this value with exactly one row missing.
* In a plane, each part has total unused capacity $d$. Thus $1-qd\le qw_x\le1+d$ on every row. In particular the optimal weighting of the plane is unique.

There is another obstruction when $b\le q^2-2$. We claim $d\ge1/(q-1)$. Suppose the contrary. Then $qd<2$ and $qX>b$. Some fiber has positive excess $qB-m$. Choose one maximizing this excess. Its size is $m=q-1$, since size $q$ violates capacity and $m\le q-2$ gives $qB\le m$ by the local inequality.

Every row through this fiber has a second deficient vertex, by the count deficit identity. Its load is at most $B$, by maximality of the excess and its size at most $q-1$. Keeping the two load deficits gives $qw_x\le d-1+2B$. Summing over the fiber yields

$$
(q-1)d\ge q-1-(q-2)B\ge1,
$$

a contradiction. The first loss is sharp. The second bound isolates the first two values, without any optimality claim for its constant. See [Gap](../lean/Gap.lean) and [Second](../lean/Second.lean).

## 3. Reconstruction from the observed family

Suppose $b=q^2-t$ and $t^2<q$. The count deficit identity gives $m_{iv}\ge q-t$ at each active vertex. Each part contains at least $q$ symbols since $b>q(q-1)$. With $n_i$ active symbols in part $i$, the first and second counts are

$$
\sum_v(q-m_{iv})=q(n_i-q)+t,\qquad
\sum_{i,v}m_{iv}(q-m_{iv})=bt .
$$

If some $n_i>q$, then $bt\ge(q-t)((q+1)t+q)$, giving $q\le t^2$. Thus every part has exactly $q$ symbols. If $t>0$ and no degree equals $q-1$, the second count gives $bt\le(q-2)(q+1)t$, which contradicts $t<q$.

Pick a fiber of size $q-1$ in part $i$ at symbol $v$. In each other part its rows occupy $q-1$ distinct symbols. Add the row with $v$ in part $i$ and the unique omitted symbol in each other part. This new row meets those $q-1$ rows just at $i$. An old row outside the fiber meets its $q-1$ rows in distinct other parts, leaving exactly one remaining part, where it must take the omitted symbol. Hence the new row meets every old row exactly once. The degree cap is automatic by injective projection to any other part of size $q$.

Any plane containing the current family must have the very same active symbols and must fill the chosen fiber with that new row. Induction proves existence and uniqueness in [Completion](../lean/Completion.lean). This is a direct coordinate version of a completion argument. Classical embedding theorems for linear spaces provide context, for example [Stinson's proof of a theorem of de Witte](https://cs.uwaterloo.ca/~dstinson/papers/J28.pdf). No priority claim is made for the idea of completing a dense partial geometry.

## 4. The deficit identity and the inverse map

Return to a plane $P$ and extend surviving weights by zero on $H$. Let $a_{iv}=1-B_{iv}$. The sum of the $a_{iv}$ within any part is $d=q-X$. Write $s(x)=\sum_i a_{i,x_i}$. The incidence identity gives $s(x)=1+d-qw_x$, exactly $1+d$ for a deleted row. Summing over the deleted rows,

$$
t(1+d)=\sum_{i,v}k_{iv}a_{iv}\le Kd.
$$

Moreover $K\ge q+t$ by comparing each maximum with the occupancy of a fixed deleted row's symbol. Rearrangement now gives both the bound and the exact penalty identity of Section 1.

To reverse this argument take any nonnegative deficit array with common part sum $d$. Define

$$
w_x=\frac{1+d-s(x)}{q}.
$$

The sum of $s$ over the $q$ rows of a fiber $(i,v)$ equals $qa_{iv}+qd$. Each other part contributes exactly $d$ because its symbols occur once each in the fiber. Thus the reconstructed loads are $1-a_{iv}$ and the total is $q-d$. To obtain a feasible packing it suffices to arrange $s(x)\le1+d$ on the plane, with equality on deleted rows. See [Coordinates](../lean/Coordinates.lean).

## 5. Constructing an optimal packing

Let $d=t/(K-t)$, so $Kd=t(1+d)$. The assumption $K\ge t^2$ gives $td\le1+d$. In each part with $k_i>1$ put all $d$ units of unused capacity on one largest deleted fiber. Write $c$ for the number of remaining parts, those with $k_i=1$. A deleted row $x$ receives this allocation in at most $t-1$ parts, since each such fiber contains another deleted row and they meet $x$ in distinct parts. Let $a_x$ count these receipts. Its residual requirement

$$
r_x=1+d-d a_x
$$

is strictly positive. Summing over deleted rows gives $\sum_x r_x=t(1+d)-d(K-c)=dc$, so $c>0$. In each of the $c$ parts allocate $r_x/c$ to the symbol of deleted row $x$. Each such symbol is unambiguous since these parts have only singleton occupied fibers. This constructs exactly the desired score $1+d$ on the missing rows.

For a surviving row $y$, at most $t$ of its symbols lie in occupied fibers. Each such symbol has deficit at most $d$. Thus $s(y)\le td\le1+d$. This verifies feasibility under the inverse map. Every positive deficit lies on a largest occupied fiber. In fact, *any* deficit array with those margins, that support and the prescribed deleted-row scores works. Conversely every optimum has those properties by the penalty identity. The formal proof includes the construction `bank`, the general score bound `score_cap` and the complementary condition `optimal_iff`.

### Limits of the formula

The condition $K\ge t^2$ is sufficient. Unconditional equality fails. As a diagnostic example outside the Lean proof, use the plane on $\mathbb F_3$ whose rows are $(a,b,b-a,b-2a)$. Remove all rows with $a=0$ and also the row with $(a,b)=(1,0)$. Then $K=9$ and $t=4$, so the bound gives $11/5$. The two remaining symbols in part zero limit total weight to 2. Putting weight $1/2$ on each row indexed by $(1,1),(1,2),(2,0),(2,1)$ attains 2. [The integer script](../scripts/check.py) checks this example.

## 6. Endpoint rigidity even beyond sparse deletions

Uniform weights $1/q$ on survivors give $(q^2-t)/q=q-t/q$. If the nonzero occupancies in each part are equal, every deleted row sees the maximum in every part. The identity $\sum_i k_{i,x_i}=q+t$ gives $K=q+t$, and the upper bound matches the uniform value. Conversely $K=q+t$ forces equality in every coordinate comparison for each deleted row, hence flat occupancy.

If in one part there are two symbols $v,z$ with $0<k_{iv}<k_{iz}$, increase the surviving weights at symbol $v$ by $1/q^2$ and decrease those at $z$ by the same amount. Any surviving fiber of size at most $q-1$ still has load at most $(q-1)(q+1)/q^2$. In a full fiber in the chosen part neither change occurs. In a full fiber of another part each sign occurs once, so the changes cancel. The net gain is $(k_{iz}-k_{iv})/q^2>0$. This proves the uniform optimality criterion for *all* deletions. In the empty deletion case the plane already has the uniform optimum.

The other end depends on counting the ordered pairs of distinct deleted rows. They meet exactly once, so

$$
t(t-1)=\sum_i\sum_v k_{iv}(k_{iv}-1)\ \ge\
\sum_i k_i(k_i-1)\ \ge\ 2\sum_i(k_i-1).
$$

Thus $K\le q+1+\binom t2$. Both inequalities are equalities exactly when every part has maximum at most two and at most one symbol with occupancy two. This is `Sparse` in [Peaks](../lean/Peaks.lean). In the regime of exactness, the formula is strictly increasing in $K$ for fixed positive $t$, giving the claimed characterization.

## 7. Sharpness in prime orders

Let the symbols be a finite field $E$ of size $q$. The row for $(a,b)\in E^2$ has value $a$ in direction $\infty$ and value $b-sa$ in direction $s\in E$. Distinct pairs agree in exactly one direction, either $\infty$ if their first coordinates agree, or the unique ordinary slope otherwise. Hence all $q^2$ rows give a plane. Any $t\le q$ points on one fiber have flat occupancy.

For the opposite extreme choose $t$ elements $S$ of the field whose sums of *distinct* pairs are all different up to exchanging the summands. At each step discard the forbidden set $\{a+b-c:a,b,c\in S\}$. It contains $S$ and has size at most $|S|^3$. Thus $q>t^3$ suffices for the greedy construction. Deleting the rows $(a,a^2)$ for $a\in S$ gives each pair a distinct direction, since its slope is the sum of the parameters. This argument works also in characteristic two. [Patterns](../lean/Patterns.lean) and [Examples](../lean/Examples.lean) give the constructions. `unbounded` uses arbitrarily large prime fields. No optimality of the field-size cutoff is intended.

## 8. Scope, tests and prior art

* All denominators in the value formulas are strictly positive on the stated domain. The only natural-number subtractions occur in counting steps with explicit subset or positivity proofs. The degree and occupancy sums and expressions for costs are over the reals.
* The case $t=0$ is treated by `full_value`. The fraction $t/(K-t)$ is only asserted for nonempty $H$. The completion theorem includes $t=0$. All uniqueness assertions concern fixed labeled parts and symbols.
* The [exact arithmetic checks](../scripts/check.py) use ordinary integer arrays. They exercise 3,155 deletion patterns, 2,383 constructed optimal packings and 2,447 transfers. These tests and numerical linear programs used for exploration have no role in the Lean proofs.
* On 2026-12-27 the search covered all 178 existing study records, concurrent worktree subjects, the cited literature, and web and arXiv searches for fractional packing in intersecting multipartite hypergraphs, truncated-plane edge deletion, linear spaces and embedding results. Queries aimed at Google Scholar, zbMATH, MathSciNet, OEIS, Erdős Problems and formalization repositories have uneven coverage. No equivalent sparse-deletion formula and uniform optimality criterion were located. Priority remains unverified.
* The study is an Apache-2.0 formalization and technical exposition. The formal results can be checked against [the audit](../lean/Audit.lean). No outside classification or finite certificate is assumed, and no peer review is claimed.
