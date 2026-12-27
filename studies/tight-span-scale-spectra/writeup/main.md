# A finite embedding test and the geometry of admissible scales

## 1. Objects and conventions

For a nonempty finite set $X$ with distance matrix $D$, consider the functions satisfying

$$
f(x)+f(y)\ge D(x,y)\qquad(x,y\in X).
$$

Call such a function **tight** if at each $x$ some $y$ gives equality. This defines the tight span $E(X)$ with the supremum metric. Diagonal inequalities give nonnegativity. Tightness implies pointwise minimality, since lowering any value would break an equality. Conversely a coordinate without an equality can be lowered slightly by finiteness. The triangle inequality and a tight mate at $x$ show $f(x)\le f(y)+D(x,y)$. We use the classical tight-span model discussed by [Dress](https://www.sciencedirect.com/science/article/pii/000187088490029X) and [Lang](https://arxiv.org/abs/1107.5971).

Let $Y$ be a nonempty finite set. Given a real matrix $L$ and a pseudometric $U$ on $Y$, we ask whether there exist $F_a\in E(X)$ such that

$$
L_{ab}\le \|F_a-F_b\|_\infty\le U_{ab}\qquad(a,b\in Y).
$$

The test allows asymmetric lower requirements. For a pattern metric $d$ take $L=U=sd$ with $s\ge0$. We include zero as the constant placement. Isometric embedding refers to positive scales and separated patterns.

For tight $f,g$, a lower requirement at level $r$ is equivalent to the existence of $x,y$ with

$$
f(x)+g(y)+r\le D(x,y).
$$

Indeed if $g(x)\ge f(x)+r$, take a tight mate for $g$ at $x$. Conversely the displayed inequality forces $g(x)\ge f(x)+r$ and $f(y)\ge g(y)+r$. Thus either orientation suffices. See `directed` and `reverse_witness` in [Geometry](../lean/Geometry.lean) and `sup_version` in [Main](../lean/Main.lean). Related paired witnesses appear in [Jørgensen and Lang, Lemma 3.1 and Section 4](https://arxiv.org/pdf/2206.08153#page=13). Here we keep one pair per prescribed lower bound and enforce their compatibility simultaneously.

## 2. A criterion on labels of the original host

Give each ordered pair $(a,b)\in Y^2$ two indices, with sources $a,b$ respectively. Denote the index set by $I$, the source map by $v$ and the involution exchanging ends by $i\mapsto\bar i$. Write $\ell_i=L_{ab}$ at **both** ends of the pair $(a,b)$. Assign a label $x_i\in X$ to each index. Repetitions are allowed. Put

$$
C_i=D(x_i,x_{\bar i})-\ell_i,\qquad
B_{ij}=D(x_i,x_j)-U(v_i,v_j).
$$

**Label criterion.** The required placement exists exactly when some label assignment admits real numbers $p_i$ satisfying

$$
p_i+p_{\bar i}\le C_i,\qquad p_i+p_j\ge B_{ij}\quad(i,j\in I).
$$

Necessity follows from the witnesses of Section 1 with $p_i=F_{v_i}(x_i)$. The second inequality follows from domination at $v_i$ and the distance upper bound between sources. Taking $j=i$ already gives $p_i\ge0$.

For sufficiency define the preliminary rows

$$
G_a(z)=\min_{i\in I}\big(p_i+U(a,v_i)+D(z,x_i)\big).
$$

They satisfy $G_{v_i}(x_i)\le p_i$ and all upper bounds. To check domination in a row, pick minimizing indices for two arguments $z,z'$. Apply the second certificate inequality to those indices and then the triangle inequalities of $U$ and $D$.

These rows need not be tight. Visit every host coordinate $z$ once and simultaneously replace the value there in every row $g$ by

$$
\max\big(0,\max_{w\in X}(D(z,w)-g(w))\big).
$$

This only lowers values. Domination persists, including at the diagonal. The new coordinate has a tight mate, using itself if the new value is zero. An earlier equality cannot be destroyed by a decrease preserving domination. To see why the distance bounds persist, compare two updated rows at $z$. A positive new value in the first row has a mate $w\ne z$. Compare with domination in the second row at that pair, and use the old upper bound at $w$. If the first new value is zero the inequality follows from nonnegativity.

At the end every row is tight and its designated upper values still hold. The first certificate inequalities give all lower bounds by Section 1. This finite sweep implements the lowering principle of [Lang, Proposition 3.1](https://arxiv.org/pdf/1107.5971#page=10). The formal argument is in [Lowering](../lean/Lowering.lean), [Cones](../lean/Cones.lean) and [Pins](../lean/Pins.lean).

## 3. Eliminating the auxiliary heights

For fixed labels use the directed weights

$$
w_{ij}=B_{i,\bar j}-C_j.
$$

The certificate is equivalent to the existence of a potential $q$ with $q_i-q_j\ge w_{ij}$. One direction takes $q=p$. For the other use

$$
p_i=\frac{q_i-q_{\bar i}+C_i}{2}.
$$

The paired sums equal their caps since $C_{\bar i}=C_i$. Adding the two potential inequalities indexed by $(i,\bar j)$ and $(j,\bar i)$ gives the remaining inequalities by symmetry of $B$. This is a special instance of the signed-sum methods behind [Miné's octagon domain](https://lara.epfl.ch/w/_media/fv20/theoctagonabstractdomain.pdf).

Starting from $W=w$, process each possible intermediate index $k$ by simultaneously replacing each entry by

$$
W'_{ij}=\max(W_{ij},W_{ik}+W_{kj}).
$$

**Finite test.** A potential exists exactly when the final diagonal has no positive entry. Every potential bounds every intermediate matrix by telescoping. Conversely, if the final diagonal is nonpositive, then so are all earlier diagonals. Each step enforces $W_{ij}\ge W_{ik}+W_{kj}$ through its own index and preserves all such inequalities through previously processed indices. Expand the two maxima in the sum to see the four cases. The case with two new terms uses the nonpositive diagonal at the new index. Fixing a column $z$ now gives $q_i=W_{iz}$. This proves `potential_test` in [Potential](../lean/Potential.lean). The resulting `embedding_test` quantifies over finitely many label assignments and has eliminated all auxiliary real unknowns.

The array update can be performed in cubic time in $|I|$ **per label assignment** in a real-arithmetic model. There may be $|X|^{2|Y|^2}$ assignments. The Lean definition is a mathematical recursion without a complexity guarantee.

## 4. The complete scale set

For $L=U=sd$ each starting weight is affine in $s$. Every update forms the maximum of a finite collection of affine functions. [Routes](../lean/Routes.lean) records the constant and slope of each form. Union implements maximum and pairwise addition implements sum. An induction proves both domination and attainment of the maximum.

For one label assignment, require every final diagonal form to be nonpositive. Each such constraint clips one endpoint of an interval, does nothing or empties it. [Intervals](../lean/Intervals.lean) treats negative, positive and zero slopes separately. The code represents an empty interval by reversed endpoints.

If $d(a,b)>0$, every feasible scale is at most $\max D/d(a,b)$ by the paired witness and nonnegative heights. Start clipping from zero to this finite bound. Hence the full nonnegative spectrum is a union of at most $|X|^{2|Y|^2}$ closed bounded intervals. A constant placement witnesses zero. Taking the largest right endpoint among nonempty intervals proves attainment in [Spectrum](../lean/Spectrum.lean). For a zero pattern the bounded-window result still applies, and all nonnegative scales work.

## 5. Reducing the labels for nearly tree-like hosts

Write $e\ge0$ for an additive defect in the four-point inequality

$$
D(x,y)+D(z,w)\le
\max\{D(x,z)+D(y,w),D(x,w)+D(y,z)\}+e.
$$

By a tree metric we mean one satisfying this inequality at $e=0$. Assume $U$ is the distance matrix of a pattern on at least two points and that for $a\ne b$ and $a\ne c$,

$$
U_{bc}+3e<U_{ab}+U_{ac}.
$$

Here $b=c$ is allowed. For an exact placement of $U$ in $E(X)$, [Lifting](../lean/Lifting.lean) chooses a single host label $x_a$ per pattern vertex and a nonnegative height $p_a$ such that for $a\ne b$,

$$
0\le p_a+p_b+U_{ab}-D(x_a,x_b)\le 3e.
$$

The proof uses a common inequality for any two placed rows,

$$
D(z,w)\le F_a(z)+F_b(w)+U_{ab}.
$$

For each $a$, choose a reference $b\ne a$ and a label $x$ with $F_b(x)\ge F_a(x)+U_{ab}$. We claim that $F_c(x)+e\ge F_a(x)+U_{ac}$ for every $c\ne a$. Pick a witness pair $u,v$ for $a,c$ and a tight mate $y$ of $x$ for $F_b$. Apply the four-point inequality to $D(u,v)+D(x,y)$. The alternative $D(u,x)+D(v,y)+e$ would give $U_{ab}+U_{ac}\le U_{bc}+e$ by domination and the common inequality. The alternative $D(u,y)+D(v,x)+e$ gives the claim.

Set $x_a=x$ and $p_a=F_a(x_a)$. For $a\ne b$ take a tight mate $u$ of $x_a$ for $F_b$ and a tight mate $v$ of $x_b$ for $F_a$. Apply the four-point inequality to $D(x_a,u)+D(x_b,v)$. Pairing $x_a$ with $v$ and $x_b$ with $u$ would give $2U_{ab}\le3e$, contrary to the hypothesis with $b=c$. The other pairing gives the upper error bound. The lower bound is the common inequality itself. No optimality of the constant three is claimed.

At zero defect this proves the necessity of an exact **trimming** representation

$$
D(x_a,x_b)=p_a+p_b+U_{ab}\qquad(a\ne b).
$$

The labels must be distinct. Conversely, any such representation with nonnegative heights suffices, even for a general host. Apply the interpolation of Section 2 with one label per vertex, then use the equality above to witness the lower distances. This is `trim_iff`.

## 6. Star or finitely many scales

Suppose the host is a finite nonempty tree metric and the pattern has at least three points with strict triangle inequalities. Call the pattern a star if its off-diagonal entries are $w_a+w_b$ for some nonnegative $w$.

Fix one label map. If it works at distinct positive scales $s,t$, the corresponding heights $p,q$ satisfy

$$
(t-s)d_{ab}=p_a-q_a+p_b-q_b.
$$

Thus $w_a=(p_a-q_a)/(t-s)$ gives an additive representation. For any two other distinct vertices $b,c$, the triangle inequality gives $2w_a=d_{ab}+d_{ac}-d_{bc}\ge0$. Consequently a nonstar pattern has at most one positive scale per label map, hence at most $|X|^{|Y|}$ in total.

For a star, a placement at $t>0$ gives every scale $0<s\le t$ by increasing the heights by $(t-s)w_a$. With Section 4 this gives an interval $[0,R]$, possibly reduced to zero. The count and the interval theorem are proved in [Stars](../lean/Stars.lean). The alternative concerns the pattern. A star need not have a positive placement in every host.

## 7. Prescribing the positive spectrum of one quartet

Take four labels in two pairs with within-pair distance 2 and cross distance 3. It is a strict metric and it is not a star, since two different pairings have totals 4 and 6. For real sites $c_i$ and height $H>0$, attach two labeled leaves by edges of length $H$ at each site on a line. Distinct leaves have distance

$$
2H+|c_i-c_j|.
$$

Different sites may share a coordinate. [Line](../lean/Line.lean) proves the metric and four-point properties directly.

**Site criterion.** A positive $s$ works exactly when $s\le H$ and some two sites are distance $s$ apart. For sufficiency take the two leaves at each site and trim all four by $H-s$. For necessity apply Section 5 and sort the two coordinates within each pair. For the trimmed quartet the two cross-pairing totals agree and exceed the within-pair total by $2s$. Heights cancel from these comparisons. On the line, writing the ordered pairs as $a\le b$ and $c\le d$, the sum $|a-c|+|b-d|$ can exceed $(b-a)+(d-c)$ only if the intervals are disjoint. The excess is then twice the gap between their inner endpoints. This gives two sites at distance $s$. In the order $a\le b<c\le d$, adding the distance from the second leaf to the first and third, then subtracting the first-to-third distance, gives $2H$. The trimming equations give $2p_b+2s$ for this quantity, hence $s\le H$. The other order interchanges the roles. See [Cherries](../lean/Cherries.lean) and [Quartet](../lean/Quartet.lean).

Given a finite set $A$ of positive numbers, enumerate $A\cup\{0\}$ as $f_i$ and take $H=1+\max(A\cup\{0\})$. For each $i$ place sites at $4Hi$ and $4Hi+f_i$. Sites from different blocks have distance greater than $H$. Within a block the only possible positive gap is $f_i$. The criterion now gives **exactly** $A$. There are four labels per block, and the zero block handles the empty set. The construction and biconditional are `realize_list` and `arbitrary_spectrum` in [Gadgets](../lean/Gadgets.lean).

## 8. Perturbing the host with the upper bounds fixed

Suppose a map $f:X\to Z$ into another finite metric host changes distances within asymmetric tolerances,

$$
D(x,y)-v\le D_Z(fx,fy)\le D(x,y)+u.
$$

Any feasible lower and upper requirements $L,U$ transfer to $L-(u+v),U$. Keep each label's image under $f$ and increase its height by $u/2$. Every lower bound on height sums still holds and the paired caps grow by at least $u$. This is `transfer` in [Transfer](../lean/Transfer.lean).

The total loss can be necessary. Start with the square metric with sides 2 and diagonals 4. Replace all nonzero distances by 3, a change of at most one. The new metric is a star tree. Ask for the old distances as upper bounds and subtract $e$ from every lower bound. Witness the two diagonals by pairs of host labels. The four-point inequality and the upper requirements on the sides give $2(4-e)\le 2+2$, hence $e\ge2$. Transfer and monotonicity suffice for every $e\ge2$. See [SharpTransfer](../lean/SharpTransfer.lean). The related sharp factor two for Gromov–Hausdorff stability is due to [Lang, Pavón and Züst](https://arxiv.org/abs/1303.6826). Here we constrain all upper distances while relaxing only the lower requirements.

## 9. Independent tests and limits

The [Python test](../scripts/check.py) enumerates all injections of a quartet into the leaves of small constructed hosts and recovers candidate scales by subtracting pair totals. It checks the nonnegativity of the four trim lengths. This gives the prescribed set in 31 examples using rational coordinates. Separately it solves the label inequalities by a numerical array closure for 68 three-point tests against an interval or a unit tripod. These cases include pseudometric coincidences, triples whose required arms are too long and exact fits. They are checks of the constructions, independent of the Lean proof.

The scale test assumes finite data and a pseudometric upper matrix. Strict triangles are needed in the tree argument. The construction permits arbitrary finite sets of positive scales for a fixed quartet. It leaves open which patterns and hosts can realize a specified collection of nondegenerate intervals. The [search record](../metadata.json) does not establish priority.
