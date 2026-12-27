# Simultaneous placement from distance bounds

## 1. Problem and conventions

Let $(X,d)$ be a geodesic metric tree, with no assumption of finiteness, compactness or completeness. The axioms in [`Tree`](../lean/Backbone.lean) are the metric laws, existence of a point at every specified distance along a segment, and

$$
d(a,b)+d(c,z)\le\max\{d(a,c)+d(b,z),d(a,z)+d(b,c)\}.
$$

A query leaf $u$ attaches at $x_u\in X$ by a separate stem $h_u\ge0$. It has a nonempty finite list of measurements

$$
d(x_u,a_{ui})+h_u\le c_{ui}.
$$

Sites may repeat, may be internal vertices or edge points, and may differ between queries. A common finite index set $I$ allows lists of different lengths by duplicating entries. Zero stems and coincident locations are permitted. The distance to a site and the independent-stem distance between distinct leaves are

$$
A_p(a)=d(x,a)+h,\qquad D(p,q)=d(x,y)+h+k
$$

for $p=(x,h)$ and $q=(y,k)$. The formula $D(p,p)=2h$ refers to two copies of a stem. The actual distance table always has diagonal zero. In a lower-demand model a loop can encode a stem requirement. A loop in an upper-budget model puts a cap on twice the stem and does not change existence, since all stems may be shortened to zero.

We study three questions.

1. Which simultaneous lower bounds on the new distances are possible? How many scalar entries can force failure?
2. What changes when all requested pair bounds are upper bounds? How much must the measurements be relaxed?
3. Under upper budgets and zero stems, which prescribed locations can coexist? How far apart can a designated pair be?

## 2. A complete single-leaf description

Omit $u$ and allow a signed height temporarily. Write

$$
H=\frac12\min_{i,j}\{c_i+c_j-d(a_i,a_j)\}.
$$

Repeated indices ensure $H\le c_i$ for every $i$. Choose a minimizing pair $i,j$ and take $z$ on $[a_i,a_j]$ with distances $c_i-H,c_j-H$ to the endpoints. These numbers are nonnegative and sum to the segment length. Call $C=(z,H)$ the apex.

**Cone theorem.** A signed graft $(x,h)$ satisfies all measurements precisely when

$$
d(z,x)+h\le H.
$$

In particular the apex is independent of the minimizing pair. A physical graft exists exactly for $H\ge0$.

For the proof, any point $z$ of $[a_i,a_j]$ satisfies

$$
d(z,x)=\max\{d(x,a_i)-d(z,a_i),d(x,a_j)-d(z,a_j)\}.
$$

Two triangle inequalities give the lower bound, and the four-point inequality gives the upper bound. Substituting $x=a_k$ and comparing the minimizing pair with $(k,i)$ and $(k,j)$ shows $A_C(a_k)\le c_k$. The same identity for an arbitrary $x$ proves necessity using just the two tight measurements. Sufficiency follows by the triangle inequality through $z$. Two apexes would dominate each other, forcing identical centers and heights.

For perturbations let the new inputs be $a'_i,c'_i$ with apex $(z',H')$. Then

$$
d(z,z')+|H-H'|\le \max_i \{d(a_i,a'_i)+|c_i-c'_i|\}.
$$

Indeed if the right side is $\delta$, lowering either apex height by $\delta$ makes that graft fit the opposite data. Apply the cone theorem both ways. When sites are unchanged, the left side equals the maximum absolute difference of the two apex distance vectors at those sites. To prove the reverse bound, use the two apex vectors themselves as caps. Each apex still satisfies all caps and retains its tight pair. The single-site example with a height increase of $\delta$ attains the bound and gives a pair-distance change $2\delta$ for two copies.

See [`realize_pair`, `cone_iff` and `one_feasible`](../lean/Backbone.lean), [`shifted_cone`, `lipschitz`, `gap_change` and `finite_loss`](../lean/Perturb.lean), and [`loss_sharp`](../lean/Five.lean).

## 3. Eliminating locations

For profiles $U=(a_i,c_i)$ and $W=(b_k,e_k)$, define

$$
R_U(t;i,j)=\max\{c_i+d(a_j,t),c_j+d(a_i,t)\}-d(a_i,a_j),
$$

$$
F_{U,W}(i,j,k,l)=
\max\{c_i+R_W(a_j;k,l),c_j+R_W(a_i;k,l)\}-d(a_i,a_j).
$$

Then

$$
A_{C_U}(t)=\min_{i,j}R_U(t;i,j),\qquad
D(C_U,C_W)=\min_{i,j,k,l}F_{U,W}(i,j,k,l).
$$

For the first identity apply the four-point inequality with the two sites, the test point and the graft location. Equality holds at any tight minimizing pair. For the second, apply that bound once at the opposite graft and again to its distances from the first pair of sites. Choosing one minimizing pair from each profile makes both steps equalities. Thus a pair maximum can be evaluated using just four cells once the active pairs are known.

The bound applies even to alternatives in a larger metric tree containing an isometric copy of $X$. Take the two proposed new points as zero-height grafts in that tree and apply the two four-point inequalities there. Their right sides involve only backbone distances and the measured caps. Consequently sharing outside segments cannot increase the simultaneous upper envelope.

The independent construction is legitimate on arbitrarily many labels. Assign every backbone point its own location and height zero. Use $D$ off the diagonal and zero on the diagonal. The resulting symmetric pseudometric satisfies the four-point inequality. For distinct labels the heights cancel, and repeated labels reduce to triangle inequalities. The Lean development verifies this table and the comparison with isometric extensions. It uses a four-point table as the representation of the grafted distances.

There is also an equality test. Suppose $p=(x,h)$ and $q=(y,k)$ fit, with respective apexes $(z,H)$ and $(w,K)$. Their distance attains the pair maximum exactly when

$$
d(z,x)+h=H,\quad d(w,y)+k=K,\quad
d(x,y)=d(x,z)+d(z,w)+d(w,y).
$$

All three deficits are nonnegative and add up to the deficit in the pair distance.

See [`reach_test`, `pair_test`, `local_attainment`, `extension_bound`, `table_triangle` and `table_four`](../lean/Certificates.lean).

## 4. Separation and the five-entry theorem

Let $E$ index lower demands $L_e\le D(p_u,p_v)$, with $u,v$ the chosen endpoints of $e$. They need not form a complete graph. The system is feasible exactly when all $H_u\ge0$ and

$$
L_e\le F_{U_u,U_v}(i,j,k,l)\quad\text{for every }e,i,j,k,l.
$$

The apexes realize all inequalities at once because replacing a feasible graft by its apex can only increase distances. This also gives a test for lower bounds at additional fixed sites, by representing each such site as a separate query with one zero cap there.

A failure of the height test uses two upper cells. A failure of a demand uses at most four upper cells and the demand itself. Those five inequalities alone are inconsistent, since the two applications of the four-point inequality need no other entries. Hence the entire system is feasible if and only if every subsystem of at most five entries is feasible.

**Sharpness.** On the real line, take two leaves, each with caps one at both $-1$ and $1$, and demand separation one. Each feasible leaf alone sits at zero with zero stem. Dropping any one cap lets the affected leaf move to its remaining site. Dropping the demand also restores feasibility. If every cap increases by $r$ and the demand decreases by $r$, the apexes are both $(0,r)$. The inequality $2r\ge1-r$ gives the exact price $1/3$.

See [`separation_iff`, `covers_extensions` and `five_cells`](../lean/Separation.lean) and [`five_sharp` and `corridor_price`](../lean/Five.lean).

## 5. Exact weighted separation price

Assume finitely many queries and demands. Increase each cap $c_{ui}$ by $rw_{ui}$ with $w_{ui}>0$, and decrease each lower demand by $rs_e$ with $s_e\ge0$. The relaxation $r$ must be nonnegative. At a fixed site cap of zero this convention permits positive slack, so a virtual site used in Section 4 need not remain fixed under this pricing rule.

Each pair of sites in one profile contributes the threshold

$$
\frac{d(a_i,a_j)-c_i-c_j}{w_i+w_j}.
$$

For a demand $e$ between the profiles $U,W$ of Section 3, let $w_i$ and $v_k$ denote their respective cap rates. Put

$$
t(i,j,k,l)=
\frac{L_e+d(a_i,a_j)+d(b_k,b_l)-c_i-e_k-d(b_l,a_j)}
{w_i+v_k+s_e}.
$$

The quadruple contributes the **minimum** of $t(i,j,k,l)$ and its three variants obtained by swapping $i,j$ or $k,l$ or both. Indeed, the nested maximum defining $F$ produces a disjunction of four affine inequalities. The first satisfied alternative suffices. The overall price is the **maximum** of zero and all contributed thresholds.

The price is attained. Moreover, a fixed subsystem of at most five entries has exactly the same feasibility status as the full system at every nonnegative budget. Choose one maximizing contribution and retain its entries. The corresponding inequality forces the full threshold, and any full solution restricts to a solution there. When zero is a maximizing contribution the empty subsystem suffices.

See [`demand_iff`, `price_iff`, `minimax` and `exact_subsystem`](../lean/Prices.lean).

## 6. Upper pair budgets

Suppose $I$ and the query set are finite and nonempty. Impose $D(p_u,p_v)\le B_{uv}$ for all pairs, with finite symmetric nonnegative $B$. Positive stems never help these inequalities. Let $m_{uv}$ be shortest path distance for edge costs $B$, including a zero-length path at each vertex.

**Path theorem.** The following test is necessary and sufficient.

$$
d(a_{ui},a_{vj})\le c_{ui}+c_{vj}+m_{uv}
\qquad\text{for every }u,v,i,j.
$$

Necessity follows by chaining the bounds along a path between the two queries. For sufficiency, form a new profile at $u$ containing all sites $a_{vj}$ with caps $c_{vj}+m_{uv}$. Its apex $(z_u,H_u)$ has nonnegative height by the displayed test and the triangle inequality for $m$. The tightened profiles at $u$ and $v$ have identical sites, with cap differences at most $m_{uv}$. Section 2 gives

$$
d(z_u,z_v)+|H_u-H_v|\le m_{uv}.
$$

Thus the centers, with zero stems, solve the entire network. In particular the construction uses only finite minima and points along segments.

See [`shortest_triangle`](../lean/Routes.lean) and [`tightened_ok`, `placement`, `upper_iff` and `upper_closure`](../lean/Proximity.lean).

## 7. Path prices and long witnesses

Allow $B_{uv}$ to increase at symmetric nonnegative rate $t_{uv}$ and keep the positive site rates from Section 5. A path from $u$ to $v$ with base sum $b$ and rate sum $t$, paired with endpoint sites $i,j$, contributes

$$
\frac{d(a_{ui},a_{vj})-c_{ui}-c_{vj}-b}{w_{ui}+w_{vj}+t}.
$$

Take the maximum of zero and these values. The path theorem proves the formula at every budget. An empty path at $u=v$ includes the ordinary two-site height test.

To obtain a finite list simultaneously for every relaxation, store pairs $(b,t)$ for each ordered pair of queries. Start with the direct edge, using $(0,0)$ on the diagonal. Process a vertex $k$ by retaining all entries and adding every sum of an entry from $u$ to $k$ and one from $k$ to $v$, using the previous lists.

Every entry comes from a route. After processing a set of vertices, concatenation through any processed vertex has an entry no larger in either coordinate. Induct on the processing order. A concatenation through the latest vertex is included directly after dropping any repeated visit there. For an earlier vertex, split each input at the latest vertex if it uses the new construction. If both split, discard the route between the two visits, which has nonnegative base and rate. If only one splits, use induction for the part through the earlier vertex. This proves the invariant and then reduction of every route. The finite maximum is attained, although these lists may be large.

**Unbounded support.** Take $n+2$ queries in order on the real line. Pin the first at zero and the last at one. Intermediate queries have cap one at zero. Consecutive budgets are zero and all others one. With no relaxation, every consecutive edge forces equality. Raising any one consecutive budget to one permits the two constant blocks zero and one. Thus every obstruction needs all $n+1$ consecutive edges.

With all rates one the exact price is $1/(n+3)$. The chain and both endpoint caps give the lower bound. At that price put query $i$ at $(i+1)/(n+3)$ for $0\le i\le n+1$.

See [`bypass` and `route_reduction`](../lean/Eliminate.lean), [`price_condition` and `upper_minimax`](../lean/RoutePrice.lean), and [`chain_price`, `chain_fails` and `any_cut`](../lean/Chain.lean).

## 8. Partial extension and a mixed test

Return to the upper network at a fixed feasible budget with zero stems. Its tightened apexes $(z_u,H_u)$ give the **exact marginal balls** $K_u=\{x:d(x,z_u)\le H_u\}$. More generally, prescribe positions $x_u$ on any subset. A full placement extending them exists exactly when each $x_u\in K_u$ and all prescribed pairs satisfy $d(x_u,x_v)\le m_{uv}$. Necessity follows from paths. For sufficiency, add zero caps at the prescribed sites. The path test with one new entry is just membership in the appropriate tightened ball. With two new entries it is the pair test.

Now impose one separation $d(x_u,x_v)\ge b$ for distinct $u,v$. It suffices that $b\le m_{uv}$ and some independent pair in $K_u\times K_v$ meets the separation. If their distance exceeds $m_{uv}$, it can be shortened to exactly $m_{uv}$. To see this, suppose $x,y$ are the pair. If $d(z_u,y)\le m_{uv}$, trim $x$ along $[y,x]$ to distance $m_{uv}$ from $y$. The segment identity from Section 2 keeps the trimmed point in $K_u$. Otherwise replace $x$ by $z_u$ and trim $y$ toward $z_u$, using $d(z_u,z_v)\le m_{uv}$. The partial extension theorem now fills the remaining positions.

Suppose tips $q_i$ span every path, meaning any ordered segment $[x,y]$ occurs in that order along some $[q_i,q_j]$. This holds for the leaf tips of a nontrivial finite tree. Write $e_u(q)=\max(0,d(q,z_u)-H_u)$. The independent-pair condition reduces to

$$
\exists i,j\qquad b+e_u(q_i)+e_v(q_j)\le d(q_i,q_j).
$$

Necessity follows by extending a witness segment to tips. For sufficiency, take the nearest points in the respective balls to $q_i,q_j$ and apply the triangle inequality. A finite spanning set therefore gives a finite test. The result covers one additional separation with zero stems.

See [`extend_positions` and `marginal`](../lean/Prescribe.lean) and [`tip_iff`, `clip`, `pair_extension`, `mixed_iff` and `mixed_tips`](../lean/Main.lean).

## 9. Literature and reproducibility

[Balaban, Sarmashghi and Mirarab, APPLES](https://doi.org/10.1093/sysbio/syz063) study distance-based phylogenetic placement with a least-squares objective. The apex height also recalls the limb calculation used in [additive phylogeny](https://rosalind.info/problems/ba7c/). Here the input distances are caps, so a maximizing graft can have strict slack at many sites.

[Aksoy and Maurizi, Theorems 3.2 and 4.1](https://arxiv.org/pdf/math/0702125#page=8) connect complete trees, hyperconvexity and nonexpansive extension. This gives a classical explanation for ball intersection and qualitative extension. [Lin, Sturmfels, Tang and Yoshida, Theorem 27](https://arxiv.org/pdf/1510.08797#page=20) present the Blue Rule for projection onto a tropical linear space. Coordinatewise greatest feasible distances have a related order structure. The proofs here work directly with segments, repeated sites and signed heights.

The concurrent repository study `tight-span-scale-spectra` asks which common scales of a finite pattern embed inside a finite host's tight span. It gives a general pattern test and constructs prescribed scale spectra for quartets. Our input fixes backbone sites and individual caps. New stems may leave the backbone, the optimization changes each measurement at its own rate, and the quantities of interest are the greatest grafts, sharp witness sizes, prices and projections onto prescribed coordinates. The subjects share four-point geometry and extension arguments. This study makes no claim about a scale spectrum.

The proposed contributions are the simultaneous sharp certificates and prices, the explicit projection and mixed test, and their joint formalization. Priority has not been established. See [metadata](../metadata.json) for search limits.

The [experiments](../scripts/check.py) use a path, a star and a tree with two branching vertices. Exact enumeration on subdivided trees checks apexes and positive thresholds against smaller budgets. Upper-network checks compare finite route elimination with simple paths and enumerate marginal and pair projections. These experiments support the implementation. The general proofs cover real data and do not assume a grid.
