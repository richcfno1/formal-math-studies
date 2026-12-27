# From arbitrary restoration flows to a single relay plan

## 1. Question

Let a finite set of ports $V$ be partitioned into nonempty groups $V_i$, $i\in I$. Each group is partitioned further into shores. Think of all links between distinct shores of the same group as failed. Every port $u$ has a positive real weight $w_u$. The spare capacity on an undirected link between $u\in V_i$ and $v\in V_j$ for $i\ne j$ is
$$
Q_{uv}=q_{ij} w_u w_v,\qquad q_{ij}=q_{ji}\ge0 .
$$
A zero multiplier permits missing intergroup links. Set $q_{ii}=0$ by convention. Within one shore no upper capacity is imposed. The total weight in $V_i$ is $m_i=\sum_{u\in V_i}w_u>0$.

A directed matrix $D=(d_{ab})\ge0$ describes the traffic needing restoration. Positive demands join different shores of the same group. Given nonnegative rates $r_i$, impose the endpoint bounds
$$
\sum_b(d_{ub}+d_{bu})\le r_iw_u \quad(u\in V_i).
$$
We call this the hose condition and call a matrix *saturated* when equality holds at every port. Incoming and outgoing traffic draw on one combined budget. For instance, unit requests on all failed pairs of a balanced complete bipartite failure within group $i$, with every weight one, give $r_i$ equal to the opposite shore size.

A routing is a nonnegative array $f_{abuv}$ with commodity conservation
$$
\sum_v(f_{abuv}-f_{abvu})=d_{ab}(1_{u=a}-1_{u=b}).
$$
Every failed link carries zero flow. The total load $\sum_{a,b}(f_{abuv}+f_{abvu})$ is bounded by $Q_{uv}$ between groups. Paths need not be short and circulations are permitted. This is `Routes`, with `Fabric` storing the group and shore labels, weights and rates. Only equality of shore labels inside a group matters.

**Conjecture posed here.** Fix any saturated matrix. The following three conditions are equivalent.

1. The matrix has a routing.
2. For every $S\subseteq I$,
   $$
   B(S):=\sum_{i\in S}m_i r_i\le
   C(S):=\sum_{\{i,j\}:\ i\ne j,\ \{i,j\}\cap S\ne\varnothing}q_{ij}m_i m_j .
   \tag{1}
   $$
3. A single table of relay fractions, indexed by the source group and the relay port, routes **every** matrix obeying the hose and support conditions in two hops.

When all off-diagonal multipliers agree, only prefixes in decreasing rate order are needed in (1). Tight sets constrain the traffic on individual links in every optimal flow, and a set of any size from one through $|I|-2$ can be the unique violated inequality. The sections below prove all parts.

The two-stage construction draws on [Zhang-Shen, *Valiant Load-Balancing*, Section 2.2, equation (2.2)](https://doi.org/10.1007/978-1-84882-765-3_2). There, two contributions to the load come from the first and second stages of routing. Here a choice of fractions can depend on the group being repaired, under fixed heterogeneous pair capacities. Related optimality results for node failures and network interconnection appear in [Babaioff and Chuang, Theorems 5, 15 and 20](https://people.ischool.berkeley.edu/~chuang/pubs/VLB-infocom07.pdf). Our demand endpoints belong to the same group, and the intergroup links are a shared repair resource. The cut necessity argument must handle unrestricted flow, even for a single specified matrix. A related edge-load perspective for unsplit all-pairs paths appears in [Xu and Xu, Section 1](https://arxiv.org/pdf/1204.2604).

## 2. Why arbitrary detours cannot beat the group cut

For $i\ne j$, let $X_{ij}$ be the total load on links between $V_i$ and $V_j$ due to commodities whose source belongs to $V_i$. Both directions of every physical link count. Put $X_{ii}=0$ and $c_{ij}=q_{ij}m_i m_j$. Then
$$
X_{ij}\ge0,\qquad X_{ij}+X_{ji}\le c_{ij}.
\tag{2}
$$
Indeed the two sources of load are disjoint. Further traffic may come from third groups. Summing the link bounds gives $c_{ij}$.

Consider a commodity $a\to b$ of positive size in $V_i$. Assign a potential $+1$ to the shore of $a$, $-1$ to every other shore of $V_i$, and zero outside $V_i$. Multiply the balance equations by the potential and sum over ports. The right side is $2d_{ab}$. The left side collects the flow on each directed edge times its potential drop. An edge internal to the group either has drop zero or is failed. A crossing edge has drop at most one. Thus at least $2d_{ab}$ units of load must be charged to links leaving or entering $V_i$. The same lower bound for zero demand follows from nonnegativity.

Saturation and the support restriction now give
$$
\sum_j X_{ij}\ge 2\sum_{a\in V_i,b} d_{ab}
=\sum_{a\in V_i,b}(d_{ab}+d_{ba})=m_ir_i .
\tag{3}
$$
Summing (3) on $S$ and applying (2) once per unordered pair proves (1). Formal results include `duality`, `separation`, `escape`, `demand_sum` and `charge_shares`.

## 3. Splitting a pair budget

For completeness, (1) is also sufficient for the existence of a nonnegative table satisfying (2) and (3). This is a special case of classical flow feasibility, compare [Gale, Feasibility Theorem, p. 1075](https://msp.org/pjm/1957/7-2/pjm-v7-n2-p04-p.pdf). The Lean proof uses elementary elimination. We give the general argument because it explains why a group cut alone can decide the problem.

Each resource $e$ has two endpoints, possibly coincident, and capacity $c_e\ge0$. A split credits $x_e$ to the first endpoint and $c_e-x_e$ to the second, with $0\le x_e\le c_e$. Let $d_i$ be lower bounds on total credits. Intermediate lower bounds can be negative. For $S$ let $C_E(S)$ be the sum of capacities of resources in $E$ touching $S$. Feasibility is equivalent to $d(S)\le C_E(S)$ for all $S$.

Necessity follows by summing credits. For sufficiency remove one resource $e=(i,j)$ and write $E$ for the remainder. The gap $g(S)=d(S)-C_E(S)$ is supermodular because each resource contributes a submodular coverage function. The assumption before removal gives $g(S)\le c_e$ when $S$ meets $e$, and $g(S)\le0$ otherwise.

Assign the first endpoint
$$
x=\max\bigl(\{0\}\cup\{g(S):i\in S,\ j\notin S\}\bigr).
$$
This lies in $[0,c_e]$. A set $T$ with $j\in T$, $i\notin T$ needs $g(T)\le c_e-x$. For every $S$ considered in the maximum,
$$
g(S)+g(T)\le g(S\cup T)+g(S\cap T)\le c_e+0 .
$$
Also $g(T)\le c_e$. The other three possibilities for membership of the endpoints follow from the definition of $x$ and the original inequalities. After deducting these credits, all cuts hold for the remaining resources, so induction finishes the allocation. This is `distribution`.

To avoid ordering an arbitrary finite index type, `share_test` uses two resources of capacity $c_{ij}/2$ per unordered pair and zero at the diagonal. Combine the portions paid to $i$ by the two resources into $X_{ij}$. Conversely a table with unused capacity yields a split by setting the first portion on resource $(i,j)$ to $X_{ij}/2$. The total per endpoint is then at least its table row sum. In the code `Cut` sums over ordered pairs and divides by two.

## 4. A universal two-hop plan

Set $L_i=\sum_j X_{ij}$. For a commodity in group $i$, send the fraction $z_{ij}w_v$ through port $v\in V_j$, where
$$
z_{ij}=\frac{X_{ij}}{L_i m_j}
$$
for $L_i>0$, and take zero when $L_i=0$. A positive commodity implies $r_i>0$, hence $L_i\ge m_i r_i>0$. At all active groups the fractions sum to one. The zero diagonal prohibits using a relay within the group. The implementation uses Lean's total real division. No proof of normalization uses a vanishing denominator. The zero-rate case in `allocation_bound` is handled directly.

The two arcs are $a\to v$ and $v\to b$ with the same routed amount on each. Thus conservation at the relay is exact. Since the relay is outside the commodity group, no failed link is used. On a link $uv$ between groups $i,j$, the load is at most
$$
w_u w_v(r_i z_{ij}+r_j z_{ji})
\le w_u w_v\frac{X_{ij}+X_{ji}}{m_i m_j}\le Q_{uv}.
$$
The first inequality comes from both endpoint budgets. It is an equality for saturated matrices. The second uses (3). The fractions use no entries of the actual demand matrix. This proves (2) of the conjecture implies (3) even when no saturated matrix exists. For a fixed saturated matrix the last implication back to (1) of the conjecture is immediate. See `safe_plan`, `outgoing`, `flow_balance`, `utilization`, `route` and `universality`.

The elimination argument proves existence over real data. It can enumerate subsets. For rational group data, an alternative implementation connects a source to resources with the pair capacities, resources to their endpoints, and endpoints to a sink with capacities $m_i r_i$. Saturating the sink arcs gives a table. The independent test script implements this augmenting-path variant. It is outside the proof chain.

## 5. Uniform capacities reduce to rate prefixes

Let $q_{ij}=h\ge0$ off the diagonal. Put $M=\sum_i m_i$, $a=\sum_{i\in S}m_i$, $b=\sum_{i\in S}m_i^2$. Expanding the pair incidence sum gives
$$
C(S)=hW(S),\qquad W(S)=\frac{2Ma-a^2-b}{2}.
$$
In particular, $W(S)>0$ for every nonempty $S$ when there are at least two groups, since some distinct pair touches $S$.

For fixed $h>0$ choose a set maximizing $F(S)=B(S)-hW(S)$. Adding $j\notin S$ changes $F$ by
$$
m_j\bigl[r_j+h(a+m_j-M)\bigr].
$$
This cannot be positive. Removing $i\in S$ shows $r_i+h(a-M)\ge0$. Thus
$$
r_i\ge h(M-a)\ge r_j+hm_j>r_j .
$$
Every nonempty maximizing set is therefore a full rate prefix, containing all ties. For $h=0$ the full set maximizes the nonnegative total demand. Empty index types are harmless for the prefix decision test.

Consequently for $|I|\ge2$ the optimum is
$$
h_*=\max_{k\in I}\frac{B(S_k)}{W(S_k)},
\qquad S_k=\{i:r_i\ge r_k\}.
$$
The formula allows arbitrary positive port weights and group sizes. Sorting the groups and maintaining $a,b,B$ gives the optimum in one scan after sorting, once group data have been assembled. Ties must be evaluated at the end of each equal-rate run. This operation count concerns evaluation of the formula. It excludes constructing the routing table. For one group there is no outside relay and the original cut criterion applies.

## 6. What equality forces

Suppose $B(S)=C(S)$ for a feasible flow. The sum of its charges on the left of (3), over $i\in S$, is at least $B(S)$ and at most $C(S)$. All pairwise slacks in the upper bound are nonnegative. Consequently on every pair touching $S$, $X_{ij}+X_{ji}=c_{ij}$. If $i\in S$ and $j\notin S$ then $X_{ji}=0$. This is `saturated`.

Summing physical link loads between $V_i,V_j$ gives a quantity between $X_{ij}+X_{ji}$ and $c_{ij}$. Both inequalities must be equalities. Every individual link reaches its capacity. Every third-group commodity contributes zero on each such link since every uncharged term is nonnegative. When $j\notin S$, its own commodities also use none of the pair capacity. These are `tight_links`, `no_transit` and `no_outsider`. At $h_*$ there is a maximizing prefix, and `binding` gives one such set whose restrictions apply simultaneously to **all** feasible flows at that capacity.

## 7. Sharpness of the prefix family

Let $n=|I|$ and fix $U$ with $1\le k=|U|\le n-2$. Give every group two ports of weight $1/2$ on distinct shores. Set $r_i=1$ in $U$ and $r_i=0$ elsewhere. Each active group sends $1/2$ unit from its first port to its second, saturating both endpoints.

The only nonempty rate prefixes are $U$ and $I$. Their quotients are
$$
\frac{2}{2n-k-1}\quad\text{and}\quad\frac{2k}{n(n-1)}.
$$
The first exceeds the second since $(n-k)(n-k-1)>0$. At the first multiplier, the only nonempty tight set is $U$. Indeed equality implies maximal excess and forces a full rate prefix by Section 5. Now take the greatest quotient among the remaining nonempty sets, including zero in the maximum. This smaller multiplier satisfies every cut except $U$. Thus a feasibility test dropping that inequality can certify a false positive. `attained`, `unique_tight` and `indispensable` formalize this family. The size limit has a reason. A set missing just one group touches every pair, so its inequality is already implied by the full set.

## 8. Independent checks and limits

The standard-library script constructs weighted demands from nonuniform incident totals, tests 800 rational cases against an augmenting-path solver, and checks individual link loads for 426 feasible allocations. It also infers quotas from 160 routings with detours and reroutes their traffic through the two-hop construction. It finds 26 examples with a strictly larger optimum than the singleton and total tests alone suggest. Finally it enumerates all subsets in 21 examples of the sharpness family.

The model permits fractional flows and one specified pattern of surviving links. The exact equivalence relies on saturated combined endpoint totals for the necessity argument and on product-form intergroup capacities for sufficiency. It makes no claim for integer packets, a fixed plan across changing failure patterns, or general capacity matrices within a group pair.
