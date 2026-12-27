# Nodal patterns and sharp observability thresholds for discrete waves

## 1. The model and conjecture

A frame on a finite set $S$ consists of temporal maps $L,R:S\to S$, fixed real coefficients $\alpha_i,\beta_i$, and a symmetric spatial adjacency relation. A medium specifies a potential $b_i\in\mathbb R$ and positive symmetric weights $w_{ij}=w_{ji}$ on the spatial edges. In Lean the weights are supplied on all pairs, with nonedges masked out. A field $z:S\to\mathbb R$ solves the wave system if
$$
T_i z:=\alpha_i z_{L(i)}+\beta_i z_{R(i)}
   = b_i z_i+\sum_{j\sim i}w_{ij}z_j. \tag{1}
$$
In the cylinder construction $S=T\times V$, time is permuted by a clock, temporal neighbours use the previous and next slice at the same vertex, and spatial edges stay in one slice. Taking both temporal coefficients equal to one yields the centered second-order recurrence, with the diagonal term of the wave operator absorbed into $b_i$. Signed and zero temporal coefficients and repeated temporal indices are permitted in (1).

The classical unique continuation question for discrete waves asks where boundary zeros must propagate through a given weighted graph. See [Li, Gao, Geng and Yang, Theorem 1.4 and equation (1.4)](https://arxiv.org/pdf/2407.17222). Our setting allows variable spatial weights and an arbitrary spacetime sensor set $D$. It asks for a criterion uniform over all media. A related approach uses signs to detect vanishing coordinates, as in [Goldberg and Berman, Rule 2 and Theorem 3.2](https://arxiv.org/pdf/1307.2198) and [Mousavi, Haeri and Mesbahi, Theorems 2 and 3](https://arxiv.org/pdf/1908.05732). Here two fixed coefficients in every row create comparisons between magnitudes even when signs alone allow cancellation.

**Self-posed conjecture.** There is an exact classification of realizable ternary sign patterns by local tests and multiplicative cycle obstructions. For every pattern that passes, a finite gain calculation gives the least possible dynamic range as an infimum and determines attainment. The corresponding threshold for invisible waves at any sensor set is a finite minimum over patterns whenever uniform observability fails. Every threshold at least one and either attainment status occur already on a two-vertex, four-time cylinder with positive temporal coefficients.

For a nonzero field, dynamic range means
$$
\frac{\max_{i}|z_i|}{\min_{i:z_i\ne0}|z_i|}.
$$
`Dynamic` encodes the bound $H$ without division as $|z_j|\le H|z_i|$ for all $j$ and each nonzero $z_i$. A silent wave is a nonzero solution vanishing on $D$. Its existence is equivalent to failure of injectivity of restriction to $D$ for some fixed medium. Subtracting two solutions in that medium gives a silent wave, and a silent wave can be compared with zero. This is `silence`.

## 2. Removing the unknown medium

At a nonzero site $z_i$, the free potential can absorb any residual. At a zero site the only condition is that $T_i z$ belongs to the set of strictly positively weighted sums of the spatial neighbour values. For a finite vector $y$ the set of values $\sum_j c_jy_j$ with every $c_j>0$ is

| Signs present in $y$ | Possible values |
|---|---|
| Neither | $\{0\}$ |
| Positive only | $(0,\infty)$ |
| Negative only | $(-\infty,0)$ |
| Both | $\mathbb R$ |

The first three rows follow by positivity and scaling. In the last case start with all weights one, then increase a single coefficient on a positive or negative entry to adjust the sum in the required direction. `Mix` proves both directions, including empty neighbourhoods.

Why can these choices be made separately despite symmetry? Only a zero site adjacent to a nonzero site constrains their common weight. On every such edge take the value prescribed by its zero endpoint. On edges with two zero or two nonzero endpoints use one. Now choose the potential at each nonzero site by division by $z_i$. At each zero site the previously arranged sum is unchanged, and any potential works. `compatible` proves the exact equivalence.

## 3. From signs to strict and weak gain inequalities

Fix a ternary pattern $\sigma_i\in\{-1,0,1\}$ and write $z_i=\sigma_i x_i$ with $x_i>0$. Magnitudes at zero sites are dummy variables. The code uses `none` for a zero and `some true` and `some false` for positive and negative.

At every zero centre $i$, do the following for each $\epsilon\in\{1,-1\}$. If no spatial neighbour has $\epsilon\sigma_j<0$, require
$$
A x_{L(i)}+B x_{R(i)}\ \trianglerighteq\ 0,
\quad A=\epsilon\alpha_i\sigma_{L(i)},\quad B=\epsilon\beta_i\sigma_{R(i)}.
$$
The comparison is strict when some neighbour has $\epsilon\sigma_j>0$ and weak otherwise. This is exactly the cone table. A row fails the local test if both coefficients are nonpositive and either one is negative or strict positivity is required. A locally viable row with opposite signs gives a gain inequality. For $A<0<B$ it is
$$
(-A/B)\,x_{L(i)}\ \trianglelefteq\ x_{R(i)}
$$
with the same strictness. For $B<0<A$ reverse the arrow and use gain $-B/A$. All other viable rows are automatic. Repeated temporal indices create loops and require no special case.

Write an arrow as $(j,k,g,d)$, with $g>0$ and flag $d$ enforcing $gx_j<x_k$ when true and $gx_j\le x_k$ otherwise. `factorization` proves that (1) holds in some medium for the prescribed field exactly when all local tests pass and all these arrows are satisfied.

## 4. A finite elimination theorem

Gain inequalities become difference inequalities on logarithms. The cycle obstruction and strictness bookkeeping have classical precedents, including [Cotton, Asarin, Maler and Niebert, Section 4](https://www-verimag.imag.fr/PEOPLE/Oded.Maler/Papers/dlsat.pdf). We prove the bounded multiplicative form directly. It keeps exact rational coefficients rational in the finite calculation.

For a nonempty directed walk multiply the gains and combine the flags by disjunction. Two tests are necessary for an assignment $1\le x_i\le H$ with $H\ge1$.

* Every closed walk has gain at most one, strictly less than one when flagged.
* Every walk has gain at most $H$, strictly less than $H$ when flagged.

Indeed composition preserves each indicated comparison. A closed walk permits cancellation of its positive initial magnitude. For the second test the initial magnitude is at least one and the final one at most $H$.

To test sufficiency start with the finite arrow set $E$. Process a list covering all vertices. At a pivot $v$ retain all arrows and adjoin each shortcut obtained by composing one incoming with one outgoing arrow through $v$. Use the set before that pivot for both factors. After the sweep only the following finite checks are needed.

1. Every resulting loop passes the comparison with one.
2. Every resulting arrow passes the comparison with $H$.

Each generated arrow is a walk, so the two walk tests imply these finite checks. Conversely, we now reconstruct the assignment from the finite checks. The construction also explains why a single sweep suffices.

**Partial assignments.** If only a set $U$ of sites has values, check every arrow by substituting $1$ at any unassigned source and $H$ at any unassigned destination. Retain the box bounds. For an empty set of assigned sites this is exactly the ceiling check. Restricting the invariant to arrows whose two endpoints are assigned would lose the remaining capacity to extend the solution.

**Restoring a pivot.** Suppose we have a partial assignment on the remaining list for the arrow set enlarged at $v$. To recover $v$ under the original arrows, form lower endpoints $1$ and $g x_j$ for incoming arrows $(j,v,g,d)$. Form upper endpoints $H$ and $x_k/h$ for outgoing arrows $(v,k,h,e)$. Use the substitutions above at unassigned sites, including $v$ itself. The endpoints inherit the arrow flags and the box endpoints are closed. Each lower endpoint is below every upper endpoint, with equality permitted only when both are closed. The box comparisons follow from the partial assignment. All other comparisons follow from the shortcut of gain $hg$. Thus a value exists by taking a midpoint between the greatest lower and least upper endpoints, or their common value when equal. After insertion, self-loops use the separate loop check. All other arrows follow from the bounds or the previous invariant. A repeated pivot can be skipped on restoration.

Backward induction proves `elimination`. `path_test` gives the all-walk equivalence. The checks apply to arbitrary finite directed constraints with real positive gains and either endpoint convention.

## 5. Pattern thresholds and sensors

Let $E^+$ be the swept arrow set. Let $K$ be the maximum of one and all gains in $E^+$. Mark the threshold open if some flagged arrow in $E^+$ has gain $K$. If all local tests and all loops pass, the box criterion becomes precisely $H\ge K$, with $H>K$ required at an open threshold. In particular $H=K+1$ works, so the loop condition suffices in the absence of a range bound. `cycles` and `range_test` give the prescribed-pattern results, including the all-zero pattern in the normalized box.

For a nonzero field, normalization to the box loses no feasible range. Divide by the smallest nonzero magnitude, which preserves the wave equations in the same medium. Put every unused magnitude equal to one. Conversely any normalized pattern has dynamic range at most its box bound.

There are finitely many ternary patterns. Retain those that are nonzero, vanish at the sensors and pass both local and loop tests. By `sensor_test` the resulting set is empty exactly for uniform observability. If it is nonempty, minimize $K$ over that set. At equality a silent wave exists exactly when at least one minimizing pattern has a closed threshold. The minimum and its endpoint status are unique by `min_frontier` and `unique_frontier`. No observability claim is made for comparing fields in different unknown media.

## 6. Every threshold is possible on a short cylinder

Take $R\ge1$, two sites $A,B$ and four cyclic times $0,1,2,3$. Sense $A$ at even times and $B$ at odd times. The only possible nonzero samples of a silent field are
$$
a=A_1,\qquad b=A_3,\qquad c=B_0,\qquad d=B_2 .
$$
Use unit temporal coefficients except at $A_0$, where the previous coefficient is $R$, and $A_2$, where the next coefficient is $R+1$. Put an undirected spatial edge of weight $v>0$ at time two. Optionally include one at time zero, with weight $u>0$. Set $u=0$ when this optional edge is absent.

The zero rows of (1) imply
$$
Rb+a=uc,\qquad a+(R+1)b=vd,\qquad d=-c.
$$
Hence $b=-(u+v)c$. Nontriviality forces $c\ne0$ and $b\ne0$. Therefore
$$
|a|/|b|=R+\frac{u}{u+v}.
$$
This lower bound applies to every silent field, including any with additional unprescribed zeros.

For the converse set $c=-1$, $d=b=1$, $a=-(R+u)$ and $v=1-u$. In the closed case take $u=0$. In the open case and for any $H>R$, choose $0<u<\min(1,H-R)$. The zero equations hold and the other potentials can be chosen by Section 2. The range is exactly $R+u$. `sharp_cylinder` proves both versions, including $R=1$.

## 7. Independent tests and scope

The rational test script compares gain propagation against Fourier–Motzkin elimination on the original zero equations. At each edge between a zero and a nonzero site it introduces a positive force magnitude, which is free because the weight can be chosen after fixing the nonzero amplitude. The script compares 7,716 range instances, of which 1,522 are feasible, and checks three boundary cases and 1,440 silent-pattern cases on the period-four family. Exact comparisons use rational arithmetic. No script output enters the Lean proof.

The proof depends on free potentials and independent spatial weights at distinct spacetime edges. Constraints tying weights across time or fixing potentials can obstruct the construction. The finite sweep retains all shortcuts, with no polynomial complexity claim. The signs, equations, path criteria and thresholds concern exact data.
