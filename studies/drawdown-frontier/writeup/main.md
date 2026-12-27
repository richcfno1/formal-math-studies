# Which record paths can a finite martingale produce?

## 1. A pair of indistinguishable marginal tests

Start a nonnegative martingale at 1, with cap 4 and two steps. Let $M_i$ be its running maximum including time zero. Consider the following two candidate laws.

| $(M_1,M_2)$ | A | B |
| --- | ---: | ---: |
| $(1,1)$ | 1/2 | 1/2 |
| $(1,2)$ | 1/4 | 1/8 |
| $(1,4)$ | 0 | 1/8 |
| $(2,2)$ | 1/8 | 1/4 |
| $(2,4)$ | 1/8 | 0 |

They have the same distribution at each date. A is feasible. Mix two strategies equally. The first waits one step and bets from 1 to 2 or 0. The second bets immediately from 1 to 2 or 0 and then from 2 to 4 or 0 if still solvent. Each bet is fair.

B is impossible. The event $M_1=2$ has probability $1/4$ and contributes $1/2$ to the mean wealth at time one. The event $M_1=1$ therefore contributes $1/2$, and by the martingale property its contribution at time two must remain $1/2$. Under B the new records on that event alone require $2(1/8)+4(1/8)=3/4$, impossible by nonnegativity. The inverse below also detects the obstruction. It assigns B a signed weight of $-1/4$ at the flat schedule $(1,1)$.

This illustrates the question studied here. Given the joint distribution of the consecutive records, including the dates on which they did not change, decide feasibility at that horizon and recover a canonical realization.

## 2. Model and result

A node has record $m>0$, wealth $x$ and $n$ steps left. Fix a cap $B\ge m$ and a function $h$ satisfying

$$
h(u)<u \quad (0<u\le B).
$$

The state must satisfy $h(m)\le x\le m$. A transition draws a wealth $y$ from a finite distribution of mean $x$ and moves to record $z=\max(m,y)$. The successor state must again be valid. This permits repeated wealth values with different futures. Every branch has the same time horizon. The constraint implies $y\ge h(m)$, since either $z=m$ or $y>m$. No monotonicity, continuity or sign condition on $h$ is needed. When $h$ is the usual increasing drawdown floor, it is evaluated at the updated record.

[`Attain`](../lean/Trees.lean) defines this model recursively. A law acts on arbitrary real payoffs on lists by finite expectation. This avoids topological closure and measurability questions. Equalities between laws encompass every path event, including zero increments. The empty path has unit mass for $n=0$.

A **plan** is $p=(z_1,\ldots,z_n)$ with $m\le z_1\le\cdots\le z_n\le B$. Its **ladder** $K_{m,x}(p)$ tries $z=z_1$ with probability

$$
w(m,x,z)=\frac{x-h(m)}{z-h(m)}.
$$

Success moves to $(z,z)$ and continues with the tail of the plan. Failure gives wealth $h(m)$ and a constant record $m$ forever. The mean is $x$ and every transition is feasible. In particular a target equal to the current record is permitted even when wealth starts below the record.

**Representation and inversion.** The attainable record laws are exactly the finite convex hull of the ladders. For $x>h(m)$ every such law has a unique probability distribution over plans. Each ladder is exposed by a path payoff. A finitely supported probability law on valid record paths belongs to the hull exactly when the signed weights of Section 4 are nonnegative. When $x=h(m)$, only the flat record law is attainable.

The main formal statements are [`hull_iff`](../lean/Reduction.lean), [`unique_mixture`](../lean/Simplex.lean), [`intrinsic_test`](../lean/Criterion.lean), [`exposed`](../lean/Recovery.lean) and [`at_floor`](../lean/Main.lean). Here a simplex means uniqueness of finite barycentric coordinates in the generating family. No assertion about a compact Choquet simplex is needed.

## 3. The surplus argument

Convexity in a fixed number of steps matters. For two feasible trees, take the disjoint union of their first branch sets and scale the two groups of probabilities by their mixing weights. The child trees are unchanged. This construction uses exactly one first step, so implementations respect the available time. The zero-step case has one law. [`tree_convex` and `implement`](../lean/Mix.lean) give one inclusion.

For the converse, suppose the first transition has probabilities $b_i$, wealths $y_i$, records $z_i=\max(m,y_i)$ and conditional future record laws $L_i$. Write $D$ for the flat law of length $n$, $c=h(m)$ and $J_z$ for prepending the record $z$. The key claim is that there exists a mixture $A_i$ of length-$n$ ladders started at $(m,x)$ with

$$
(x-c)(J_{z_i}L_i-D)=(y_i-c)(A_i-D).
$$

By induction the child is a mixture. The relation is preserved under simultaneous convex combinations. Check it on a child ladder with plan $p$ by taking the parent plan $(z_i,p)$. When $y_i\ge m$ the child starts at its record and the identity is the first-step rule. For $y_i\le m$, the child's excess law over its flat law scales linearly with $y_i-c$. This follows by expanding its first bet and holds for an empty tail too. [`affine_start`, `lift_plan` and `lift_child`](../lean/Lift.lean) prove the identity without dividing by a child surplus that may vanish.

For $x>c$ the new mixture weights are

$$
b'_i=b_i\frac{y_i-c}{x-c}.
$$

They sum to one by the martingale property. Summing the claim gives $\sum_i b_iJ_{z_i}L_i=\sum_i b'_i A_i$, which proves the reduction. If $x=c$, each branch of positive weight has $y_i=c$. The induction hypothesis at the floor forces the flat law. This also explains why zero-weight branches need no extra positivity assumptions.

## 4. The inverse and a finite feasibility test

For any payoff $g$ on plans, define a payoff $T_{m,x}g$ on records. At length zero return $g(\varnothing)$. When the first observed record is $z$ and the tail is $u$ of length $n-1$, let $g_z(q)=g(z,q)$ and set

$$
(T_{m,x}g)(z,u)=
\frac{(T_{z,z}g_z)(u)-(1-w(m,x,z))g(m,\ldots,m)}{w(m,x,z)}.
$$

All denominators are positive above the initial floor. The transform is linear and preserves constants. On the flat observed path it returns the flat plan's payoff, by induction. Consequently

$$
K_{m,x}(p)[T_{m,x}g]=g(p).
$$

Indeed the failure term in the expectation cancels the subtracted constant exactly. This also works when a first target $m$ and a first failure have the same visible record. Applying the transform to $g(p)=K_{m,x}(p)[F]$ similarly returns $F$ on every valid path. See [`inverse_ladder`](../lean/Decode.lean) and [`right_inverse`](../lean/Recovery.lean).

Given a candidate law $L$, compute $\mu(p)=L[T_{m,x}\mathbf{1}_{\{p\}}]$. The decoder has total mass one. For each input atom $q$ it is supported on $q$ and paths formed by keeping a prefix of $q$ and freezing the remaining entries at the current record. Explicitly, set $z_0=m$, $w_1=w(m,x,z_1)$, $w_i=w(z_{i-1},z_{i-1},z_i)$ for $i>1$ and $P_j=\prod_{i=1}^j w_i$ with $P_0=1$. An atom at $q=(z_1,\ldots,z_n)$ contributes

* mass $1/P_n$ at $q$,
* mass $1/P_{i-1}-1/P_i$ at the path frozen just before step $i$, for $1\le i\le n$.

Add contributions at coinciding paths. This expansion follows by iterating the recursion. For $s$ observed atoms at most $(n+1)s$ candidate paths need inspection. The [rational script](../scripts/check.py) implements this expansion. The Lean proof uses [finite support and normalization](../lean/Criterion.lean) and [positive mass reconstruction](../lean/FiniteMass.lean). The explicit operation count is an observation about the expansion.

If the weights are nonnegative, encode the resulting plan distribution using the ladders. The right inverse recovers $L$. Conversely the left inverse recovers the unique mixing law of any feasible $L$. In particular the payoff $T_{m,x}\mathbf{1}_{\{p\}}$ exposes the ladder $K_{m,x}(p)$ because expectation one forces all the mass onto $p$. This gives both a feasibility test and an explicit witness of infeasibility when a negative coordinate occurs.

## 5. Proportional drawdown

Now $h(u)=au$ with $0<a<1$. For $n\ge1$ set

$$
r=(B/m)^{1/n},\qquad q=\frac{(1-a)r}{r-a},\qquad
V=\frac{x-(x-am)q^n}{a}.
$$

**Maximum and rigidity.** The largest expected final record is $V$. Exactly one record law attains it, the ladder on the geometric plan $z_i=mr^i$. There is no uniqueness claim for the underlying wealth tree. When $x=am$ or $B=m$, the optimum law is flat. The formula for any positive starting record and any cap is [`arbitrary_cap`](../lean/Main.lean).

For a plan $p$ write $z_0=m$, $H=z_n$ and

$$
Q(p)=\prod_{i=1}^n\frac{(1-a)z_i}{z_i-az_{i-1}}.
$$

The same product governs two different statistics. If $E_p$ denotes expectation for the ladder and $P_n$ is the probability of completing all its bets successfully, then

$$
x-aE_p M_n=(x-am)Q(p)=(1-a)H P_n.
$$

The first equality follows by substituting the first-step rule into the expected terminal record and applying induction. The second follows by multiplying the conditional success probabilities, keeping the first surplus $x-am$ distinct from later ones. See [`peak_product` and `completion_product`](../lean/Peak.lean). There is a distinction between observing the final target and completing every bet. On a completely flat plan with $x<m$ the first bet may fail without changing the visible path. Following any successful bet, a repeated target succeeds with probability one.

## 6. A stability bound visible from records

Put $c=a/(r-a)$, $u_i=rz_{i-1}/z_i$ and

$$
D(p)=c\left(\sum_{i=1}^n(\sqrt{u_i}-1)^2+\log\frac{B}{H}\right).
$$

Every summand and the terminal term are nonnegative. If $v_i=q(z_i-az_{i-1})/((1-a)z_i)$, then $v_i-1=-c(u_i-1)$. Using $\log v\le v-1$ and applying the same inequality to $\sqrt u$ gives

$$
-\log v_i-c\log u_i
\ \ge\ c(u_i-1-\log u_i)
\ \ge\ c(\sqrt{u_i}-1)^2.
$$

Since $\prod_i u_i=B/H$ and $\prod_i v_i=q^n/Q(p)$, summing and applying the log inequality once more gives

$$
Q(p)\ \ge\ q^n(1+D(p)).
$$

The formal proof uses [local slack](../lean/Loss.lean) followed by [the telescoping bound and its equality test](../lean/Product.lean). Equality $Q(p)=q^n$ forces every ratio to be geometric. Conversely [the geometric plan](../lean/Geometric.lean) is feasible and gives $Q=q^n$. If $x>am$, the peak identity therefore gives uniqueness on generators and then on the whole hull by [`unique_max`](../lean/Recovery.lean). At the initial floor the separate flat-law argument applies.

More quantitatively, for every attainable record law $L$ above the initial floor with decoded plan law $\mu$,

$$
(x-am)q^n\,\mathbb E_{\mu}D
\ \le\ a\bigl(V-\mathbb E_L M_n\bigr).
$$

This is [`stability`](../lean/Optimality.lean). The left side is observable as $(x-am)q^n L[T_{m,x}D]$. The estimate concerns the recovered schedules. An optimal ladder can fail early, so its observed records need not be close to the successful geometric trajectory.

## 7. Sharp inverse amplification

For $x>am$, completion is least likely on the geometric plan. Indeed

$$
P_n=\frac{(x-am)Q(p)}{(1-a)H}
\ \ge\ P_*=\frac{(x-am)q^n}{(1-a)B}>0,
$$

with equality exactly on that plan. For any test function with $|g|\le1$ on length-$n$ paths, the recursion implies

$$
|(T_{m,x}g)(p)|\le \frac{2}{P_n}-1\le\frac{2}{P_*}-1.
$$

The first inequality also holds for every admissible floor above which the process starts. One proof sums the absolute contributions of the signed expansion. The Lean argument uses induction and the triangle inequality. If $B>m$, all geometric steps are strict. Take $g$ equal to 1 at the geometric plan and $-1$ elsewhere. Every early failure then has sign opposite to a successful completion, so both bounds are attained. When $B=m$ the only record path is flat and the exact amplification on that domain is one.

[`inverse_bound` and `inverse_sharp`](../lean/Sensitivity.lean) prove the pathwise statements. [`complete_min`, `control` and `control_sharp`](../lean/Condition.lean) give the common optimizer. The sharp constant here is for bounded payoffs under the inverse on the full path domain. Restricting perturbations to differences of two probability laws would impose an additional zero-mass condition.

For example, take $m=x=1$, $a=1/2$, $B=4$, $n=2$. We have $r=2$, $q=2/3$, $V=14/9$, $P_*=1/9$ and amplification 17. The ladder produces $(1,1),(2,2),(2,4)$ with probabilities $2/3,2/9,1/9$. A unit observation at $(2,4)$ decodes to signed masses $-2,-6,9$ at those paths.

## 8. Relation to earlier work and scope

[Hill and Kertz (1983)](https://doi.org/10.1090/S0002-9947-1983-0697070-7) give a reduction for the expected maximum in Proposition 2.6, extremal constructions in Proposition 3.3 and a complete bounded martingale region in Theorem 3.6. Their Corollary 3.4 credits [Dubins and Pitman (1980)](https://doi.org/10.1007/BF00538887) for the classical martingale bound. With cap one and $x=m$, the limit of $V$ as $a$ decreases to zero is $m(1+n(1-m^{1/n}))$, consistent with that bound. This limiting comparison follows by differentiation and lies outside the Lean statements for positive rates.

[Rogers (1993)](https://doi.org/10.1007/BF01196729) characterizes the joint law of a terminal value and a maximum for uniformly integrable martingales. [Carraro, El Karoui and Obłój (2012)](https://arxiv.org/abs/0902.1328) investigate drawdown constraints and Azéma–Yor processes in a setting with continuous running maximum. The present question fixes every observation date and keeps the full sequence of records. No terminal distribution is prescribed. The path inversion and coincidence of the optimizer with the worst case for conditioning are the main subjects of this study. The literature search did not establish priority.

All trees and mixtures in the proofs are finite. The results do not establish a corresponding representation for arbitrary probability spaces, unbounded time horizons or limits of the finite hull. The two numerical examples and the explicit enumeration bound explain the theorems. They are separate from the formal statements.
