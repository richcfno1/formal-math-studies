# What changes when room prices must be whole cents?

Real-valued rent division permits continuous adjustments. A landlord collecting an integer number of cents has a further constraint. Even if both the cheapest and the most expensive envy-free plans use integer prices, there can be missing totals between them. We ask how large a hole can be, what information it carries about the underlying assignment, and whether it can be predicted by observing only minimum totals.

Two principles organize the answer. Globally fixed rent differences force some rooms to move together. The size of the largest such group gives the exact worst gap. Local implications between price increases determine the finer structure of the attainable totals. These implications can themselves be measured by changing two price floors at a time.

The integer questions in these notes extend the room bounds in [Gangam, Taherijam and Vazirani, §4, Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.32/LIPIcs.FSTTCS.2025.32.pdf#page=5). The valuation reserve is motivated by [Peters, Procaccia and Zhu, §3, Proposition 3.1](https://papers.nips.cc/paper/2022/file/5a1a10c2c2c9b9af1514687bc24b8f3d-Paper-Conference.pdf#page=4). The general theory of ordered sets of graph potentials appears in [Felsner and Knauer, Theorems 3 and 8](https://arxiv.org/pdf/0811.1541). We give explicit constructions for the total, reserve and observation questions. The proofs in the linked Lean modules require no results about assignment games or lattice representations as external premises.

## 1. Model and reduction

Fix a nonempty finite set of $n$ rooms, one agent per room. Relabel agents so that the proposed assignment is the identity. Write $v_{ij}$ for agent $i$'s value for room $j$. All reports are integers and may be signed. A room price $x_j$ gives utility $v_{ij}-x_j$. A common price vector must work for all integral perturbations $u$ satisfying

$$
\sum_j |u_{ij}-v_{ij}|\le r\qquad\text{for every }i,
$$

where $r$ is a nonnegative integer. We use no normalization on the rows. The term **reserve** means this radius in cents. Floors $\ell$ and caps $u^{\max}$ are integral, and the hard total is $T\in\mathbb Z$. A box means the coordinate interval $[\ell,u^{\max}]$. We specify when nonnegative floors are required.

For $i\ne j$, a rival's utility advantage can increase by at most $r$, and adding $r$ solely to the value of room $j$ realizes that increase. The exact system of robust comparisons is

$$
x_i-x_j\le W_{ij},\qquad W_{ii}=0,\qquad W_{ij}=v_{ii}-v_{ij}-r\quad (i\ne j).
$$

Write $P(W)$ for its integer solutions, before any box or total, and $\tau(x)=\sum_i x_i$. The reduction is `robust_iff`. A given assignment may have no supporting price at the specified reserve. Our tests detect that case. Structural statements about worst gaps or uniqueness assume $P(W)\ne\varnothing$.

**May the assignment change?** Suppose the identity has some ordinary envy-free supporting price $p$. Summing the utility inequalities against a permutation $e$ cancels payments, so $\sum_i v_{ii}\ge\sum_i v_{i,e(i)}$. If $e$ is envy-free at another price $x$, comparing its assigned rooms to the identity in the reverse direction forces equality in every row. Thus the identity is also envy-free at $x$. If $e$ works at positive reserve, no moved agent could have such a tie. Increasing the value of the original room by the reserve would break it. Hence, given the original support, allowing a different fixed assignment at the queried price gives exactly the same feasible prices. See `optimum`, `transfer` and `fixed_assignment`. We do not allow recomputing the assignment after observing each error.

## 2. Implied comparisons and endpoint prices

Apply the [Floyd elimination recurrence](https://doi.org/10.1145/367766.368168) once at each pivot $k$, in any order,

$$
W'_{ij}=\min(W_{ij},W_{ik}+W_{kj}).
$$

Write $C$ for the final matrix. Each update preserves exactly the supporting prices by adding the two relevant comparisons. A negative diagonal rules out support. Otherwise every processed pivot gives a triangle inequality at the end,

$$
C_{ii}=0,\qquad C_{ij}\le C_{ik}+C_{kj}.
$$

For completeness, when a new pivot is used, expand the two minima on the right of a previously established inequality. Each mixed route is controlled by the previous inequality to or from the new pivot. The route using the new pivot twice only adds a return cost, which is nonnegative by the previous inequality and the diagonal test. Diagonal values only decrease, so it suffices to test them at the end. This is the induction in `sweep_triangle`.

Each column $x_i=C_{ij}$ belongs to $P(C)$ and attains $x_i-x_j=C_{ij}$. Thus $C_{ij}$ is the greatest possible difference over all supporting prices. This proves feasibility and makes the matrix canonical even when several elimination orders are available.

In the rest of the note, $C$ is closed with zero diagonal. Define

$$
a_j=\max_i(\ell_i-C_{ij}),\qquad b_i=\min_j(u^{\max}_j+C_{ij}).
$$

The triangle inequalities show that both vectors support $C$. Every supporting price above the floors dominates $a$, and every supporting price below the caps is dominated by $b$. Consequently a box is nonempty exactly when $a\le u^{\max}$, and inside it the extreme prices are $a,b$. These are componentwise statements, which are stronger than simply minimizing and maximizing totals.

### Rational test

`Fractional` represents a rational price by an integer numerator vector $p$ over a common positive denominator $q$. Comparison constraints become $p_i-p_j\le qW_{ij}$, and a fixed total means $\tau(p)=qT$. Rounding all coordinates down, or all up, preserves every integral comparison and both box bounds. For example $p_i/q\le p_j/q+W_{ij}$ implies the floor inequality. This argument also covers negative entries. The two rounded totals bracket $T$. Conversely interpolation between any two ordered supporting prices of bracketing totals gives a rational plan. Equal endpoint totals require no division. Thus `rational_test` reduces rational feasibility to

$$
C_{ii}\ge0\ \text{for all }i,\qquad a\le u^{\max},\qquad \tau(a)\le T\le\tau(b).
$$

## 3. The sharp gap theorem

Call $i$ and $j$ **tied** if $C_{ij}+C_{ji}=0$. Every supporting price then has the same difference between those rooms. Conversely evaluating a fixed difference at the two column prices proves this equality. Thus being tied is an equivalence relation. Denote the block of $i$ by $B_i$ and set $K=\max_i |B_i|$.

**Theorem.** Over all boxes with nonnegative floors, the largest difference between two consecutive attainable integer totals is $K$. The least integer tolerance that works for every rationally feasible integer target is $\lfloor K/2\rfloor$.

### From a local implication to a global block

At $x\in P(C)$ let $F_x(i)=\{j:x_i-x_j=C_{ij}\}$. These are the rooms that must follow when $i$'s price rises from $x$ without decreasing any price. The triangle inequality gives $F_x(j)\subseteq F_x(i)$ whenever $j\in F_x(i)$. Raising the entire set $F_x(i)$ by one preserves support. Only an inequality from an increased room to an unchanged one could fail, and an integral inequality can fail after this change only if it was tight. Transitivity excludes that case.

Take comparable supports $x\le y$, $x\ne y$. Among rooms with $x_i<y_i$, choose one minimizing $|F_x(i)|$. Each follower is also strictly below $y$. Hence every follower has the same follower set by minimality and inclusion. Every follower must therefore see $i$ as a follower too. The two tight equalities make them tied. Conversely all tied rooms must follow. We have obtained

$$
F_x(i)=B_i,\qquad x+\mathbf1_{B_i}\in P(C),\qquad x+\mathbf1_{B_i}\le y.
$$

Applying this move repeatedly from the lowest price in the box to the highest gives a chain with jumps of size at most $K$. The Lean argument `bracket` stops at the first crossing of a specified target, using the remaining difference in totals as a termination measure. Any extra feasible prices can only subdivide these jumps.

### Every block witnesses its own obstruction

Fix $i$ and take column $i$, adding a constant large enough to make all prices nonnegative. At this price $x$, the equality $x_i-x_j=C_{ij}$ is exactly $-C_{ji}=C_{ij}$. Thus $F_x(i)=B_i$. Put $y=x+\mathbf1_{B_i}$. In the box $[x,y]$, fixed differences force every member of the block to choose the same increment. There are exactly two supported integer prices. This proves sharpness for each block individually, including singleton blocks.

The nearest endpoint in an integer gap of size $k$ costs at most $\lfloor k/2\rfloor$ cents of total adjustment. The isolated block realizes that loss at an integer midpoint by interpolation. More precisely `tolerance_iff` says that a tolerance $a_0\in\mathbb N$ works exactly when $|B_i|\le2a_0+1$ for every $i$. The adjustment changes the total only. Both caps and comparison margins remain hard constraints.

## 4. A welfare certificate for universal exact rounding

Write $V(e)=\sum_i v_{i,e(i)}$ for assignment welfare and $\mu(e)$ for the number of moved agents. The following characterizations are equivalent when $W$ has a support.

1. Every rationally attainable integer total in every nonnegative price box is attainable with integer prices.
2. All blocks have size one.
3. There exists an integer vector $p$ with $p_i-p_j<nW_{ij}$ for $i\ne j$.
4. For every nonidentity permutation $e$,

$$
V(e)+r\mu(e)<V(\mathrm{id}).
$$

The gap theorem gives the first equivalence. For the next implication, sum all column prices, $p_i=\sum_k C_{ik}$. Every column contributes at most $C_{ij}$ to $p_i-p_j$. Column $i$ contributes strictly less if $i,j$ are not tied, since $-C_{ji}<C_{ij}$. This proves strict support on a grid of denominator $n$. Summing strict differences around an assignment proves item 4, since the sum of the differences is zero and $\sum_i W_{i,e(i)}=V(\mathrm{id})-V(e)-r\mu(e)$.

For the converse we need a comparison in the **input** matrix. A zero return cost in the closed matrix alone gives no particular permutation of original rooms. Suppose $B_k$ has size at least two and take $p_i=C_{ik}$. Every member $i$ of this block has a tight comparison in $W$ to another room in the same block. Indeed, any tight outgoing comparison $p_i-p_j=W_{ij}$ satisfies

$$
C_{kj}\le C_{ki}+C_{ij}\le C_{ki}+W_{ij}=-C_{jk},
$$

which forces $j\in B_k$. If there were no tight outgoing comparison to a distinct room, raising $i$ alone by one would preserve $W$, contradicting its fixed difference with another member.

Choose a tight successor other than itself for each member. Restrict the successor map to a minimal nonempty forward-invariant subset. Its image is again a nonempty forward-invariant subset, so the restriction is onto and therefore a permutation. Extend by the identity outside the subset. This nontrivial permutation uses only tight comparisons and has total comparison cost zero. It violates item 4, completing the argument in `alternative` and `reserve_criterion`.

At reserve zero the criterion reduces to uniqueness of the welfare maximizer. The fixed-assignment transfer from Section 1 makes this statement valid even if an integer solution may pick an alternative assignment. The quantifier over **all** boxes is essential. Even very large blocks cause no problem in a box containing just one supported price.

### The price of preserving the exact total

Suppose the original comparison bounds are $A$, and $B_{ij}\ge A_{ij}+1$ for all distinct rooms. For a rationally feasible plan, rounding all prices down gives a strict integer support for $B$, and rounding up gives a second support. Their totals bracket the original one. The relaxed matrix has only singleton blocks. Indeed strict support persists through each pivot, and a tied pair could not satisfy both strict inequalities. Thus an integer price vector attains the exact total for $B$. Applying this argument within the box of coordinate floors and ceilings keeps every component within one cent of the original price.

For the rent model this gives `robust_discount`. If reserve $r+1$ is achievable on a rational grid, reserve $r$ is achievable with integer prices at the same total. Sharpness holds at every positive integer reserve $s$ and every size $n\ge2$. Give each agent value $s$ for the assigned room and zero for every other room. At reserve $s$ all prices are tied. With box $[0,1]^n$ and total one the uniform fractional price $1/n$ works, while integer prices cannot. At reserve $s-1$ any one room may charge the cent. The theorem `discount_sharp` proves the separation.

## 5. All totals in an individual box

The largest block controls the worst gap. To decide a specific total we need the interactions among potential increases. Tighten the box to the supporting endpoints $a,b$ from Section 2. Form a finite set of events

$$
E=\{(i,t):a_i<t\le b_i,\ t\in\mathbb Z\}.
$$

Selecting event $(i,t)$ means the price has reached at least $t$. Define the implication

$$
(i,t)\longrightarrow(j,s)\qquad\Longleftrightarrow\qquad s+C_{ij}\le t.
$$

The diagonal and triangle laws make this a preorder. A supported price $x$ selects an upper set, of size $\tau(x)-\tau(a)$. Conversely any upper set selects a prefix in each coordinate. Choose the largest selected threshold there, falling back to $a_i$ if none was selected. If the resulting vector violates $x_i-x_j\le C_{ij}$, feasibility of $a,b$ forces $a_i<x_i$ and $x_j<b_j$. Thus the selected event $(i,x_i)$ implies the unselected event $(j,x_j+1)$, a contradiction.

Consequently the attainable totals are precisely $\tau(a)$ plus the upper-set cardinalities. `integer_test` covers also empty boxes and negative diagonals. The number of events is $\sum_i(b_i-a_i)$, which can be large compared with a binary description of the bounds.

**Converse construction.** Fix a finite index set, positive integer weights $w_i$, any reflexive relation $R$ and any nonnegative integer reserve $r$. Create $w_i$ copies of each index. The price box is $[0,1]$ at each copy. Each agent values its own room at $r+1$. It values another room at one if the underlying indices satisfy $R$, and at zero otherwise. At reserve $r$ the related comparisons force $x_i\le x_j$, while unrelated comparisons allow a difference of one. All copies of one index must therefore have equal prices. In `realization` the resulting totals are exactly

$$
\left\{\sum_i w_i z_i:z_i\in\{0,1\},\quad iRj\Longrightarrow z_i\le z_j\right\}.
$$

For the equality relation the result gives arbitrary subset sums. For example weights two and three give totals $0,2,3,5$, with missing values at both ends despite relatively prime weights. This uses one room per unit of weight and does not imply a hardness result under binary encoding.

## 6. Measuring the feasible price set

Now suppose only a supporting baseline $p$ is known. The experiment raises floors to $p+\ell$ and asks for the **minimum additional total**. There are no caps in this experiment. The price vector itself is unobserved. Let

$$
D_{ij}=C_{ij}-p_i+p_j,\qquad
H(\ell)=\sum_j\max_i(\ell_i-D_{ij}).
$$

The slack matrix $D$ is closed and nonnegative. By Section 2 the minimum is attained and equals $H(\ell)$, as formalized by `response_spec`. Because any input and its closure have identical supporting prices, this value is observable without knowing $C$.

### One adjustable floor

Raising only floor $i$ by $h\ge0$ gives $H(he_i)=\sum_j(h-D_{ij})_+$. The first value at $h=1$ counts zeros in the row. At each $s\ge1$ the second difference of that function counts entries equal to $s$. Conversely those counts determine every one-floor response by grouping the terms. If $d$ bounds the entries, the values through $d+1$ suffice. This is `unary_iff`.

The histogram loses the labels. For example these two closed matrices with baseline zero have the same single-floor responses at every nonnegative height,

$$
A=\begin{pmatrix}0&1&2\\2&0&1\\1&2&0\end{pmatrix},
\qquad B=A^{\mathsf T}.
$$

They describe ordinary markets at reserve zero by taking value two for each assigned room and subtracting the corresponding entry for each alternative. Raising the first floor to two gives minimum additional rent three in both markets. Raising the second floor to one as well still costs three for $A$, but costs four for $B$. See `one_blind` and `two_see`.

### A second floor of height one

For any ordered pair of rooms compare the first query with $\max(he_i,e_j)$, using coordinatewise maximum. The second floor costs nothing precisely when the least price vector already gives its room an increase of at least one. Otherwise the new least vector is coordinatewise larger and differs somewhere, so its total is strictly larger. Thus

$$
H(\max(he_i,e_j))=H(he_i)\quad\Longleftrightarrow\quad D_{ij}<h.
$$

The first free height recovers the directed slack plus one. If $d$ is an upper bound on the original comparison slacks, the closed slacks are also at most $d$. Testing heights $1,\ldots,d$ determines every entry, assigning $d$ to a never-free pair. There is no need for a known entrywise tight bound. Each threshold predicate is monotone, so binary search also suffices.

The theorem `recover` compares two candidate markets with the same supporting baseline and common bound $d$. They give identical equality bits precisely when their entire sets of supporting integer prices coincide. Indeed the bits determine $D$ and therefore $C$. Conversely equality of supporting sets determines $C$ by the column witnesses. The recovered matrix predicts every box spectrum from Section 5 and every worst-case loss from Section 3. Raw valuations are not identifiable, since redundant inequalities may have no effect on this matrix.

## 7. Independent finite checks and boundaries

The [Python cross-check](../scripts/crosscheck.py) enumerates all zero-diagonal comparison matrices on one through three rooms with off-diagonal entries in $\{-1,0,1,2\}$. A supporting price, if present, can be translated to minimum zero and then has maximum at most two. This allows direct tests of support, maximal differences and permutation costs. Of 4,113 signed matrices, 1,919 support the proposed assignment.

For the 739 matrices with entries in $\{0,1,2\}$ the test enumerates supporting prices in $[0,3]^n$. It compares gaps and discrepancies across 95,424 ordered endpoint boxes and independently enumerates upper sets for the 81,294 boxes with at most five threshold events. It tests 19,794 aggregate probe comparisons. Nonnegative bounds allow capping all prices at three in these probes without breaking a comparison. Finally, 38,100 feasible plans on grids of denominator two or three with integer totals were checked for exact-total rounding after relaxation by one. A further 530 replicated markets, with one to three indices of weights one or two and every reflexive relation on those indices, were tested by enumerating binary prices and the actual row errors of radius one. All tests passed. They supply no premise to the proofs.

The formal results concern signed integral reports, finitely many rooms, quasi-linear utilities and a fixed positive unit of account. They do not establish a strategyproof mechanism, a probabilistic uncertainty model or an efficient binary-encoded algorithm for all missing totals. The papers cited above give important precedents for the setting and several ingredients. The questions combining total gaps, reserves and inverse measurements are formulated here. The literature search in [metadata](../metadata.json) cannot certify priority.
