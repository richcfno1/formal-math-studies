# A complete outcome test for play on at least k stacks

## 1. The disputed row

Matthieu Dufour and Silvia Heubach study Slow $A$-Nim in [INTEGERS 26 (2026), G3](https://doi.org/10.5281/zenodo.20931511). This study concerns [Conjecture 1, p. 23](https://math.colgate.edu/~integers/aag3/aag3.pdf#page=23). In their notation $A=\{k,k+1,\ldots,n\}$. Each move takes exactly one token from each of any allowed number of distinct positive stacks. The player without a move loses.

The paper formulates the conjecture on the reduced playable graph. Section 2 verifies that reduction from the literal game. For a reduced position $x$, let $s=\sum_i x_i\bmod 2k$ and let $o$ count its odd entries. These numbers have the same parity. Below the central row $s=k-1$, the paper uses the condition $o\le s$. Above that row, up to $s=2k-2$, it uses $o\le 2(k-1)-s$. On the central row itself it requires $1\le o\le k-1$ with $o\equiv n\bmod 2$.

There are two independent problems with that middle condition.

* At $k=3$, $(1,1,2,2,2)$ is reduced, with $(s,o)=(2,2)$. Its three stacks of height two guarantee a second move. Two moves leave at most two tokens, so no third move is possible. The player to move loses, although $o$ and $n=5$ have different parities. This example and a family for every $k\ge3$ were given by [Shivam Patel on MathDB](https://mathdb.com/p/y09e18b52fb5/the-conjecture-on-p-positions-for-slow-setnim-with-at-least).
* At the same threshold, $(2,2,2,2)$ is also reduced and losing in two moves. Here $o=0$. The special-case [Theorem 8, pp. 20–21](https://math.colgate.edu/~integers/aag3/aag3.pdf#page=20) allows this endpoint when $k=n-1$. The first line of failure in this example is the additional positivity test in Conjecture 1.

The natural correction is to use the two sloping boundaries on the whole grid. Lean proves that correction and classifies every pair $(n,k)$ for which the distinction matters. The proof goes through a separate solution on unreduced boards.

## 2. Capacity and the playable graph

For fixed $k>0$ write

$$
 C_t(x)=\sum_i\min(x_i,t),\qquad
 T(x)=\max\{t\in\mathbb N:C_t(x)\ge kt\}.
$$

The rank $T$ is the classical Tetris value. See [Boros, Gurvich, Ho, Makino and Mursic, Lemma 7 in the arXiv version](https://arxiv.org/pdf/1508.04484#page=7) for the clipped-sum characterization. We need its direct interpretation for the current rules, with a refinement for one prescribed stack.

### The capacity test

Count the stacks strictly above $t$ by $H_t(x)$. Then

$$
 C_{t+1}=C_t+H_t,\qquad tH_t\le C_t.
$$

If $C_{t+1}\ge k(t+1)$, then $C_t\ge kt$. For $H_t\ge k$ use the second inequality. For $H_t<k$ use the first identity. Feasibility is therefore an initial segment, and $T$ is finite because $kt\le\sum_i x_i$. The Lean function `rank` uses a bounded maximum and `rank_iff` proves its threshold specification.

For a literal move $x\to y$ on $a$ stacks,

$$
 C_t(y)+a\le C_{t+1}(x).
$$

Thus $T$ drops strictly at each move. Conversely, if $t+1$ is feasible, at least $k$ stacks are positive. Select exactly $k$ of them, using stacks above $t$ first. The loss in $C_t$ is at most $\max(0,k-H_t)$. The two identities yield $C_t(y)\ge kt$. The lemma `cheap_drop` verifies selection by induction on the stack list. Applying the argument repeatedly proves `path_iff`. One can play a sequence of $t$ moves precisely when $t\le T(x)$.

### A prescribed stack

Fix a coordinate $i$. A longest play can select $i$ on every turn until its stack empties. To see the key step, suppose the current height there is $v+1$ and $t+1$ rounds are feasible. Remove this coordinate temporarily and call the remainder $u$. The hypothesis says

$$
 k(t+1)\le\min(v,t)+1+C_t(u)+H_t(u).
$$

Choose $k-1$ other stacks in $u$ by the same priority rule and include $i$. If $H_t(u)\le k-1$, the bound on the loss in $C_t(u)$ and the displayed inequality suffice. If $H_t(u)\ge k$, the tall stacks alone still supply $kt$ units below the cut after this selection. Either way, the residual board admits another $t$ turns. When $i$ is empty one can simply choose a longest continuation. This proves `focused_finish`.

Any play removes at most $T(x)$ tokens from one stack. Consequently the minimum number remaining at $i$ among all terminal descendants equals $\max(0,x_i-T(x))$. Different coordinates may have different minimizing plays. This matches Definition 2 on page 7 of the source exactly. The reduced board is

$$
 \rho(x)_i=\min(x_i,T(x)).
$$

It is fixed by this operation exactly when $kx_i\le\sum_j x_j$ for every $i$, the paper's NIRB criterion. Indeed, the clipped board has sum at least $kT(x)$, so satisfies these inequalities. Conversely, when they hold, every height is at most $\lfloor\sum_j x_j/k\rfloor$. The latter cut is feasible and equals $T(x)$.

### Projection of moves

The cap at $T(x)$ leaves $T$ unchanged. If two boards agree after clipping at a positive level $t$, the same selection is legal on either and the results agree after clipping at $t-1$. When both initial ranks equal $t$, the resulting ranks are at most $t-1$. They therefore coincide, as do the reduced successors. This proves both directions of the playable transition rule

$$
 \rho(x)\longrightarrow z\quad\Longleftrightarrow\quad
 \exists y,\ x\to y\ \text{and}\ \rho(y)=z .
$$

Here the left edge uses the rule of applying a literal move and then reducing. `project_iff` and `losing_project` transfer outcomes. Labels are retained so that a particular stack can be followed. `order_independent` proves that permutations preserve both outcome and duration.

## 3. Half heights solve the original game

Round heights down and up after dividing by two,

$$
 u(x)_i=\lfloor x_i/2\rfloor,\qquad v(x)_i=\lceil x_i/2\rceil.
$$

Set $m(x)=T(u(x))$ and $c(x)=T(v(x))$. Always $m(x)\le c(x)$. For every move $x\to y$ we have the three inequalities

$$
 \boxed{\quad m(y)\le m(x)\le c(y),\qquad m(y)<c(x).\quad}
$$

The first two follow from $u(y)\le u(x)\le v(y)$ coordinatewise. For the third, the selected stacks have $v(x)_i=u(y)_i+1$. Every other stack satisfies $v(x)_i\ge u(y)_i$. Hence $C_t(u(y))+k\le C_{t+1}(v(x))$.

The candidate losing set is $m=c$. The inequalities exclude every edge between two such positions. A move from $x$ to an equal-rank board must land at the common rank $m=m(x)$. In particular this can be tested by two scalar inequalities

$$
 C_m(u(y))\ge km,\qquad C_{m+1}(v(y))<k(m+1).
$$

To prove that every unequal-rank position has such a move, we determine all possible selection sizes.

### Three classes of live stacks

At the fixed cut $m$ partition the positive heights as follows. Each loss in the last two columns is caused by taking one token from that stack.

| Class | Height | Loss in $C_m(u)$ | Loss in $C_{m+1}(v)$ |
| --- | --- | --- | --- |
| Gain | Odd and at most $2m+1$ | 0 | 1 |
| Free | At least $2m+2$ | 0 | 0 |
| Cost | Even and at most $2m$ | 1 | 0 |

Denote the class counts by $G,F,E$, and their sum by $p$. Let

$$
 s_0=C_m(u)-km,\qquad b=C_{m+1}(v)-km.
$$

The two capacities are at least $km$, so these differences are nonnegative. Direct summation gives

$$
 b=s_0+F+G,\qquad s_0+F<k.
$$

The strict bound follows from infeasibility of $m+1$ for $u$. In particular $m=c$ exactly when $b<k$.

If a move takes $g,f,e$ stacks from the respective classes, it reaches equal ranks precisely when $e\le s_0$ and $b<k+g$. It follows that the total $a=g+f+e$ must satisfy

$$
 k\le a\le p,\qquad a\le b<a+k. \tag{1}
$$

Conversely, at any size $a$ satisfying (1), choose first from the gain class, then the free class, then the cost class. Concretely take $g=\min(a,G)$, $f=\min(a-g,F)$ and $e=a-g-f$. Then $e\le s_0$ by $a\le b$. The inequality $b<k+g$ follows from (1) if $g=a$, and from $s_0+F<k$ if $g=G$. The lemma `select` realizes the counts on the actual board. This proves both the necessity and the constructive sufficiency in `winning_size`.

For $m<c$ we have $b\ge k$ and $p\ge k$. The value $a=\min(p,b)$ meets (1) because $b\le p+s_0<p+k$. Thus every unequal-rank board has an equal-rank follower. Together with independence, this establishes the kernel condition. `Losing` is defined recursively from the literal moves with the sum as a decreasing measure. `Kernel.correct` proves agreement with any predicate satisfying this condition. Applying it yields

$$
 x\in\mathcal P\quad\Longleftrightarrow\quad m(x)=c(x).
$$

The winning cardinalities in `winning_sizes` now have their game-theoretic meaning. At $k=3$ and seven unit stacks, $b=p=7$, so sizes five through seven win. Playing the smallest legal size can fail even on a board of unit stacks.

## 4. Time to termination

Use the [Smith remoteness convention](https://arxiv.org/abs/2311.02685). A winner minimizes the time to a forced victory. A player facing unavoidable defeat delays as long as possible. The clock is zero at terminals. `Clock` states both optimality inequalities and attainment, and `Clock.unique` proves uniqueness by descent.

The exact answer is

$$
 R(x)=2m(x)+[m(x)<c(x)].
$$

Indeed every winning follower has both ranks equal to $m(x)$, so every winning selection has the same duration. From a losing position of rank $m$, the next board is winning and has lower rank at most $m-1$. If $m>0$, take the first selection of a longest play on $u(x)$ and use the same selection on $x$. These stacks are positive, and the new lower half board dominates the one obtained in the auxiliary play. Thus $m-1$ is attained. For $m=0$ equality of the ranks precludes any legal move. This verifies the recurrence in `clock_correct`.

There is also an exact size test for delaying. For any cut $t$ and number $a$ of stacks, a selection of size $a$ with $m(y)\ge t$ exists precisely when

$$
 t\le m(x),\qquad a\le p,\qquad kt+a\le C_{t+1}(v(x)).
$$

Necessity is the same capacity comparison as before. For sufficiency use the three classes at $t$, spending as little as possible on cost stacks. For a losing board of rank $m>0$, substitute $t=m-1$ and require $a\ge k$. This gives `delay_sizes`.

Finally $2m(x)\le T(x)$ follows by doubling a feasible lower half cut. Clipping $x$ at $T(x)$ cannot damage lower-half feasibility at $m(x)$. The lower rank and the outcome are therefore preserved, proving `prune_remote` and then `playable_clock`.

## 5. Recovering the grid and locating every defect

Assume $x$ is reduced. Write $S=\sum_i x_i=2kq+s$ with $0\le s<2k$, and let $o$ count the odd entries. Here $T(x)=\lfloor S/k\rfloor$, so $q=\lfloor T(x)/2\rfloor$. We have

$$
 m(x)\le q\le c(x).
$$

For the upper bound on $m$ use the doubled lower-half cut. For the lower bound on $c$ use $C_{2q}(x)\le2C_q(v(x))$ and feasibility of $2q$ on $x$. Every reduced height is at most $2q+1$. Consequently no lower height is clipped at $q$ and no upper height is clipped at $q+1$. Equality of the ranks becomes

$$
 kq\le (S-o)/2,\qquad (S+o)/2<k(q+1).
$$

Substitution gives $o\le s$ and $o+s<2k$. Since $s\equiv o\bmod2$, the second inequality is equivalent to $o+s\le2(k-1)$. This proves `grid`. On an arbitrary board, `grid_all` applies this formula after reduction. The concrete example $(1,1,2,4)$ at $k=3$ passes the raw grid but reduces to $(1,1,2,2)$ and is winning in one turn.

The literal rule has no false positives. Exactly the losses on the middle row with $o=0$ or $o\not\equiv n\bmod2$ are omitted. This yields a complete parameter test.

* If $k=1$ the zero board is omitted.
* For $k>1$ and $n=k$, the reduced sum is a multiple of $k$. Indeed, every entry is at most $\lfloor S/k\rfloor$ and there are $k$ entries. Therefore the middle row is impossible.
* When $k$ is even and $n$ is odd, $s=k-1$ forces odd $o$, which automatically meets both extra conditions.
* For $n=k+1+r$ in every other case take $r$ stacks of height $2k$, one stack of height $3k-1$ and $k$ stacks of height $4k$. All are positive. The $k$ tallest already supply the NIRB bound, and $s=k-1$, $o=(k-1)\bmod2$. This is a loss omitted by the printed test.

Thus `accurate_iff` says that, at each fixed width $n\ge k>0$, the literal conjecture holds for all reduced boards exactly when $k>1$ and either $n=k$ or $k$ is even and $n$ is odd.

## 6. Restricting move sizes

A policy assigns a set of allowed cardinalities to each board. It can restrict the sizes but keeps all legal selections at an allowed size. If the policy preserves the losing set on every position of a fixed width, it must retain a winning follower of each originally winning position. Conversely this condition suffices by induction on the total, since no edges have been added between losing positions. Substituting (1) gives `same_iff`, a local test for global preservation.

For a policy independent of the position the answer is particularly rigid. Fix a width $n$ and a size $k\le a\le n$. If $a=k$, take $k$ unit stacks. Otherwise take $k+1$ stacks of height $2k-1$ and $a-k-1$ unit stacks. Pad with zeros to width $n$. In the second case $m=k-1$ and $b=a+k-1$. Both constructions have exactly $a$ positive stacks, and (1) forces the unique winning size $a$. Thus every size is necessary, and keeping all sizes is sufficient. This proves `indispensable` and `static_iff`. A restricted game need not actually change the outcome at the forcing board itself, since some follower may already have changed outcome. The proof uses the assumption of agreement on the whole width.

## 7. Scope and checks

The formal model allows zero heights, retains all coordinates after moves, and uses the convention of normal play. The paper's parameter range includes $n\ge3$ and moves on at least $k$ stacks. The Lean results apply to every positive $k$ on arbitrary finite lists, with $k\le n$ required for the classification of parameter pairs. Claims about the central row concern the literal text on page 23. They do not refute Theorem 8 or settle the separate open problems for sparse move sets.

The quantities `pivot` and `slack` use natural subtraction. `cut_data` proves the exact additive identities before the quantities enter the strategy formulas. Upper and lower cutoffs are expressed by inequalities so that $b-k+1$ is never truncated in an endpoint test. Every claim requiring a positive divisor has $k>0$.

The optional [test script](../scripts/check.py) computes outcomes and durations from all legal moves without invoking the formulas. It compares 10,296 board and threshold pairs of width one through seven and heights zero through five. It separately checks the forced-size constructions through width nine, using the pivot formula for the largest examples. The proofs neither import the script nor rely on a data certificate.

The prior counterexample is credited separately from the complete corrected theorem. The literature check was limited by web indexing and blocked databases. These are technical notes, with no assertion of peer review or global priority.
