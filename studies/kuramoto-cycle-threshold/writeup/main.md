# How large a linear load can a cycle always lock?

## The question

Orient the unit cycle forward and number nodes modulo $n\ge3$. For a real potential $\theta$ let $u_i=\theta_{i+1}-\theta_i$. Write $(Bf)_i=f_{i-1}-f_i$. For a given injection $\omega$ the linear equations are $Bx=\omega$ with $x$ an edge gradient. We seek an edge gradient $u$ with

$$
B\sin u=\omega,\qquad |u_i|\le A(s),\qquad A=\arcsin,\quad 0\le s\le1.
$$

For each $n,s$, determine the largest $r$ for which $\|x\|_\infty\le r$ guarantees such a solution for **every** linear instance. How does this radius approach the one valid for all lengths?

[Dörfler, Chertkov and Bullo](https://motion.me.ucsb.edu/pdf/2011v-dcb-pnas.pdf#page=12) reduce a cycle to a scalar feasibility test in Supporting Information Lemma 4. Theorem 3 and the subsequent discussion distinguish small cycles and give larger counterexamples. [Jafarpour and Bullo](https://arxiv.org/abs/1711.03711) develop synchronization tests via graph projections. The extremal question above is formulated in this study. We give exact finite minima, estimates on the cost of finite length and a single test for all lengths. We make no claim of literature priority.

## Reduction and finite answer

Gradients sum to zero. Conversely the partial sums of a centered vector yield a potential. Equality of two divergences means that their flows differ by a constant, since their difference is unchanged by the cyclic permutation. Thus the centered linear solution is unique. The nonlinear problem reduces to

$$
\sin u_i=x_i+c,\qquad \sum_i u_i=w,\qquad |u_i|\le A(s).
$$

Here $w=0$ corresponds exactly to the node problem by `guarantee_equiv`. In the edge problem $w$ can be any prescribed real number. A prescribed winding $q$ uses $w=2\pi q$. The proofs do not model dynamics or optimize over a choice of windings.

For $0\le r\le s$ the allowed circulation interval $[-s-\min x,s-\max x]$ contains zero. The total turn $\sum A(x_i+c)$ is continuous and strictly increasing on this interval. Its upper endpoint value is

$$
U(x)=\sum_j A(x_j+s-\max_i x_i).
$$

The lower endpoint gives $-U(-x)$. Hence a solution exists exactly between these values and is unique as an edge state. Real node solutions differ only by a constant. For $r>s$, a centered load containing both $r$ and $-r$ already precludes feasibility.

Let $t=s-2r$, $m=n-1$, $v_k=s-r(n-2k)/(m-k)$, and define

$$
S_k=A(s)+kA(t)+(m-k)A(v_k),\qquad
H_n(s,r)=\min_{0\le 2k\le n,\ k\in\mathbb Z} S_k.
$$

Then **the minimum of $U(x)$ over the entire centered box is $H_n(s,r)$**. The box is symmetric, so the robust criterion is $|w|\le H_n(s,r)$ (`robust_iff`).

### Why the extremal reduction is exact

Pin a maximal coordinate of $x$. After shifting by $s-\max x$, this entry is $s$. Each of the remaining $m$ coordinates lies in $[t,s]$ and their sum is at least $ms-nr$. Relax to these box and mass constraints. The change of curvature of $A$ at zero prevents global averaging. Instead minimize the sum of arcsines and, among minimizers, maximize the sum of squares. Compactness gives both selections.

Suppose two entries satisfy $t<a<b$. If $a+b>0$, replacing both by their average strictly reduces the objective. Indeed, with $\alpha=A(a),\beta=A(b)$,

$$
(a+b)/2=\sin((\alpha+\beta)/2)\cos((\beta-\alpha)/2).
$$

The sine factor is positive and the cosine factor is strictly below one. If $a+b\le0$, replace the pair by $t,a+b-t$. This is feasible because $-t\le s$. At fixed nonpositive sum the larger angular separation decreases the cosine factor, forcing the sine of the mean angle to be no larger. The zero-sum case follows by oddness. The sum of squares increases by $2(a-t)(b-t)>0$, contradicting the secondary selection. These are `average_strict`, `spread_weak` and `free_unique`.

All entries above $t$ therefore agree. For $r>0$ the mass bound and upper cap force the number $k$ at $t$ to satisfy $2k\le n$. The common value is at least $v_k$. The zero radius is immediate. Conversely, take one entry $r$, $k$ entries $-r$ and $m-k$ entries $(k-1)r/(m-k)$. They are centered, all lie in the box, and their upper turn is $S_k$. The construction includes possible ties for the maximum.

### The radius and a reversal

Each score is continuous in $r$. From $A(y)-A(x)\ge y-x$ for $-1\le x\le y\le1$ and the mass identity we get

$$
H_n(s,r)-H_n(s,q)\ge n(q-r)\qquad(0\le r\le q\le s).
$$

At zero the margin is $n A(s)$, and at $s$ the $k=1$ score vanishes. For $|w|\le n A(s)$ a unique radius solves $H_n(s,R_n)=|w|$. All and only nonnegative $r\le R_n$ work. For zero turn and $s>0$, at full radius the $k=0$ score is positive and the $2k=n$ score vanishes. For $n\ge5$ the $k=2$ score becomes $(n-3)A(s/(n-3))-A(s)<0$. This recovers the break at five.

The radii need not decrease as $n$ increases. Put $s=1/2$, $r=24839/50000$, and $D=2A(2r-s)-A(s)$. The proof in `Reversal` bounds $\sin D$ strictly between $48705/100000$ and $48715/100000$ by rational comparisons and squaring nonnegative quantities. Double and triple angle formulas on the principal interval then give

$$
2A(s-r/2)<D<3A(s-2r/3).
$$

Thus $S_2$ changes sign from negative to positive between lengths five and six. The other six-node scores are nonnegative by comparison with full radius. This proves $R_5<r\le R_6$ at zero turn.

## All lengths and the price of pinning

Prescribe $w=nd$, with $|d|\le A(s)$. Write

$$
F(p)=pA(t)+(1-p)A\left(s-r\frac{1-2p}{1-p}\right),
\qquad M=\min_{0\le p\le1/2} F(p).
$$

Dropping the pinned-coordinate constraint allows the same replacement argument on all $n$ coordinates, each in $[t,s]$ with sum at least $n(s-r)$. This gives the lower bound in

$$
nM\le H_n(s,r)\le nM+A(s)-A(t).
$$

For the upper bound take $k=\lfloor np\rfloor$ at a minimizing $p$. Cross multiplication gives $v_k\le s-r(1-2p)/(1-p)$. After replacing $v_k$ by this larger value, the excess over $nF(p)$ is at most $A(s)-A(t)$ since $0\le np-k<1$. The additive loss is at most $\pi$ even at the singular endpoint $s=1$.

Consequently $|d|\le M$ is necessary and sufficient for all lengths simultaneously. By compactness the common admissible radii have a maximum $L$. The margin decrease estimate yields

$$
L\le R_n\le L+\pi/n.
$$

Indeed at $R_n$ the relaxed minimum is at least $|d|-\pi/n$. At every length $m$, reducing the radius by $\pi/n$ raises its margin by at least $m\pi/n$, whenever the reduced radius is nonnegative. This proves the upper bound without any monotonicity in length.

### A single test at zero turn

Set $a=A(2r-s)$ and $z=p/(1-p)$. Then $F(p)\ge0$ is equivalent to

$$
\sin(za)\le s-r+rz.
$$

For $a\le r$ the inequality holds throughout $[0,1]$ by the elementary sine bound for nonnegative angles and the sign for negative angles. Otherwise the tangent point $z_*=\arccos(r/a)/a$ lies in $[0,1]$, since $a\cos a\le\sin a=2r-s\le r$. Concavity of sine gives the maximum of $\sin(za)-rz$ there. Thus `all_rings` tests just $z_*$, using zero in the first case.

### The order cannot be improved

Suppose $0<s<1$ and $d=0$. At $R_n$ the minimizing index is nonzero because $S_0$ is positive even at capacity. For any $k\ge1$ in range, direct substitution gives

$$
S_k=A(s)+A(t)+(n-2)F\left(\frac{k-1}{n-2}\right).
$$

At $L$ the last term is nonnegative. The same score at $R_n$ vanishes for the chosen index. On $[-s,s]$ the inverse sine has Lipschitz constant $1/\cos A(s)$, so the mass identity bounds the score difference by $n(R_n-L)/\cos A(s)$. Altogether `optimal_order` gives

$$
0<\cos(A(s))\bigl[A(s)-A(2L-s)\bigr]\le n(R_n-L)\le\pi.
$$

Strict positivity uses $L<s$ from the five-cycle obstruction. This argument gives a rate, leaving the limiting first-order coefficient open for further analysis.

## Verification boundary

Exploratory sampling compared the proposed margin with 57,000 upper turns from centered loads at lengths 3 through 40, five capacities and six relative radii. The search for a reversal used bisection. Neither computation enters the proof. All inequalities, existence claims and quantification over lengths are in Lean, including the exact rational reversal. The [proof map and replay instructions](../README.md) identify every module and the two checkers.
