# Robust periodic Lipschitz quadrature and sharp arithmetic stability

AI-assisted technical notes accompanying the [Lean development](../lean/Main.lean). The model and questions below are formulated here. These notes have not undergone peer review.

## 1. From integration to a design problem

Classical worst-case quadrature asks how to place evaluations and choose coefficients to approximate an integral over a function class. [Bosserhoff, Section 1, pp. 938–939](https://www.jucs.org/jucs_14_6/the_bit_complexity_of/jucs_14_06_0938_0955_bosserhoff.pdf#page=1) gives a formulation for Lipschitz functions with weighted integration on the line. [Ettehad and Foucart, Section 1](https://arxiv.org/pdf/2004.00192#page=1) study optimal recovery with inaccurate observations. We ask what happens to optimal integration and near-optimal designs when some readings can be corrupted by arbitrarily large amounts. Unknown locations of corrupted readings make the uncertainty set a union of sets, generally nonconvex.

Take $n\ge 1$ probes on a circle of circumference one, indexed in cyclic order by $\mathbb Z/n\mathbb Z$. A mesh $g$ gives the gaps to the next probe. Require $g_i\ge 0$ and $\sum_i g_i=1$. Probes may coincide. Each reading counts separately toward the budgets.

The unknown signal has Lipschitz constant at most one and unrestricted additive constant. In [Canopy](../lean/Canopy.lean), `Model` represents it by continuous functions $f_i$ on the real line. On each edge $[0,g_i]$ require the Lipschitz bound and glue $f_i(g_i)=f_{i+1}(0)$. The target `area` is

$$
I(f)=\sum_i \int_0^{g_i} f_i(x)\,dx .
$$

This representation gives the same problem as integration on the metric circle. Restrict a signal to the closed edges and extend constantly outside each edge. Conversely, glue the restrictions using the endpoint constraints. Summing the Lipschitz bounds along a shortest arc gives the circle bound. Edges of length zero force identical endpoint values. This identification is informal. All Lean theorems use the edge representation directly.

Fix nonnegative integers $s,e$ and $\eta\ge 0$. A decoder receives a flagged set $E$ of at most $e$ erasures and a real vector $y$. Values at flags are arbitrary. A signal is consistent if for **some** hidden set $B$ of at most $s$ indices,

$$
|f_i(0)-y_i|\le\eta\qquad(i\notin E\cup B).
$$

These are the only restrictions. Allow any deterministic decoder $A(E,y)$, with a fixed design chosen before observing the data. A guarantee $R$ means $|I(f)-A(E,y)|\le R$ for **every** such $E,y,f$. See `Reads` and `Guarantee` in [Recovery](../lean/Recovery.lean).

Write $d=2s+e$ and $L=d+1$. The minimax values depend on the two budgets through $d$.

1. A finite guarantee exists exactly for $d<n$. In this regime the best possible error on a mesh $g$ is $\eta+M_d(g)/4$, where $M_d$ is a finite maximum of sums of squared spacings defined below. A monotone decoder attains it.
2. The least error over designs is $R_*=\eta+[n+d(d+1)]/(4n^2)$. Equal gaps are necessary and sufficient for optimality if $L<n$. When $L=n$ every design is optimal.
3. For $0<d<n$, the excess error controls every gap deviation linearly exactly when $L$ and $n$ are coprime. The sharp positive and negative coefficients depend on the residue of the inverse of $L$ modulo $n$. In the other case a nonzero direction attains the global quadratic remainder at arbitrarily small scales.

The first two claims are `fixed_minimax` in [Lower](../lean/Lower.lean) and `finite_iff`, `optimal_design`, `optimal_layout` in [Main](../lean/Main.lean). The third combines `arithmetic_transition`, `optimal_coefficients` and `quadratic_law`, stated quantitatively in Sections 5–6.

## 2. A continuous extremizer on a punctured mesh

Delete a proper set $D$ of indices and keep all other probes. For each index $i$ let $r_i$ be the least $k\ge0$ with $i-k\notin D$. Put $a_i=\sum_{j=1}^{r_i}g_{i-j}$ and similarly let $b_i$ be the distance to the first retained probe in the forward direction, counting $i$ itself if retained. These are `age`, `past` and `future` in [Runs](../lean/Runs.lean). Both distances vanish at retained probes. Otherwise $a_i=a_{i-1}+g_{i-1}$ and $b_i=b_{i+1}+g_i$.

The distance to a retained probe, minimized over all retained probes, is the following signal on edge $i$.

$$
F_i(x)=\min(a_i+x,\ b_{i+1}+g_i-x).
$$

The recurrences imply the gluing conditions. Each branch is 1-Lipschitz, and taking their minimum preserves this bound. In particular $F$ is admissible and vanishes at all retained probes.

The loss in [Runs](../lean/Runs.lean) and its maximum in [Recovery](../lean/Recovery.lean) are

$$
\ell_D(g)=\sum_i (g_i^2+2g_i a_i),\qquad
M_d(g)=\max_{|D|\le d}\ell_D(g)\quad(d<n).
$$

Between successive retained probes the terms in $\ell_D$ are successive increments of the square of a running partial sum of gaps. Thus $\ell_D$ adds the **squares of merged gaps**, even if some gaps vanish. There is one merged gap of length one when only one probe survives.

The area identity $4I(F)=\ell_D(g)$ is `roof_area`. To avoid subdividing the cycle into variable-length pieces in the formal proof, [Arc](../lean/Arc.lean) uses $H(a,b)=a^2-(a-b)_+^2$ with $v_+=\max(v,0)$. For $h\ge0$ the primitive of $\min(a+x,b+h-x)$ can be taken as

$$
\frac{(a+x)^2}{2}-\frac{(a+2x-b-h)_+^2}{4}.
$$

Evaluating on both sides of the possible switch gives `tent_eval`. Four times the integral from $0$ to $h$ equals

$$
h^2+2ha+H(a+h,b)-H(a,b+h).
$$

Take $h=g_i,a=a_i,b=b_{i+1}$. Since $H(v,0)=H(0,v)=0$ for $v\ge 0$, the last two terms reduce to $H(a_{i+1},b_{i+1})-H(a_i,b_i)$ even when a distance resets to zero. They sum to zero around the cycle.

We need the bound in one direction only. Suppose $f,h$ are admissible and $f_i(0)-h_i(0)\le c$ off $D$. The difference has Lipschitz constant at most two on each edge. Propagating the bound from the preceding and following retained probes gives $f_i(x)-h_i(x)\le c+2F_i(x)$. Integration proves `compare` in [Envelope](../lean/Envelope.lean),

$$
I(f)-I(h)\le c+\ell_D(g)/2 .
$$

## 3. A stable decoder and indistinguishable signals

Assume $d<n$ and put $R(g)=\eta+M_d(g)/4$. Define $U(E,y)$ as the supremum of $I(h)$ over admissible signals satisfying $h_i(0)\le y_i+\eta$ off $E\cup C$ for some $|C|\le s$. The constant $\min_i y_i+\eta$ is feasible. Comparison with zero gives the finite upper bound $\max_i y_i+\eta+M_d(g)/2$. Use the decoder

$$
A(E,y)=U(E,y)-R(g).
$$

Every true signal $f$ is feasible in this one-sided problem. For any candidate $h$ in the supremum, $h_i(0)-f_i(0)\le2\eta$ off $D=E\cup B\cup C$, where $B$ witnesses consistency of $f$. Since $|D|\le d$, comparison yields $I(h)-I(f)\le2R(g)$. Hence $I(f)\le U(E,y)\le I(f)+2R(g)$, proving `recover_upper`.

The one-sided relaxation also gives control on data that cannot arise from any admissible signal. If $y_i\le z_i+c$ off $E$, subtracting $c$ from each candidate shows

$$
A(E,y)\le A(E,z)+c .
$$

By `directed` this holds for every real $c$. Applying it in both directions gives translation equivariance and Lipschitz constant one for the maximum norm on visible entries. Taking $c=0$ gives monotonicity and independence of the arbitrary entries at erasures.

For the converse, partition any set $D$ of size at most $2s+e$ into $E,B,C$ with the corresponding budgets $e,s,s$ by filling them in order. Suppose $f_i(0)=\eta$ off $D$. Report $0$ there, $-f_i(0)$ on $B$ and $f_i(0)$ on $C$. Flag $E$. The same data fit $f$ with hidden corruptions on $B$ and $-f$ with corruptions on $C$. Consequently every guarantee must satisfy $R\ge I(f)$ by `twins`.

Choosing $D$ maximizing the loss and $f=\eta+F$ proves the lower bound $R(g)$. If $d\ge n$ instead, take $D$ to be all indices. Every constant signal is eligible for the construction, so the error is unbounded. This explains why each hidden corruption costs two deletions in the minimax problem.

When $s>0$ even a rule affine only on the slice $E=\varnothing$ cannot have a finite guarantee. Under the zero signal, varying one arbitrary report forces its coefficient to vanish. Doing this for every index leaves a constant rule, which fails on constant signals of unbounded size. See `no_affine`.

## 4. The active deletion sets and global stability

Let $\bar g_i=1/n$, $Q=[n+d(d+1)]/n^2$, and $\Delta(g)=M_d(g)-Q$. The grid satisfies

$$
\ell_D(\bar g)=\frac{n+2\sum_i r_i}{n^2}.
$$

A run of $m$ consecutive deletions contributes $1+\dots+m$ to the sum of the ages. Combining runs of positive lengths strictly increases the total. Thus $2\sum_i r_i\le d(d+1)$, with equality for $d>0$ precisely for sets

$$
D_i=\{i+1,\dots,i+d\}.
$$

For a formal proof that handles wraparound, [Counting](../lean/Counting.lean) uses subsets $U\subseteq D$ closed under taking predecessors still in $D$. Remove an element of largest age. The subset stays closed because the age increases strictly across a predecessor step toward a deleted successor. Induction gives $r_i\le |U|$ for $i\in U$ and $2\sum_{i\in U} r_i\le |U|(|U|+1)$. Equality for nonempty $U$ forces a largest age of $|U|$. Apply this to $D$ and use `back_block` in [Windows](../lean/Windows.lean).

For $x=g-\bar g$ let $W_i(x)=\sum_{j=0}^{L-1} x_{i+j}$, $\mathcal E(x)=\sum_i x_i^2$ and $P=2d/n$. Deleting $D_i$ replaces the first $L$ gaps starting at $i$ by their sum. By `burst_loss` and `burst_center`,

$$
\begin{aligned}
\ell_{D_i}(g)
&=\mathcal E(g)-W_i(g^2)+W_i(g)^2\\
&=Q+P W_i(x)+J_i(x),\\
J_i(x)&=\mathcal E(x)-W_i(x^2)+W_i(x)^2\ge0 .
\end{aligned}
$$

Here squares of vectors are componentwise. The nonnegativity uses $L\le n$, so each window counts a given gap at most once. In particular $P W_i(x)\le\Delta(g)$. Summing the full inequalities over $i$ cancels the linear terms and gives the global bound `stability` in [Stability](../lean/Stability.lean),

$$
n\Delta(g)\ \ge\ (n-L)\mathcal E(x)+\sum_i W_i(x)^2 .
$$

This proves the minimum $M_d(\bar g)=Q$ and uniqueness for $L<n$. In the finite regime $\Delta=4(R(g)-R_*)$. When $L=n$, removing all but one probe gives loss one on any mesh. Every proper deletion set is contained in such a set, and the loss is monotone by comparison of the two distance signals (`loss_mono` in [Saturation](../lean/Saturation.lean)). Hence every layout achieves the same value. At the other endpoint $d=0$ one has exactly $\Delta=\mathcal E(x)$.

Using the consecutive sets as lower bounds matters. They need not maximize loss on an arbitrary mesh. For instance at $n=6$, $d=2$ and $g=(1,1,0,1,1,0)/4$, every consecutive set of two deletions gives $6/16$. Removing indices $1,4$ gives $8/16$ with indices starting at zero.

## 5. Local law and the quadratic directions

Fix $0<d<n$ and a centered direction $x$ with $\sum_i x_i=0$. Consider $g(t)=\bar g+t x$, which is a mesh for sufficiently small $|t|$. Select an index $i$ maximizing $P W_i(x)$ and, among ties, maximizing $J_i(x)$. Then `ray_law` in [LocalLaw](../lean/LocalLaw.lean) gives the **exact** local formula

$$
\Delta(g(t))=t P W_i(x)+t^2 J_i(x)\qquad(0\le t\ \text{sufficiently small}).
$$

Indeed, all masks except the consecutive $D_j$ have strict slack at the grid. Each mask has a continuous loss in $t$ and there are only finitely many, so they stay below the selected mask on a common neighborhood. The comparison of two consecutive masks reduces after removing a factor $t$ to comparing affine functions by their intercept and then their slope. This proves the formula including tied leading coefficients.

The largest linear term vanishes exactly when all the window sums vanish, since they sum to zero. The sliding identity

$$
W_{i+1}(x)-W_i(x)=x_{i+L}-x_i
$$

identifies this condition with $x_{i+L}=x_i$ for every $i$. Indeed, periodicity makes the window sums constant and centering makes that constant zero. The squares then satisfy the same periodicity and $W_i(x^2)=L\mathcal E(x)/n$. In these directions,

$$
n\Delta(g(t))=(n-L)t^2\mathcal E(x).
$$

See `slope_kernel` and `quadratic_law` in [Resonance](../lean/Resonance.lean).

Let $h=\gcd(n,L)$. If $h>1$ the centered vector $x_i=\mathbf 1_{h\mid i}-\mathbf 1_{h\mid(i+1)}$ is such a direction and $x_0=1$. Thus the coefficient $n-L$ of the energy in the global bound is sharp, even on arbitrarily small nonconstant perturbations. Since the deviation at zero is $t$, for each fixed $K$ the inequality $g_0-1/n\le K\Delta(g)$ fails at some mesh (`failure_of_linear`). This includes the constant-cost regime $L=n$.

## 6. The inverse window operator and the sharp constants

Now assume $h=1$. Let $0<u<n$ satisfy $uL\equiv1\pmod n$. On cyclic sequences define the stride sum

$$
(Sy)_i=\sum_{j=0}^{u-1} y_{i+jL}.
$$

Cancellation gives $(Sy)_{i+L}-(Sy)_i=y_{i+1}-y_i$. Applying the sliding identity to $Sy$ shows that $WSy-y$ is constant. For centered $y$ this constant is zero. Since the two sums commute, $SWx=x$ on the centered subspace as well (`window_stride` and `stride_window` in [Inversion](../lean/Inversion.lean)).

Apply this to $y=P W(g-\bar g)$. Every entry is at most $\Delta(g)$ and their total is zero. Each stride sums $u$ distinct entries, so it is at most $u\Delta(g)$. Negating the complementary sum gives the other side. The result is

$$
-(n-u)\Delta(g)\ \le\ P(g_i-1/n)\ \le\ u\Delta(g).
$$

The proof of necessity in [Sharpness](../lean/Sharpness.lean) uses a single direction for both constants. Set $y_j=1-n\mathbf 1_{j=1}$ and $x=Sy$. Then $Wx=y$ and $\sum_i x_i=0$. The stride starting at zero misses the exceptional entry since $u$ is the first nonnegative solution to $jL\equiv1\pmod n$. The stride starting at one contains it once. Thus $x_0=u$ and $x_1=u-n$.

The local formula gives $\Delta(\bar g+t x)=t P+t^2 J_i(x)$ for a fixed leading index $i$. Dividing the scaled deviations at zero and one by this excess yields limits $u$ and $u-n$ as $t\downarrow0$. Lean uses the corresponding strict inequalities at small positive $t$ (`slope_scale`). More precisely `optimal_coefficients` proves for arbitrary real $A,B$ that the bounds $-B\Delta(g)\le P(g_i-1/n)\le A\Delta(g)$ hold on every mesh at every index if and only if $B\ge n-u$ and $A\ge u$.

## 7. Examples, verification and scope

Take $s=1,e=0$, so $L=3$.

* For five probes $R_*=\eta+11/100$ and $u=2$. The direction $(2,-3,2,-3,2)$ has window sums $(1,-4,1,1,1)$ and residual $14$ at the four leading windows. Thus $\Delta(\bar g+t x)=4t/5+14t^2$ locally on the positive side.
* For six probes $R_*=\eta+1/12$. The direction $(1,-1,0,1,-1,0)$ has zero window sums and squared norm four. The excess is $2t^2$ for small positive $t$.

The Lean specializations `five_sites` and `six_sites` check the five-site optimum at $\eta=0$ and inverse, and existence of a six-site nonconstant equality mesh. The numerical directions above follow by substitution in the general laws. The independent [integer checks](../scripts/check_designs.py) directly merge gaps and enumerate the deletion sets, including these perturbations at three scales.

The [audit](../lean/Audit.lean) gives the precise formal statements and dependencies. The [reproduction instructions](../README.md#reproduce) cover replay and independent tests. All minimax assertions concern deterministic rules and fixed probes. The existence proof uses suprema of sets of possible integrals. We make no complexity claim for evaluating the decoder. Adaptive sampling on an interval, as in [Baran, Demaine and Katz](https://erikdemaine.org/papers/Integration_Algorithmica/), poses a separate question. The literature check did not establish priority for the model or conclusions here.
