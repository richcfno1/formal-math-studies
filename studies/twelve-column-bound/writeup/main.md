# Column distances and a twelve-column entropy estimate

## 1. The formalized estimate

Take a finite binary table $X$ with a probability vector $v$ on its rows and a probability vector $w$ on its columns. Neither law has to be uniform. For a random row write $s_X=\sum_i w_i X_i$, $p=\mathbb E s_X$, $W=\mathbb E s_X^2$, and $\mu=p-W$. Define

$$
 d_{ij}=\tfrac12\Pr(X_i\ne X_j),\qquad T=d_{ij}
$$

for two independent draws $i,j$ from $w$, including repetitions. Let $D$ be any nonnegative upper bound on all the $d_{ij}$. When only active columns are relevant, take the table restricted to the support of $w$. The theorem `column_bound` in [Main.lean](../lean/Main.lean) is

$$
 \boxed{\mathbb E T^2\le D\mu-(D-1/3)_+(\mu-D/2)_+.} \tag{1}
$$

Here $x_+=\max(0,x)$. For a fixed row the average half-disagreement is $s_X(1-s_X)$, which gives $\mathbb E T=\mu$. Three bits have at most two unequal pairs, hence $d_{ij}+d_{ik}+d_{jk}\le1$. Connect two indices when $d_{ij}>1/3$. This graph has no triangles. Denote its adjacency indicator by $e_{ij}$, put $u_i=\sum_jw_j e_{ij}$ and $r=\sum_i w_i u_i$. For adjacent $i,j$ we have $u_i+u_j\le1$. Summing with coefficients $w_iw_j e_{ij}$ gives $2r^2\le2\sum_iw_i u_i^2\le r$. Thus $r\le1/2$. This is the triangle-free case of the [Motzkin–Straus bound](https://doi.org/10.4153/CJM-1965-053-6), proved directly in `pair_far`. On $T\le1/3$, $T(D-T)\ge T(D-1/3)_+$. The contribution to $\mathbb E T$ from this event is at least $(\mu-D/2)_+$. This proves (1).

For a distance node $d$ with $|D-d|\le\delta$, and bounds $p\ge p_-$ and $W\le W_+$, `box_bound` proves that the following amount can be subtracted from $D\mu$ throughout that interval,

$$
 (d-\delta-1/3)_+\,(p_- - W_+ -(d+\delta)/2)_+. \tag{2}
$$

The five rows $1100,1010,1001,0110,0101$ with equal row and column probabilities give $D=2/5,\ \mu=1/4,\ \mathbb E T^2=17/200$ and a strict correction $1/300$. These values are checked in `sample_values`. The example witnesses a strict improvement for binary tables without imposing union closure.

The other formal results are `light_subset` and `triples_needed`, used in the [independent-column argument](proof-guide.md), and `five_charge`, used in Section 6 below. Their precise hypotheses appear in [Tail.lean](../lean/Tail.lean) and in the [audit](../verification/audit.txt).

## 2. Supplementary application and assumptions

**The rest of this note is a computer-assisted mathematical argument outside the Lean verification.** Subject to the inputs below, it excludes a counterexample to Frankl's conjecture having at most 576 distinct rows. Equivalently the resulting size lower bound is 577. No assertion for all sizes follows.

The starting point is Christopher D. Long, [*A computer-assisted lower bound of 521 sets for a counterexample to Frankl's conjecture*](https://hexagonmath.org/pdf/2612.01184v8), Theorem 1 and Sections 2–7, together with his [finite521 package](https://github.com/long-mathematics/frankl-union-closed-sets/tree/18258f3fbf294ec1a6cb84071dc7559620c16998/research/finite521). We take as inputs that bound, the structural and analytic inequalities specified below, the continuous comparison certificates, and the validity of the interval primitives in Section 7 of that source. In particular the reduction to at least 15 columns assumes the fourteen-point theorem cited there (Koňařík, [thesis](https://hdl.handle.net/11025/57294), Theorem 2.7.1). Replaying the finite521 calculation does not recheck the separate fourteen-point argument. See the [instructions](../README.md) for the exact division of work.

A counterexample is a finite family of distinct sets on its nonempty union, closed under pairwise unions, with each degree strictly less than half the number $m$ of rows. The empty row counts when present. If $m\le576$, minimize $m$ first and then the size $n$ of the union. Long's Section 2 reduction works with this upper bound. In particular duplicates among columns can be merged, deleting a minimal row would preserve strict failure at even $m$, and a minimal row can be replaced by the empty row if necessary. We may assume an empty row, an odd $m=2n_0+1$ with $521\le m\le575$, and $15\le n\le n_0$. The union of all rows missing $i$ is its mark $M_i$. These are distinct nonempty proper rows. In every direction $i$ at least five pairs $A,A+i$ occur, including the pair with lower endpoint $M_i$, by Long's Lemma 3. We also use the five-pair shape in Lemma 4. These two lemmas use minimality, not the old size ceiling.

Use Long's Section 3 weights $w_i\ge0$ of sum one supported on inclusion-maximal incidence columns. Put

$$
 s_A=\sum_{i\in A}w_i,\quad F(s)=\exp(-1.78s-3.27s^2),\quad
 h=\tfrac1m\sum_A F(s_A),\quad \nu(A)=F(s_A)/(mh).
$$

Let $X,Y$ be independent rows with law $\nu$ and $Z=X\cup Y$. In the notation of Section 1 each column has $\nu$-frequency at most $p<1/2$, with equality on the support of $w$. Set $q=1-p,\ \phi=(1+\sqrt5)/2,\ \lambda=\phi q$. The entropy inequalities of Long's Section 3 give, in natural units,

$$
 \log m\ge H(Z)\ge\lambda H(X),\qquad H(X)=\log(mh)+1.78p+3.27W .
$$

**Keeping the original dimension range.** In fact $n\le259$ even with $m\le599$. Otherwise $260\le n\le299$. The marks have scores $1-w_i$, and the top has score one. All other scores sum to at most $n_0-n$ by the degree bound. On $[0,1]$ one has $1-3s\le F(s)\le1-s+.03$. For the lower bound use $e^{-x}\ge1-x$ up to $s=1/3$. For the upper bound use the chord of $e^{-1.78s}$ on $[0,.5]$ and the bounds $F(.5)<.2,\ F(.8)<.03$ on the next two intervals. Hence

$$
 mh\ge m-n-1-3(n_0-n)=(4n+1-m)/2\ge221,
 \qquad mhp\le n_0-n+1+.03n+F(1)<51 .
$$

Thus $h>.36,\ p<.24$ and $\lambda H(X)>1.618\cdot.76\log(521\cdot.36)>\log599$. This proves the required range. Also $h\ge\exp(-(1.78+3.27)/2)>.07$ by Jensen applied to the exponential, the degree bound and $s^2\le s$. We have $p^2\le W\le p$. These facts justify reuse of the initial box, skipped leaves and allowance for at most 244 marks beyond the first 15.

## 3. What each parameter box needs

Write $G=H(Z)-\lambda H(X)$ and $G_I=H(Z_I)-\lambda H(X_I)$ for a list $I$ of up to three active columns, allowing repeats. For a reveal order beginning with $I$ all subsequent gains $\Delta=b'-\lambda b$ are nonnegative, where $b,b'$ are the conditional entropies of the input and output bit given their respective histories. Thus $G\ge G_I\ge0$.

Use the price functions $P,J$, $Y_0=\exp P$, the nonnegative coefficient $B$, and the slack $D_J$ of Long's equations (8)–(10). Write $D(a,u)=a\log(a/u)-a+u$, with $0\log0=0$, and

$$
 R=\sum_A D(\Pr(Z=A),Y_0(s_A)/m),\qquad R_*=R-\text{the empty-row term}.
$$

In Long's master inequality (10) the only term to change is $G+R+D_J-B\mathbb E T^2$. The upstream routine `check.cell` bounds left minus right from below after substituting a common upper bound $\Gamma$ on the required $G_I$ for $G+R+D_J$. If this difference is positive, take $\Gamma=G+R+D_J$ and finish. Otherwise let $\eta_0$ be the requested shortfall including the extra unit $10^{-16}$. For a size interval $[a,M]$ and box endpoints denoted by subscripts, set

$$
 C_\emptyset=\max_{t=0,.1,\ldots,3}
 \left[(1-e^{-t})Y_0(0)-\frac{t}{a h_-^2}\right],\qquad N_*=M\eta_0-C_\emptyset .
$$

Use a downward-rounded value of $C_\emptyset$ in $N_*$. This bounds $m(R-R_*)$ from below by the supporting line of $D$ at ratio $e^{-t}$, since $m\Pr(Z=\emptyset)=1/(mh^2)$. If $N_*\le0$, the empty row suffices. Otherwise it suffices to show for each required prefix

$$
 m(G-G_I+R_*+D_J)\ge N_* . \tag{3}
$$

Indeed then $\Gamma=G+R_*+D_J-N_*/m\ge G_I$, and the amount recovered above $\Gamma$ is at least $\eta_0$.

**Required lists.** In every mode we include a pair at maximum active distance $D$, possibly a repeated column. This ensures $\Gamma\ge0$. Mode 0 needs only this sign. Mode 1 also uses the gain of that pair. In the second size interval only, mode 1 adds $B$ times (2) at every distance node, with $\delta=.001$. Both neighboring nodes give valid lower bounds on the same correction across their entire cell. The wider interval ending at $.230$ has zero corrections at its endpoints. The original interpolation and error estimates thus still apply.

In modes numbered at least 2 use Long's Section 5 comparison at its parameter $C$. In addition to the maximum pair it suffices to include pairs and triples having some distance above $C$. In Section 5.1 any two distinct indices of the reduced maximizing support have distance above $C$, and singleton support only needs the sign. In Section 5.2 a triple with all distances at most $C$ gives zero on the left of (15) at $x=0$, including the Gram correction. By monotonicity its inequality holds at $x_*=(\Gamma+a(p))/B\ge0$. The other triples are covered by $\Gamma\ge G_I$ and the tabulated inequalities. The coefficient adjustment for extended intervals is unchanged.

For these modes set $c=\min(C,(p_- - W_+)_+)$. Every list we use has a pair at distance at least $c$ since $D\ge\mu$. If $0<c<p_-$, a lower bound for $H(X_I)$ is

$$
 L_I=\min_{P\in\{p_-,p_+\}}\min\{H(c,c,P-c,1-P-c),H(P,P,0,1-2P)\}.
$$

The pair law is $(d,d,p-d,1-p-d)$, $c\le d\le p$, so apply concavity first in $d$ and then in $p$ along the two endpoint laws. In other cases including modes 0 and 1 take $L_I=H_2(p_-)$ for binary entropy $H_2$. In every case the unused input entropy is at most

$$
 H_*=\log(Mh_+)+1.78p_++3.27W_+-L_I. \tag{4}
$$

## 4. Estimates for one bit

Write $A$ for the conditional probability of absence given input history, $d=\Pr(A=1)$, $q_i=\mathbb E A\ge q$, $v=q_i-d$ and $Q=1-p_+$. Write $a_0(t)=H_2(t)/t$. For $b>0$ we have $v>0$. The size-biased argument in Long's Lemma 8 gives

$$
 b'\ge 2db+v^2a_0(t^2),\qquad a_0(t)=b/v .
$$

Indeed condition on both input histories. The terms with one forced absence give $2db$. On $A<1$ reweight by $A/v$. The average of $a_0(A)$ is $b/v$. For $0<c\le1$, $a_0(ct)$ is convex as a function of $a_0(t)$, so two Jensen steps give the claim. The following bounds proportional to $b$ hold also at $b=0$.

In addition to the golden ratio inequality used by Long we check

$$
 \frac{a_0(t^2)}{a_0(t)}
 \ge\phi+\max\{0,\ .2-1.1a_0(t),\ .06[1.07-a_0(t)]_+^2,\ .154-.4a_0(t)\}. \tag{5}
$$

Because $a_0$ decreases, the corrections need checking only from $.90,.62,.80$ respectively. For $t\ge1-2^{-14}$, write $L_0=-\log(1-t)>9$. Using $1-x\le-\log x\le(1-x)/x$ for the entropy terms gives

$$
 \frac{H_2(t^2)}{tH_2(t)}
 \ge \frac{1+t}{t}\frac{L_0-\log2+t^2}{L_0+1}
 > 2(1-.696/10)>\phi+.2.
$$

On every remaining interval $[l,u]$ compare $a_0(u^2)/a_0(l)$ with the right side for the relevant branch at $u$, bisecting until successful. The three checks visit 4,299, 40,887 and 3,489 intervals in `scalars`. They use scale $10^{18}$ and outward rounding of $u^2$ and the entropy bounds.

Since $2-\phi>.3819$, dropping $\phi(q_i-q)b\ge0$ gives

$$
\begin{aligned}
 \Delta &\ge b[.381d+.2(Q-d)-1.1b],\\
 \Delta &\ge b[.3819d+.154(Q-d)-.4b],\\
 \Delta &\ge b\left[.3819d_0+.06\frac{[1.07(Q-d_0)-b]_+^2}{Q-d_0}\right]
 \qquad(0\le d_0\le d,\ d_0<Q).
\end{aligned} \tag{6}
$$

In the last estimate first use $q_i,d$. The derivative in $v$ of $.06[1.07v-b]_+^2/v$ lies between zero and $.06(1.07)^2<.3819$. Thus lowering $d$ to $d_0$ and then $q_i$ to $Q$ is valid.

## 5. Reading an independent set last

Choose twelve columns outside $I$, possible since $n\ge15$. Choose an independent set $U$ of six among the lightest ten by the [local argument](proof-guide.md). In the shorter test two specified leaves instead use five from the lightest eight. Read $I$ first, then all other columns outside $U$, then $U$. The all-zero history when reading a bit of $U$ forces its absence, since no nonempty row is supported in $U$. Thus $d\ge1/(mh_+)$ there.

Build the end of the order backwards. Choose any unused bit of $U$ whose input entropy given all other bits outside the current suffix is at most $\theta$. Prepend it to that suffix and repeat. Place the remaining bits of $U$ immediately before the suffix in any order. Their conditional entropies exceed $\theta$ since even conditioning on all other unscheduled bits gave more than $\theta$. The $j$-th reverse choice has actual conditional entropy $b\le\theta$. The $j-1$ already chosen bits have joint entropy $B_{\rm prev}\le(j-1)\theta$ conditional on every bit outside their suffix, by the chain rule.

Suppose any two positive-mass rows differing only within the $j$ choices have smaller-to-larger mass ratio at least $\rho$. Put

$$
 f(t)=(1+t)\log(1+t)-t\log t,\qquad F_\rho=f(\rho),\qquad
 \gamma_\rho=\frac{f(\rho)-f(\rho/2)}{\log2}.
$$

Then

$$
 d\ge Q-\frac{b+\gamma_\rho B_{\rm prev}}{F_\rho}. \tag{7}
$$

Indeed in a history group with both values let $z,t$ be total masses for absence and presence and $x,H_0$ the largest atom and entropy of the normalized absent rows. Then $t/z\ge\rho x$, and the contributions to $b,B_{\rm prev}$ are $zf(t/z)$ and at least $zH_0$. For $x\le1/2$ the function $v\mapsto f(\rho e^{-v})$ is convex by differentiation. Extrapolate its secant on $[0,\log2]$ and use $H_0\ge-\log x$. For $x\ge1/2$, concavity of $f$ and $H_0\ge H_2(x)\ge2(1-x)\log2$ suffice. Both cases give $f(\rho)-f(\rho x)\le\gamma_\rho H_0$. Sum over groups, observing that the absence mass in the mixed groups is $q_i-d$.

A score difference at most $t$ gives a mass ratio at least $\exp(-8.32t+3.27t^2)$ by comparing scores $1-t,1$. We use lower bounds on $\rho$ and $F_\rho$, and upper bounds on $\gamma_\rho$ evaluated at the chosen $\rho$.

## 6. Charging very small entropies together

In both calculations some columns with very small $b_i$ have proved slopes $\Delta_i\ge D_i b_i$. Keep only those with nonnegative $\alpha_i=.9D_i-.1\phi(1-p_-)$ and call their set $J_*$. A negative coefficient permits dropping a bit's gain by nonnegativity. Combine nine tenths of the slope inequality with one tenth of the identity for $\Delta_i$. Condition input bits on all other bits and output bits additionally on everything outside $J_*$ to get

$$
 \sum_{i\in J_*}\Delta_i\ge
 \sum_{i\in J_*}\alpha_i H(X_i\mid X_{-i})+.1H(Z_{J_*}\mid Z_{-J_*}). \tag{8}
$$

The output chain rule works even if these positions are nonconsecutive.

In each direction $i\in J_*$ select all five edges if there are five, otherwise any six including the marked edge. None touches the empty row. Write

$$
 \mathcal H(a,b)=(a+b)\log(a+b)-a\log a-b\log b,\qquad
 g(a,b)=a+b-\|(a,b)\|_{10/9}.
$$

In units multiplied by $m$, every selected edge of lower score $s$ and width $w=w_i$ contributes at least $\alpha_i\mathcal H(F(s),F(s+w))/h_+$ to the input term. We next obtain an additive lower bound for the output term combined with $mR_*$.

**Minimizing over output masses.** Group by the bits outside $J_*$. Delete the empty row, which can only lower the homogeneous conditional entropy. In a group let $y$ be the vector of reference values $Y_0$ and $a$ the actual output vector scaled by $m$. With $A=\sum a$, the expression to minimize is

$$
 .1\left(A\log A-\sum a_j\log a_j\right)+\sum_j D(a_j,y_j).
$$

At fixed $A>0$ the optimum has $a_j$ proportional to $y_j^{10/9}$ by relative entropy nonnegativity. Minimizing over $A$ gives $\|y\|_1-\|y\|_{10/9}$, also a lower bound at zero. Fill missing rows with zeros.

**Folding directions.** In each group successively replace each pair along a direction by its $10/9$ norm. The total loss of mass equals the norm difference above. For a given direction group selected edges by the remaining unprocessed coordinates. If their sides in one group are $(a_j),(b_j)$, the corresponding drop is at least

$$
 g(\|a\|_{10/9},\|b\|_{10/9})\ge\left(\sum_j g(a_j,b_j)^{10/9}\right)^{9/10}.
$$

Indeed $g$ is increasing, homogeneous and superadditive by the norm triangle inequality. For any nonnegative $\lambda$ with $\|\lambda\|_{10}=1$, Hölder and superadditivity lower bound the left side by $\sum_j\lambda_jg(a_j,b_j)$. Take the supremum.

For one direction normalize all selected edge values $g$ to a probability vector $P$ and let $E$ be the sampled edge, identified by all its other bits. Ignore directions of zero total value. Jensen gives $\|u\|_{10/9}\ge\exp(-H(u)/10)$ for a probability vector $u$. Applying this per group and then Jensen across groups shows the fraction retained is at least $\exp(-H(E\mid E_R)/10)$ with $R$ the other unprocessed bits including the outside pattern. In a uniform random order the earlier and later subsets inside $J_*$ have symmetric laws. Their joint projections, each including the outside pattern, determine $E$. Subadditivity gives $\mathbb E H(E\mid E_R)\le H(E)/2$. Thus after averaging over orders the direction earns at least $e^{-H(P)/20}$ times its original sum. The same order is used for all directions. Linearity of expectation allows adding the bounds and using $R_*$ just once.

**Two discounts.** For the shorter calculation $H(P)\le\log6$ yields a factor at least $.965\cdot.94$. For the twelve-column calculation pad to six entries with zeros, place the mark first and use reference probabilities $(1/2,1/10,\ldots,1/10)$. With mark probability $P_M$ the cross entropy is $P_M\log2+(1-P_M)\log10$. Using this upper bound on entropy in the tangent of $e^{-t}$ at $.082$ gives a lower factor

$$
 .965\,[.999P_M+.923(1-P_M)] .
$$

It suffices to check the tangent at the two endpoint probabilities, as in `constants`. Hence each edge adds $.965\beta\,g(Y_0(s),Y_0(s+w))$ with $\beta=.999$ for the mark and $.923$ for ordinary edges in the longer test.

**Price slack and five edges.** Let $k$ be the number of directions budgeted, either five, six or twelve. Add $c_2+r_{\rm price} w-J(1-w)$ to the marked edge and $(c_0-J(s))/k$ to each ordinary edge from $mD_J$ (Long, (8)–(9)). An ordinary lower endpoint cannot be another mark $M_j$ because adding $i$ would give a larger row missing $j$. Each ordinary lower endpoint is used at most once in any direction. This accounts for simultaneous use of all these terms.

For a width interval $[l,u]$ let $E$ denote the total ordinary edge gain, with $e$ a uniform lower bound. If there are five edges in all, the four ordinary bases satisfy $L\subsetneq N\subsetneq B,C$ and $B\cup C=M_i$ by Long's Lemma 4. Thus

$$
 s_B+s_C-\tfrac12(s_L+s_N)\ge1-w.
$$

In the longer test bound $2E+.7s$ and $E-.7s$ below by $P_+,P_-$ respectively. The first bound for $L,N$ and the second for $B,C$ give at least $P_++2P_-+.7(1-u)$ in total. This is `five_charge`. The shorter test instead bounds $E+s/2$ and $E-s/2$ below by $P_+,P_-$. Use the former on $L$, the flat bound on $N$, and the latter on $B,C$ for $P_++e+2P_-+(1-u)/2$. Denote the appropriate bound by $A$. With six or more edges five ordinary edges are available, so add $\min(5e,\max(4e,A))$ to the marked gain. Denote the minimum of the result over width cells needed to cover a desired range $J$ by $\mathcal E(D_i,J)$, using zero when $\alpha_i<0$. At grid boundaries either incident cell containing the true width suffices.

## 7. Two ways of paying the shortfall

### Shorter test

Use $k=|U|$ and a target $g_*=\eta/k$ per column, where $\eta$ is $N_*/M$ rounded up. The script rounds $g_*$ up too. For $b\ge.075$ check the third bound in (6) with $d_0=1/(Mh_+)$ rounded down. A mesh of $.0001$ uses the lower endpoint for the outside $b$ and the upper endpoint inside the positive part, followed by the increasing linear bound once the positive part vanishes. For the middle interval choose $\theta$ in positive thousandths up to $.075$ so that $b(.2Q-1.1b)$ reaches $g_*$ at both ends of $[\theta,.075]$. Concavity then covers this interval.

For the reverse choices use $s_U\le6/7<.858$, so $\rho=.00875$ is valid, $F_\rho>.05$ and $\gamma_\rho<.033$. Equations (6)–(7) yield $\Delta\ge bD(b)$, where

$$
 D(b)=.381Q-.181\frac{b+.033\cdot5\theta}{.05}-1.1b.
$$

Choose a positive multiple $x$ of $.0001$ with $x\le\theta$ so the concave quadratic $bD(b)$ reaches $g_*$ at both ends of $[x,\theta]$. For smaller $b$ take slope $D(x)$ and use Section 6 with $J=[0,1/2]$ for six directions or $[0,1/5]$ for five. Require $k\mathcal E(D(x),J)\ge M\eta$. Every ordinary entropy step therefore pays $m\eta/k$, and the very small ones together pay at least their number times $M\eta/k$. This proves (3). If a check fails, the longer test is available in the second interval.

### Twelve-column test

Here $|U|=6$. Write $V_2$ for the two heaviest columns of the twelve, $z$ for their smaller weight and $V_4$ for the remaining four outside $U$. For $z\in[z_0,z_1]$ put

$$
 t_j=\min(jz_1,1-2z_0,j/(j+2)),\qquad J_0=[0,t_1],\qquad J_1=[z_0,1].
$$

Every $j$-subset of the ten lighter columns has score at most $t_j$ by `light_subset`. For each column we budget $m\Delta+\tau b$ with $\tau\ge0$. Since all twelve occur after $I$, subtracting $\tau H_*$ once is enough by (4).

For $b\ge.075$ set $\xi=1/h_+$ on $U$, zero outside, and $v=Q-\xi/a$. Using $d_0=\xi/m$ in (6) and monotonicity in $Q-d_0$ gives

$$
 m\Delta+\tau b\ge b\left[.3819\xi+\tau+.06a\frac{[1.07v-b]_+^2}{v}\right].
$$

Let $A(\xi,\tau)$ denote the lower bound from the same mesh procedure as above with width $.001$, rounding $v$ down. For $b\in[y,.075]$ use $T(y)$, the smaller endpoint value of $ab(.2Q-1.1b)$, by (6) and nonnegativity. Take $\theta=.032,\ x=.0125,\ x_0=.010$. The $6-r$ columns of $U$ left after $r$ reverse choices each supply $L(\tau)=\min(T(\theta),A(1/h_+,\tau))$.

For reverse choice $j$ take $\rho_j$ from Section 5 with score bound $t_j$. Put $F_j=F_{\rho_j},\ \gamma_j=\gamma_{\rho_j}$. By the second bound of (6) and (7),

$$
 \Delta\ge bD_j(b),\qquad
 D_j(b)=.3819Q-.2279\frac{b+\gamma_j(j-1)\theta}{F_j}-.4b .
$$

On $[x,\theta]$ use concavity and otherwise the slope $D_j(x)$ in Section 6. Outside $U$, use $O(\tau)=\min(T(x_0),A(0,\tau))$ for $b\ge x_0$ and the slope $D_0=.2Q-1.1x_0$ for smaller entropy. Let $C_1$ bound just the mark slack from below for width in $J_1$, with $C_1\ge0$. The contributions can now be taken as

$$
\begin{aligned}
 B_j&=\max\{0,\min(a\theta D_j(\theta),axD_j(x),\mathcal E(D_j(x),J_0))\},\\
 Y_4(\tau)&=\min(O(\tau),\mathcal E(D_0,J_0)),\\
 Y_2(\tau)&=\max\{C_1,\min(C_1+O(\tau),\mathcal E(D_0,J_1))\}.
\end{aligned}
$$

For $V_2$ a nonsmall entropy accesses the mark separately, while a small entropy accesses it inside the edge estimate. The mark alone is always available. Thus a sufficient test for (3) is

$$
 \sum_{j=1}^r B_j+(6-r)L(\tau)+4Y_4(\tau)+2Y_2(\tau)-\tau H_*\ \ge N_* . \tag{9}
$$

Check every $r=0,\ldots,6$ and every consecutive interval with endpoints $0,.10,.12,.14,.16,.18,.20,.23,.26,.30,.35,.40,.50$. For each case one successful $\tau$ from $0,.5,.7,.8,.9,.95,1,1.05$ suffices. The order and hence $r$ are independent of $\tau$.

## 8. Interval coverage and replay

The [extension script](../scripts/extend.py) calls the pinned `check.cell`, replacing its suffix callback and, only for mode 1 in the second size range, its pair bonus. The pinned price grids, comparison eligibility tests and interpolation tolerances remain in force. There are 49 impossible leaves and 1,090 remaining leaves in low-before-high order, numbered from zero. The function `choices` specifies every reassignment and subdivision. It selects parameters from existing leaves then runs all applicability tests on the actual closed subboxes. Both sides of every split contain the split point. The 86 comparison rows underlying the tree suffice since no parameter vector comes from outside it. Leaves 358 and 732 allow five in the shorter test. All others use six.

The principal scale is $10^{16}$. Scores and widths in `Prices` use thousandths, with edge mesh $.010,.005$ or $.002$. For a lower score cell $[a,b]$ and width $[l,u]$ the upper score lies in $[a+l,\min(1,b+u)]$. Bound $F$ below at the right endpoint, and the exponent of $Y_0$ below by minimizing its concave quadratic at the endpoints and each decreasing test at the right endpoint. Use homogeneity, monotonicity and concavity for the input and output chords in the pinned edge tables, which already include $.965$ on the output side. For ordinary slack subtract a local grid maximum from the global one, as the same interpolation allowance enters both. For marked slack subtract the local maximum of $J(s)-r_{\rm price}(1-s)$ including its allowance from $c_2$, with zero always available. In (9) round the score caps up to thousandths, $F_j,\rho_j$ down, $\gamma_j,H_*$ up. Rounding $d_0$ down in the shorter test is valid by monotonicity in (6). The longer test instead keeps $m d_0=\xi$ in the first term and rounds $v$ down in the second. The dual test at zero is entered as exact zero.

| Successful bound | $521$–$553$ | $555$–$575$ |
|---|---:|---:|
| Base comparison without triple tables | 253 | 261 |
| Base comparison involving tables | 275 | 259 |
| Empty row suffices | 4 | 3 |
| Shorter test, mesh $.010$ | 563 | 461 |
| Twelve columns, mesh $.010$ | 0 | 117 |
| Twelve columns, mesh $.005$ | 0 | 3 |
| Total | 1,095 | 1,104 |

This gives a strict violation of Long's (10) on every box in both odd size ranges. Together with the stated inputs and the odd-size reduction, the supplementary calculation gives $m\ge577$.

It would also force at least three distinct nonzero incidence patterns of degree at least 288. As in Long's Corollary 2, first identify duplicate columns and let $d$ be the third-largest degree. Delete a row minimal among those containing a point of current degree above $d$, until no such point exists. Such a row cannot be a union of two retained rows. The total excess decreases each time and the two top degrees sum to less than $m$, leaving at least $2d+1$ rows. Delete inclusion-minimal rows down to that size. Since $d\ge1$, the union remains nonempty, and all degrees are below half. Applying the size bound gives $d\ge288$. This final deduction is also outside Lean.
