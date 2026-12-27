# First rotation, first stationary state and the information left in the gaps

## 1. Question and conventions

Cars occupy a ring in fixed cyclic order. Car $i+1$ is ahead of car $i$. We use integer lifts of functions with period $n\ge1$. One step is synchronous. With fixed desired speeds $v_i$, initial free gaps $s_i$ and current gaps $g_i(t)$, the dynamics are

$$
g_i(0)=s_i,\qquad
f_i(t)=\min(v_i,g_i(t)),\qquad
g_i(t+1)=g_i(t)-f_i(t)+f_{i+1}(t).
$$

In physical units a free gap excludes the reserved safety distance. Nonnegative initial gaps and speeds keep all gaps nonnegative. Summing the equation over one period conserves free space. We observe all gaps with their labels. We assume the minimum speed $c$ is known. A slow site is one with $v_i=c$. Write

$$
a_i=s_i-c,\qquad e_i=v_i-c,\qquad
D_i(k)=\sum_{j=0}^{k-1}a_{i+j},\qquad \delta=D_i(n).
$$

The sign of $\delta$ describes excess **free space** relative to $nc$. At negative drift the road is crowded. At positive drift the minimum speed limits progress.

This study poses three questions. Can one read the first entrance time into the rotating or stationary regime from the input alone? Which initial data have the same eventual rotation? Given the initial data, which sets of slow cars are compatible with the same stationary state? We answer all three for real inputs. The key issue in passing from cumulative movement to gaps is that differencing loses an additive constant. A different argument fixes that constant in each regime.

The model is motivated by [Lotito, Mancinelli and Quadrat, equation (2) and Section IV](https://jpquadrat.github.io/bouchonIEEE17.pdf#page=2). Their deterministic nonanticipative rule has a common desired speed. We assign a separate time-independent speed to each car. The minimum cycle mean calculation, general min-plus periodicity, and walk interpretation are prior tools. [Merlet, Nowak and Sergeev](https://arxiv.org/abs/1310.2475) develop general max-plus transience bounds by separating walks through critical nodes from competitors. The sign change between min-plus and max-plus is immaterial. [Fukś](https://arxiv.org/abs/comp-gas/9902001) analyzes finite-time flow by counting preimages in a traffic cellular automaton. [Farhi](https://arxiv.org/abs/2612.34432) considers ring-road control and damping in cumulative-flow models. We study deterministic, labeled outcomes of individual initial configurations. We found no statement of the endpoint clock or slow-mask equivalence below in our search. The questions are our own, and priority is unverified.

## 2. Exact finite paths

Subtract $c$ per tick from each car's cumulative movement, calling the result $Y_i(t)$. The initial value is zero. In these coordinates,

$$
Y_i(t+1)=\min(Y_i(t)+e_i,\ Y_{i+1}(t)+a_i),
\qquad
g_i(t)=s_i+Y_{i+1}(t)-Y_i(t).
$$

`Dynamics` takes the recursion as the definition of `work`. Substituting the expression for the gaps gives $Y_i(t+1)-Y_i(t)=f_i(t)-c$ and the physical update above. Thus the later results concern the original parallel dynamics. `loop_iff` checks that $D_i(n)=\delta$ for all $i$ is equivalent to periodicity of $s$ and the single equality at $i=0$. `floor_periodic` derives a slow site in every window of length $n$ from one attainment and periodicity.

A path of length $t$ has $d$ forward moves and $t-d$ stays. The forward cost is fixed by $d$, and all stays can be made at a cheapest visited site. Hence

$$
Y_i(t)=\min_{0\le j\le d\le t} C_i(t,d,j),\qquad
C_i(t,d,j)=D_i(d)+(t-d)e_{i+j}.
\tag{1}
$$

For the upper bound, start with a forward step if $j>0$. If $j=0$, take a stay when one is available. For attainment, extend a minimizing path backwards one step. If this adds a stay, compare its price with the previous waiting price and move all stays to the cheaper choice. `work_attains` proves that this compression produces an actual minimizer. Time zero and the case of zero stays are included.

## 3. Nonpositive drift

For an **endpoint** $y$, let $B_y(k)=D_{y-k}(k)$ and define

$$
u_y=\max_{0\le k<n}B_y(k),\qquad
A_y=\min\{k\ge0:B_y(k)=u_y\}.
$$

The empty block gives $u_y\ge0$. Removing a full turn cannot reduce a block sum when $\delta\le0$, so $B_y(k)\le u_y$ for every $k$. Appending one term gives

$$
u_{i+1}=\max(0,u_i+a_i),\qquad
r_i=s_i+u_i-u_{i+1}=\min(c,s_i+u_i).
\tag{2}
$$

The left end of a maximizing block has $u_{y-A_y}=0$. Otherwise, prepending a positive block there would improve the maximum. Conversely, if $u_{y-k}=0$, tracing (2) backwards from $y$ gives an attaining length at most $k$. Thus $A_y$ is exactly the distance to the nearest zero, allowing $y$ itself. Choosing the shortest attaining length matters when there are ties.

Let $b(z)=\min\{j\ge0:v_{z-j}=c\}$. Define a clock for each endpoint by

$$
L_y=
\begin{cases}
0 & A_y=0,\\
A_y+b(y-A_y)& A_y>0 .
\end{cases}
$$

**First rotation theorem.** For every integer $t\ge0$, the following three assertions are equivalent.

1. All gaps at time $t$ are at most $c$.
2. For every $i$, $g_i(t)=r_{i+t}$.
3. For every endpoint $y$, $L_y\le t$.

In particular the first time is $\max_y L_y\le 2(n-1)$. Subsequent steps just rotate the gaps, since every car can move by its full current gap. Neither the shape nor the phase depends on the positions of slow sites. Their positions can affect the first time.

**Proof.** Fix $i,t$ and put $y=i+t$. For $d\le t$,

$$
D_i(d)=D_i(t)-B_y(t-d)\ge W_i(t):=D_i(t)-u_y .
$$

Every waiting price is nonnegative. Equality $Y_i(t)=W_i(t)$ requires an attaining length $k=t-d$ and either zero stays or a slow site between $i$ and $i+d$, inclusive. If $A_y=0$, take $d=t$. Otherwise every attaining length satisfies $k\ge A_y>0$. A slow site in $[i,y-k]$ is also in $[i,y-A_y]$. Conversely, one in this larger interval lets us take $k=A_y$. This proves the local equivalence $Y_i(t)=W_i(t)\iff L_{i+t}\le t$ in `arrival`.

Substituting $W$ for $Y$ in the gap formula gives $r_{i+t}$. If all gaps agree with this phase, $Y_i-W_i$ is independent of $i$. Shift $i$ backwards by $A_y$. The new endpoint is a zero of $u$, where local equality already holds. This removes the additive constant and proves the equivalence of 2 and 3. Assertion 2 implies 1 by (2). Under 1 all later steps rotate. Advance another $2(n-1)$ steps, use 3 there, and undo the index shift to obtain 2 at the original time. The proof uses no strictness in $\delta$.

**Sharpness.** Set $c=1$, let $v_i=1$ at residue $1$ and $2$ elsewhere, and set $p_i=0$ at residue $0$ and $1/2$ elsewhere. For $0\le x\le1/2$, take $r_i=1$ except $r_{-1}=1-x$ modulo $n$, and $s_i=r_i-p_i+p_{i+1}$. These are nonnegative, with drift $-x$. By the next result $u=p$. For $n\ge2$ the age at $n-1$ and the backward distance from zero to the slow site are both $n-1$. This proves sharpness at and below the transition. For $n=1$ the clock is zero. `sharp_rotation` includes the whole family.

## 4. Inverting the rotating phase

For the same drift range and any proposed phase $r$, eventual equality $g_i(t)=r_{i+t}$ for all sufficiently large $t$ holds exactly when there exists $p$ satisfying

$$
p_i\ge0,\qquad r_i\le c,\qquad s_i=r_i-p_i+p_{i+1},
\qquad p_{i+1}>0\ \Longrightarrow\ r_i=c
\tag{3}
$$

and every length-$n$ window contains a zero of $p$. Such $p$ is unique and equals $u$. At negative drift the zero condition can be replaced by periodicity of $p$.

Indeed (2) supplies the forward witness. Conversely (3) forces $p_{i+1}=\max(0,p_i+a_i)$. Iteration gives $p_y\ge B_y(k)+p_{y-k}$. This yields $p_y\ge u_y$. Trace back to the first zero in the window. Until then each recurrence is an equality without truncation, so $p_y$ is itself a short block sum. This proves the reverse inequality. If $p$ is periodic and $\delta<0$, a zero-free window would imply $p_y=p_{y-n}+\delta$, a contradiction. At zero drift, for $s_i=r_i=c$ every positive constant $p$ solves (3), which explains the normalization.

## 5. Nonnegative drift

A prefix of length $d$ touches a slow site if $v_{i+j}=c$ for some $0\le j\le d$. Both endpoints count. Define

$$
H=2(n-1),\qquad
M_i=\min_{\substack{0\le d\le H\\\text{prefix touches}}}D_i(d),\qquad
R_i=s_i+M_{i+1}-M_i .
\tag{4}
$$

Every prefix with $d\ge n-1$ touches. When $d>H$, removing $n$ final steps leaves at least $n-1$ steps and reduces cost by $\delta\ge0$. Thus $M_i$ is a lower bound for *every* touching prefix. The prefix of length $d+n$ also shows $M_i\le D_i(d)+\delta$ for arbitrary $d$.

**Stationary theorem.** At every time $t$, stationarity $g(t+1)=g(t)$ is equivalent to $g(t)=R$, and also to $Y(t)=M$. For $t\ge H$ it is equivalent to

$$
(t-d)e_{i+j}\ge M_i-D_i(d)
\quad\text{for every }i,\quad 0\le j\le d<n-1 .
\tag{5}
$$

At earlier times one tests (1) against $M_i$ directly, requiring all candidates to be at least $M_i$ and at least one at most $M_i$, at each site. These are finite input tests, so one can also search for the first true time.

**Proof.** For $t\ge H$ a minimizing prefix in (4) permits all extra waits at price zero. Hence $Y_i(t)\le M_i$. Every path with $d\ge n-1$ costs at least $M_i$, leaving exactly (5) for equality. Choose $\varepsilon>0$ below or equal to all positive $e_i$, arbitrary if there are none. Periodicity makes this possible. If

$$
t\ge H,\qquad (t-\max(n-2,0))\varepsilon\ge\delta ,
\tag{6}
$$

then all tests with positive waiting price follow from $M_i\le D_i(d)+\delta$. Any test with zero price already touches. Therefore eventually $Y=M$ and $g=R$. Substituting two consecutive such times into the movement equation gives $\min(v_i,R_i)=c$. In particular $R_i\ge c$ and surplus can occur only at slow sites.

If $g(t+1)=g(t)$ the deterministic evolution stays there, so $g(t)=R$. If $g(t)=R$, the flow is constantly $c$ everywhere, freezing both $g$ and $Y$. Since $Y$ eventually reaches $M$, it already equals $M$. The reverse implication follows by differencing. This proves the assertions even for $t<H$.

At $\delta=0$, both theories apply. In physical terms all terminal gaps equal $c$, since their average is $c$ and all are at least $c$. The first bound in (6) is sharp there by Section 3.

**Drift-dependent sharpness.** Let $n\ge2$, $c=1$, $v_0=1$ and all other speeds $1+\varepsilon$. Set every initial gap to $1$ except $s_{n-1}=1+\delta$. For $\delta>0$, a touching prefix from $1$ has at least $n-1$ steps and includes the entire spike, so $M_1\ge\delta$. A path with $n-2$ forward steps can wait at $1$ and avoid the spike. Thus stationarity forces $(t-(n-2))\varepsilon\ge\delta$ when $t\ge n-2$. An even shorter horizon has a zero-cost forward path and is impossible. For $\delta\ge n\varepsilon$ the necessary inequality implies $t\ge H$, hence is sufficient too. This is `sharp_delay`. Even at fixed ring size, near ties in speed allow arbitrarily long transients.

## 6. Which slow sites can a terminal observation identify?

Keep $s,c$ fixed with $\delta\ge0$. A mask records which sites have speed exactly $c$. Let $B_i$ in this section denote the contact value (4) with *all* speeds set to $c$. Then $B_i\le M_i$ for every mask, with equality at each slow site. For a candidate mask producing terminal gaps $R$, define

$$
Q_i=s_i-c+M_{i+1}-B_i=(R_i-c)+(M_i-B_i)\ge0 .
$$

**Inverse theorem.** Two sets of speeds $v,w$ with the same minimum $c$ produce the same terminal gaps if and only if they agree on slow status wherever $Q_i>0$, using $Q$ from $v$. Thus, given one compatible mask, every site with zero charge is free to switch, independently of the others, provided the new mask is nonempty.

To see necessity, equality of $R$ makes the two contact potentials differ by a constant. At a slow site for $v$, its potential equals $B$, hence is at most the other potential. At a slow site for $w$ the reverse comparison holds. This forces equality everywhere. Each slow site satisfies $M_i=B_i$. Each fast site has $R_i=c$, so $M_i=s_i-c+M_{i+1}$. Both rules can hold at once exactly when $Q_i=0$. For sufficiency, a changed mask satisfying the stated criterion leaves the old $M$ a solution of all its local rules. These rules determine a unique solution by tracing forward to the next slow site and substituting backwards. This gives `mask_iff`.

For example, take $s=(1,3,1,2)$, $c=1$, with only site $1$ slow, numbering from zero. Then $B=0$, $M=(0,0,1,1)$, $R=(1,4,1,1)$, and $Q=(0,3,1,1)$. Site $0$ alone may switch freely. Its zero charge records both lack of terminal surplus and equality with the all-slow potential.

**Universal one-experiment criterion.** For $n\ge2$, a fixed initial condition distinguishes every pair of different nonempty slow masks exactly when $s_i>c$ for all $i$. Indeed if all inequalities are strict then $B=0$ and $M\ge0$, so $Q_i>0$ everywhere. Conversely, splitting at the first step yields $B_i=\min(0,s_i-c+B_{i+1})$. If $s_i\le c$, the all-slow mask has zero charge there. Making just that site fast produces a distinct nonempty slow mask with identical terminal gaps. The one-site exception has only one possible mask. This proof appears in `identifies_iff`.

## 7. Formal scope and checks

The Lean files use $\mathbb Z$ for lifted labels, $\mathbb N$ for time and lengths, and $\mathbb R$ for gaps, speeds and potentials. The clocks and contact windows are defined for all natural $n$ but the ring theorems assume $n>0$. In (6), `n-2` is truncated natural subtraction. All descriptions concern labeled gaps. A shift in labels or an unknown minimum speed changes the inverse problem.

The [direct simulation](../scripts/crosscheck.py) updates flows and gaps without the path recurrence. It checks all lengths one through four with gaps in $\{0,1,2,3\}$ and speeds in $\{1,2,3\}$. There are 6,007 negative-drift, 2,770 zero-drift and 13,843 positive-drift inputs. It also exercises 28 larger extremal examples. A separate comparison tests 920,271 ordered pairs of slow masks for sizes two through five at nonnegative drift, computing potentials by accumulating simulated flows. The script supplies no facts to Lean. The general proofs and their assumption reports are indexed in the [README](../README.md).
