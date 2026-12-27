# Minimax losses and inverse design for finite bilateral trade lotteries

## 1. A finite design question

A seller values a single good at $c$ and a buyer at $v$, both in $[0,1]$. A mechanism draws a single price $P$ from a public lottery independent of both values. Trade occurs if $c\le P\le v$. When $v<c$, the best possible gains from trade and the realized gains are both zero. For ordered values the expected loss from missing efficient trades is

$$L(c,v)=(v-c)\left(1-\Pr\{c\le P\le v\}\right).$$

Call $R$ feasible if the loss never exceeds $R$. For a positive integer $m$ consider the following problems.

* With fixed slot probabilities, which budgets $R$ can be met by choosing the prices?
* With fixed prices, which budgets can be met by choosing the probabilities?
* How does the least budget $J_m$ with both choices free compare to the least budget $U_m$ with $m$ equally likely seeds?

A slot may have zero probability, and repeated prices and both endpoints are allowed. Fixed slot probabilities are supplied **in price order**. A permutation of unequal prescribed weights can change the first problem. The joint optimum includes all orders. Uniform seeds allow several seeds to map to one price.

The distributional model is motivated by [Čopič and Ponsatí (2016)](https://doi.org/10.1016/j.jet.2015.11.008), [accepted manuscript](https://research-repository.st-andrews.ac.uk/handle/10023/11119), pp. 7–8, immediately after Definition 2 and in Theorem 1. They discuss randomized posted prices, with inclusive acceptance. Their non-wasteful class has restrictions at the endpoints. Their optimality criterion compares robust mechanisms by ex post efficiency. The finite minimax questions above are our formulation. We work solely within the stated lottery class. We claim no reduction from arbitrary incentive-compatible mechanisms and require no distribution on values. Other distinct benchmarks include the expected efficiency ratios for independent values of [Kang and Vondrák, Sections 2–4](https://theory.stanford.edu/~jvondrak/data/bilateral-trade.pdf) and repeated-game regret relative to a fixed comparator in [Chen et al., ICALP 2026, Sections 1–2](https://doi.org/10.4230/LIPIcs.ICALP.2026.57).

## 2. Replacing the continuum by cuts

Write the actual prices as $p_1,\ldots,p_m$, with artificial boundaries $p_0=0$ and $p_{m+1}=1$. Write the slot probabilities as $q_i-q_{i-1}$ with $q_0=0$ and $q_m=1$. Both lists are nondecreasing. The Lean predicate `Grid` imposes these conditions on the relevant prefix of a sequence indexed by natural numbers. Values beyond the last index play no role.

For $0\le i<j\le m+1$ write $a_{ij}=1-q_{j-1}+q_i$. The exact criterion is

$$\tag{1} (p_j-p_i)a_{ij}\le R \qquad (i<j).$$

Indeed, if $p_i<p_j$, move both ends of the interval slightly inward. Only slots strictly between indices $i,j$ can trade. If (1) failed, a sufficiently small inward move would still violate the cap. Zero spans impose only $R\ge0$, already necessary by $c=v$. Conversely, given $c\le v$, choose the greatest $i\le m$ with $p_i\le c$, then the least $j>i$ with $p_j\ge v$. All slots strictly between those indices trade, so (1) suffices. This proves `Trade.cap_iff` in [Trade.lean](../lean/Trade.lean). Actual maximization over closed trade intervals can miss the supremum. For one price at $1/2$ the loss approaches $1/2$ at a rejection boundary.

Every feasible cap satisfies $R>1/4$. For the first $i$ with $q_i\ge1/2$, the two cuts at that index require $p_i(1-q_{i-1})\le R$ and $(1-p_i)q_i\le R$. At $R\le1/4$ these imply $p_i<1/2$ and $p_i\ge1/2$.

## 3. Given probabilities

On the ordered vertices $0,\ldots,m+1$, give $i\to j$ for $i<j$ length

$$d_{ij}=\begin{cases}
\min(1,R/a_{ij}) & a_{ij}>0,\\
1 & a_{ij}=0 .
\end{cases}$$

For $R\ge1/4$, cuts say exactly that price increments obey these bounds. Every forward path from $0$ to $m+1$ must have length at least $1$. Conversely, set each price to the shortest distance from $0$, capped at $1$. The path test gives both boundary values, and path extension gives all increment bounds. The prices are nondecreasing since paths to later vertices can be truncated at earlier ones. Shortening the last edge increases its missed probability and can only decrease its length. Summing increments along paths proves this construction gives the **greatest** feasible prices coordinatewise. See `path_test` and `Cuts.greatest` in [Paths.lean](../lean/Paths.lean).

Every edge costs at least $1/4$, so only paths of two or three edges require checking. The single edge has length $1$. For a path with positive missed probabilities $a_1,\ldots,a_k$, the length condition is equivalent to $R\sum_s 1/a_s\ge1$, since any truncated edge already gives the required unit. A zero missed probability makes the path automatic. Thus the exact minimum is the maximum of

* $1/4$,
* $(1-q_i)q_{i+1}/(1-q_i+q_{i+1})$ for $0\le i<m$,
* $abc/(ab+ac+bc)$ for $1\le i<j\le m$, with $(a,b,c)=(1-q_{i-1},1-q_{j-1}+q_i,q_j)$.

A zero denominator contributes zero. [Obstructions.lean](../lean/Obstructions.lean) proves the formula and its attainability. With all slot masses at most $1/8$, the three-edge tests are redundant. For $0\le a\le1$ the edge length is at least $2/3-4a/9$, by the tangent inequality for $1/(4a)$ and the definition at zero. The three misses sum to $2$ plus the masses of slots $i,j$, hence at most $9/4$. This special case will be used to construct an asymptotically optimal law.

## 4. Given prices

A block $(i,j]$ of slots, $0\le i<j\le m$, has span $s=p_{j+1}-p_i$. When $s>R$ it asks for mass at least $1-R/s$. In [Packs.lean](../lean/Packs.lean), a `Claim` allows any positive amount $y$ up to this demand. A `Pack` combines claims on disjoint blocks, listed in increasing order. Touching at an index is allowed because only the right endpoint belongs to a block.

**Five-block criterion.** A cap is feasible exactly when $R\ge1/4$, every adjacent gap including the exterior gaps is at most $R$, and every pack of at most five claims has total amount at most $1$. The number five cannot be decreased.

First suppose all pack sizes are checked. Necessity follows by summing $y\le q_j-q_i$ from (1). Conversely take $q_k$ for $k<m$ to be the supremum of pack totals ending at or before $k$, allowing the empty pack. Take $q_m=1$. Appending a claim forces each required increment, and the gap test handles empty blocks. This gives the **least** feasible cumulative probabilities coordinatewise (`least_mass`).

For the size reduction, [Five.lean](../lean/Five.lean) exploits the extra gap in each block span. In a pack ending at $k$ the sum of spans is at most $p_k+p_{k+1}\le2$. This follows by induction, since the new left boundary is no earlier than the preceding end, and the new end advances by at least one. The tangent inequality

$$16y\le16-4/s\le49s-12$$

follows from $(7s-2)^2\ge0$. Seven or more claims have total at most $(98-84)/16<1$.

For six claims, let $f$ end the third block, $A=p_{f+1}$ and $B=1-p_f$. If $s_i$ denotes the span of claim $i$ in order, then

$$s_1+s_3\le A,\qquad s_4+s_6\le B,\qquad s_2+s_5\le1.$$

In each pair there is an intervening block, so the extra gaps cannot overlap. In particular $A,B>0$. The two blocks $(0,f]$ and $(f,m]$ give $R/A+R/B\ge1$ by the two-claim test, also true directly if one span is at most $R$. A pair with total span at most $D$ has total demand at most $2-4R/D$ by the reciprocal inequality. Summing the three pairs bounds all six by $6-4R/A-4R/B-4R\le1$.

For sharpness take $R=303/1000$ and prices $(10,313,500,687,990)/1000$. The five singleton blocks admit claims $(31,381,189,381,31)/1000$, totaling $1013/1000$. The next table gives upper bounds in thousandths for packs of exactly $t$ claims ending at $k$.

| $t$ | 1st end $k=1$ | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 1 | 32 | 394 | 559 | 694 | 697 |
| 2 | 32 | 414 | 585 | 947 | 953 |
| 3 | 32 | 414 | 604 | 967 | 979 |
| 4 | 32 | 414 | 604 | 986 | 999 |

For entries $D_{t,i}$ put zeros in row and column zero. Write $u_i=1000p_i$. The inductive check for adding $(j,k]$ after end $i\le j$ is

$$(1000+D_{t,i}-D_{t+1,k})(u_{k+1}-u_j)\le303000.$$

[SharpPack.lean](../lean/SharpPack.lean) checks all entries in the kernel and derives the real inequality for arbitrary packs. This proves sharpness of the test length for this criterion.

## 5. Uniform seeds

For $q_i=i/m$, the two-edge bound at vertex $i$ becomes $i(m+1-i)/(m(m+1))$. With prices $p_i=i/(m+1)$, every cut has that form with $i$ replaced by the cut length $j-i$. Consequently

$$U_m=\frac{h(m+1-h)}{m(m+1)},\qquad h=\left\lfloor\frac{m+1}{2}\right\rfloor.$$

At $i=h$ and $i=m+1-h$ every feasible price vector at cap $R$ satisfies

$$\left|p_i-\frac{i}{m+1}\right|\le\frac{m}{h}(R-U_m).$$

The left and right exterior cuts give the two price bounds. The numerator of $U_m$ differs from $(m+1)^2/4$ by at most $1/4$, giving $m(U_m-1/4)\to1/4$. See [Seeds.lean](../lean/Seeds.lean) and [Asymptotic.lean](../lean/Asymptotic.lean).

## 6. Sharp rate for unrestricted probabilities

The joint infimum $J_m$ is attained. In [Minimum.lean](../lean/Minimum.lean), restrict to budgets at most $U_m$, pad unused sequence coordinates with the terminal values, and intersect the compact box of budgets and coordinates with the closed constraints (1) and the two grids. Project to the budget coordinate. The closed cuts are useful here because acceptance at an endpoint jumps.

Put $\eta_m=\pi/(2(m+1))$ and $B_m=(1+\tan^2\eta_m)/4$. We prove

$$B_m\le J_m,\qquad J_{m+8}\le B_m,\qquad B_m<J_m\quad(m\ge3),$$

where the first two inequalities hold for every $m\ge1$.

Write $R=(1+t^2)/4$ with $t>0$, $\alpha=\arctan t$, and $A(x)=\arctan((2x-1)/t)$. For $x\le y$ the identity

$$\sin(2\alpha-A(y)+A(x))=
\frac{8\cos^2\alpha\cos A(y)\cos A(x)}{t}
\left[R(1-x+y)-(1-x)y\right]$$

transforms the two-edge bound into $A(y)-A(x)\le2\alpha$. The factor is positive, and the argument of the sine lies in $(-\pi,\pi)$. Because $A(0)=\alpha-\pi/2$ and $A(1)=\pi/2-\alpha$, summing forces $\alpha\ge\eta_m$. Summing separately on both sides of each $i$ yields the stronger stability bound

$$|A(q_i)-(2i-m)\alpha|\le(m+1)(\alpha-\eta_m).$$

Equality in the budget lower bound therefore leaves only the angular grid

$$Q_i=\frac{1+\tan\eta_m\tan((2i-m)\eta_m)}{2}.$$

All two-edge inequalities there are equalities. In particular both endpoint masses equal $B_m/(1-B_m)$. The three-edge path through $1,m$ has cost at most $2B_m+(1-B_m)/2<1$ when $m\ge3$. This proves strictness. [Angles.lean](../lean/Angles.lean) includes the trigonometric identity, stability, unique grid, and boundary obstruction.

To recover the leading constant despite this obstruction, move each anchor $Q_i$ to index $i+\lfloor8Q_i\rfloor$. From each anchor increase by $1/8$ per step, clipping at the next anchor. There are enough steps since $\lfloor8Q_{i+1}\rfloor-\lfloor8Q_i\rfloor+1\ge8(Q_{i+1}-Q_i)$. The resulting $m+8$ slots have masses at most $1/8$ and angular increments no larger than before. Thus the two-edge test and the small-mass argument of Section 3 give a feasible design. [Refine.lean](../lean/Refine.lean) formalizes this construction, including flat portions of the law.

Squeezing $J_m$ between $B_m$ and $B_{m-8}$ for $m>8$ and using $\tan x/x\to1$ yields

$$\boxed{\displaystyle\lim_{m\to\infty}m^2(J_m-1/4)=\frac{\pi^2}{16}.}$$

The additive slot overhead eight suffices for this limit. Its minimality is open within this study.

## 7. Two reflected optima at three slots

The lower and uniform bounds coincide at $J_1=1/2$ and $J_2=1/3$. For three slots let $r$ be a root in $[3/10,31/100]$ of

$$1-7r+16r^2-14r^3+5r^4=0.$$

There is one by the endpoint signs. Put $a=r/(1-r)$ and $b=r/(1-2r)-a$. On this interval $0<b<a<1/2$ and the equation gives $(1-a)(1-b)=r(2-a-b)$.

Suppose the cap is $r$. Write $x=q_1$ and $z=1-q_2$. The exterior gaps give $p_1\le r$ and $p_3\ge1-r$. Cuts $(1,4)$ and $(0,3)$ imply $x,z\le a$, and $(1,3)$ gives $x+z\le a+b$. The two-edge test at vertex 2 now yields

$$0\ge(1-x)(1-z)-r(2-x-z)
=(a-x)(a-z)+(1-a-r)(a+b-x-z)\ge0.$$

Both terms must vanish. Hence $(x,z)=(a,b)$ or $(b,a)$. Tightness in $(1,3)$ pins both endpoint prices. The tight two-edge bound at vertex 2 pins the middle price. In full, the prices and probabilities are

$$(r,\ r/(1-x),\ 1-r),\qquad (x,\ 1-x-z,\ z).$$

Both orientations satisfy the grids and all ten cuts, checked in [ThreeSlots.lean](../lean/ThreeSlots.lean). Reflection exchanges them because $r/(1-x)+r/(1-z)=1$. A smaller cap would also meet $r$ and would force $p_1=r$, contradicting its first gap bound. Thus $r=J_3$, proving uniqueness of the root in the stated interval at the same time. The two optima are genuinely asymmetric, even though the minimax problem is reflection invariant. Mixing reflected lotteries need not preserve the slot budget.

## 8. Checks and limits

[Main.lean](../lean/Main.lean) packages the results in `fixed_probabilities`, `fixed_prices`, `five_sharp`, `three_lotteries`, `menu_comparison` and `rates`. [Audit.lean](../lean/Audit.lean) prints the definitions, statements and dependencies. The optional [rational checks](../scripts/check.py) verify 2,002 ordered laws on eighths with up to six slots. In 35 cases the three-edge maximum strictly exceeds the two-edge maximum. Among 9,252 price and cap pairs passing the gap test, 8,193 are feasible. The script also brackets the quartic root near $0.304062735$ and checks uniform seeds through 100 slots. These experiments supply no proof inputs.

The exact unrestricted value at every larger slot count is left undetermined. The inverse tests solve the two conditional design problems separately. They do not give a joint closed form beyond three slots. Search coverage and priority are discussed in [the study overview](../README.md). This is AI-assisted open-source mathematics without peer review.
