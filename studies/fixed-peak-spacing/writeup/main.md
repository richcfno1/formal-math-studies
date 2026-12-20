# Optimal spacing of a fixed number of permutation peaks

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove a strict exchange inequality for the distribution of peak sets. Moving one unit from a longest gap to a shortest gap increases the number of permutations whenever their lengths differ by at least two. This proves Conjecture 19(a) of Billey, Burdzy and Sagan throughout the feasible range. We also determine exactly when the wording over all subsets survives outside that range.

## 1   The fixed-size problem

Let $P(S;n)$ count permutations of $[n]$ whose peaks are exactly $S$. A peak at $i$ requires $1<i<n$ and both neighbors smaller. For $S$ of size $s$, sort its elements as $i_1<\cdots<i_s$, set $i_0=0$ and $i_{s+1}=n+1$, and write

$$D=(i_j-i_{j-1})_{j=1}^{s+1},\qquad \sum_j d_j=n+1.\qquad (1)$$

Call $D$ balanced (Turán) if every two parts differ by at most one. Write $P(D)$ for the corresponding count.

**Theorem 1.** For positive $n,s$ with $2s+1\leq n$, every maximizing $s$-subset has balanced gaps. For arbitrary positive $n,s$, the same universal assertion holds exactly when

$$2s+1\leq n\quad\mathrm{or}\quad n\leq s+1.\qquad (2)$$

The distinction arises when all counts vanish. In the feasible range the conclusion is necessary. The order of the two possible gap sizes can still affect the maximum.

**Scope.** The journal note in [1] credits Kasraoui with both parts. In [2, Thm. 1.1] the number of parts is free. Its composition also ends one unit earlier. Maximizing within each prescribed size is a different problem. The counterexamples in [3] concern the ordering proposed in part (b). We treat part (a) only.

## 2   From permutations to an integral

Put independent uniform heights in the $n$ positions and fix both outside heights at 1. Almost surely all internal heights are distinct and strictly below 1. Each of their $n!$ possible rankings has the same measure by coordinate symmetry. Hence the volume of a prescribed peak pattern is $P(S;n)/n!$. The two sentinel heights exclude endpoint peaks.

If $P(S;n)>0$, every gap is at least two. Conversely consider any list $D$ of gaps at least two. Write $x_0=x_{s+1}=1$ and let $x_1,\ldots,x_s$ denote heights at its peaks. Define

$$K_d(x,y)=\frac{(x+y)^{d-1}-|x-y|^{d-1}}{2(d-1)!}.\qquad (3)$$

**Lemma 2.** For these gaps the normalized count is

$$W(D)=\frac{P(D)}{n!}=\int_{[0,1]^s}\prod_{j=1}^{s+1} K_{d_j}(x_{j-1},x_j)\,dx_1\cdots dx_s.\qquad (4)$$

Indeed, between two consecutive prescribed heights the path must descend and then ascend. Any extra change from ascent to descent creates a forbidden peak. Let the valley have height $z$ and let $r$ of the other $d-2$ interior points precede it. They are ordered in $(z,x)$, while the remaining points are ordered in $(z,y)$. Summing the simplex volumes gives

$$\int_0^{\min(x,y)}\sum_{r=0}^{d-2}\frac{(x-z)^r(y-z)^{d-2-r}}{r!(d-2-r)!}\,dz=\int_0^{\min(x,y)}\frac{(x+y-2z)^{d-2}}{(d-2)!}\,dz.$$

This evaluates to (3). With the peak heights fixed, disjoint sets of coordinates remain, giving (4) by integration. Every factor is positive on the open cube, including factors with a fixed height 1. Thus every such pattern occurs.

## 3   The effect of changing one gap

We first record pointwise bounds for (3). Let $u=x+y$, $v=|x-y|$, and $k=d-1$. For positive heights and $d\geq2$,

$$\frac{d K_{d+1}}{K_d}=u+\frac{(u-v)v^k}{u^k-v^k},\qquad u K_d\leq d K_{d+1}\leq 2 K_d.\qquad (5)$$

Indeed the correction lies between zero and $v$, and $u+v\leq2$. The inequalities extend by continuity to the axes. For $d\geq4$ we need the sharper one-sided estimate

$$d K_{d+1}(x,y)\leq g(x)K_d(x,y),\qquad g(x)=1+x+\frac{(1-x)^3}{3}.\qquad (6)$$

If $y\leq x$, use $u+v=2x\leq1+x$. Otherwise $v=y-x$. We may take $v>0$, since the correction vanishes at zero. The denominator of the correction after cancellation is

$$\sum_{j=0}^{k-1}u^jv^{k-1-j}\ \geq\ k y^2v^{k-3}.$$

The first three summands have average $(3y^2+x^2)v^{k-3}/3$ and subsequent terms are at least that average. The correction is therefore at most

$$\frac{v^3}{k y^2}=\frac{y}{k}\left(1-\frac{x}{y}\right)^3\leq\frac{(1-x)^3}{3}.$$

This leaves one endpoint available for averaging even when the other is fixed. The cruder upper bound in (5) will suffice when the two candidate lengths are farther apart.

## 4   Comparing the endpoint densities

For $d\geq3$ and $y$ fixed, $K_d$ increases weakly in $x$. On $0<x<1$ the first two functions below are nondecreasing, and the third is nonincreasing.

$$\frac{K_d(x,y)}{x},\qquad \frac{K_d(x,y)}{(1+x)^{d-1}},\qquad \frac{K_d(x,y)}{x^{d-2}}.\qquad (7)$$

For the first, the kernel is convex in $x$ and vanishes at zero. Its first derivative is continuous at $y$ and the second derivative off $y$ has the sign of $u^{k-2}-v^{k-2}$. Homogeneity and symmetry express the third ratio as $y$ times the first ratio evaluated at $(y/x,1)$ for $y>0$. Convexity holds on the entire positive ray. For $y=0$ the claim is immediate.

For the middle ratio, on $x\leq y$ the quantities $u/(1+x)$ and $v/(1+x)$ respectively increase and decrease weakly. For $x>y$ the derivative has the sign of

$$(1-y)u^{k-1}-(1+y)v^{k-1}\geq0,$$

since $v/u\leq(1-y)/(1+y)$ and $k\geq2$.

**Cutting at a gap.** Integrate away everything on each side of the distinguished factor $K_d(x,y)$. At an internal endpoint the adjacent part $c$ contributes a weight $F(x)$ obtained by integrating $K_c(x,z)$ against a nonnegative measure independent of $x$. At an outside endpoint simply evaluate at 1. All inequalities of ratios in (7) persist for $F$ with index $c$, by cross multiplication and integration. For $c=2$ we will only need monotonicity, clear from $K_2=\min(x,y)$.

## 5   A lower bound at the shortest gap

**Moment comparison.** For nonnegative continuous densities $A,B$ with positive masses, suppose $A(x)B(t)\leq A(t)B(x)$ for $0<x\leq t<1$, with $B$ positive inside. For any increasing continuous $h$, the mean of $h$ under $A$ is at least its mean under $B$. Indeed, take $h(t)$ equal to the latter mean. Multiplying the cross comparison on each side of $t$ by $h(x)-h(t)$ and integrating gives

$$B(t)\int_0^1(h(x)-h(t))A(x)\,dx\geq A(t)\int_0^1(h(x)-h(t))B(x)\,dx=0.$$

A constant observable is immediate. Reversing the comparison reverses the conclusion.

Let $a\geq3$ be a shortest gap. Under the normalized weight in (4), fix $y>0$. The density at the other free endpoint is proportional to $F(x)K_a(x,y)$. If $a=3$, the adjacent length is at least three, and (7) allows comparison from below with $x^2$. Its mean is $3/4$.

For $a\geq4$ compare instead with $(1+x)^{2a-2}$. The adjacent length $c\geq a$ only contributes an extra increasing factor $(1+x)^{c-a}$ to the density ratio. The reference mean is

$$\frac{(2^{2a}-1)(2a-1)}{2a(2^{2a-1}-1)}-1>1-\frac{1}{a}.\qquad (8)$$

At $a=4$ it exceeds $473/625$. Set $\mu_3=3/4$, $\mu_4=473/625$ and $\mu_a=1-1/a$ for $a\geq5$. A fixed endpoint has mean 1. Thus each endpoint has mean at least $\mu_a$. By (5), increasing this gap by one multiplies $W$ by at least $2\mu_a/a$.

## 6   The upper bound for the competing gap

Suppose the current gaps lie between $a$ and $d+1$, where $d>a\geq3$, and at least two gaps occur. Compare increasing a shortest gap with increasing a specified gap of length $d$. In each case the ratio is the new volume divided by the common positive volume.

For $d\geq a+2$, (5) bounds the second ratio by $2/d<2\mu_a/a$. For $a=3,4$ this follows by substitution, and thereafter from $(a-1)(a+2)>a^2$. It remains to treat $d=a+1$.

Choose a free endpoint $x$ of this gap. Such an endpoint exists even if the gap is first or last. With $y$ fixed, the density $F(x)K_{a+1}(x,y)$ divided by $x^{2a-1}$ is nonincreasing. Indeed the adjacent gap has length at most $a+2$, so the two exponents supplied by (7) sum to at most $a+(a-1)$. The mean of the increasing function $g$ in (6) is bounded above by its mean under the density proportional to $x^{2a-1}$.

Direct integration for this reference law gives

$$E[1-x]=\frac{1}{2a+1},\qquad \frac{E[(1-x)^3]}{3E[1-x]}=\frac{2}{(2a+2)(2a+3)}\leq\frac{1}{36}.$$

Apply (6) and integrate in both endpoints. The second ratio is at most

$$\frac{1}{a+1}\left(2-\frac{35}{36(2a+1)}\right)<\frac{2\mu_a}{a}.\qquad (9)$$

For $a\geq5$ this reduces to $35a^2>72(2a+1)$, true at five with increasing difference. Direct substitution proves the two remaining cases. At four, the right side exceeds the left by just $1/202500$. Retaining the extra precision in (8) matters.

## 7   Gaps of length two

Here $K_2(x,y)=\min(x,y)$ and $K_3(x,y)=xy$. Either fixed endpoint makes these identical. Suppose both endpoints are free and let $F,G$ be the two nondecreasing weights obtained by cutting the chain.

Fix $0\leq y\leq1$. We claim

$$\int_0^1 F(x)\min(x,y)\,dx\leq (2-y)\int_0^1 F(x)xy\,dx.\qquad (10)$$

Without the weight the two sides equal $y-y^2/2$. The difference of their integrands before weighting is nonnegative up to $t=1/(2-y)$ and nonpositive thereafter. Indeed for $x\leq y$ use $(2-y)y\leq1$, and for $x\geq y$ the difference equals $y(1-(2-y)x)$. Multiplication by $F(x)$ therefore gives a difference no larger than multiplication by $F(t)$. Integration proves (10).

Now integrate against $G(y)$. In the upper bound the variables separate. The mean of $y$ under density $yG(y)$ is at least the mean $2/3$ under density proportional to $y$, by §5. Thus

$$\int_0^1 (2-y)yG(y)\,dy\leq\frac{4}{3}\int_0^1 yG(y)\,dy.$$

Combining with (10), the weight of a two-gap is at most $4/3$ times that of a three-gap in the same place. Increasing a two-gap multiplies the volume by at least $3/4$.

For every competing length $d\geq3$, the volume ratio is at most $2/d\leq2/3$ by (5). This settles the comparison even with a neighboring two-gap, where convexity of that neighboring kernel would fail.

## 8   Transfer and the exact parameter range

**Theorem 3.** In any realizable pattern let $a$ and $b$ be the smallest and largest gaps. If $b\geq a+2$, choose any occurrence of each. Replacing these by $a+1,b-1$ in their respective positions strictly increases the count.

Shorten the chosen $b$ first, writing $d=b-1$. All gaps of the intermediate list lie in $[a,d+1]$, and $d>a$. Its volume is positive. Restoring the former list increases $d$ by one. Forming the proposed list increases $a$ by one instead. Sections 5–7 show that the latter ratio is strictly greater. The two final lists have the same sum, so the factorials in (4) agree. This proves the theorem even for adjacent chosen gaps.

**Proof of Theorem 1.** A positive pattern requires $n+1\geq2(s+1)$. Conversely the list with first part $n+1-2s$ followed by $s$ twos has positive count under this inequality. A maximum exists over the finite nonempty collection of $s$-subsets and is positive. Theorem 3 precludes an unbalanced maximizing list.

If $n<2s+1$, every count is zero. If also $n\geq s+2$, choose the first $s$ positions. The gaps are $s$ ones followed by $n-s+1\geq3$, giving an unbalanced maximizer. For instance $n=5,s=3$ gives $(1,1,1,3)$.

Finally if $n\leq s+1$, any existing composition has only $n-s\leq1$ units beyond its mandatory ones. All such lists are balanced. If $s>n$ the universal assertion is vacuous. This proves (2).

## 9   Formal and numerical checks

The Lean 4 development uses a Boolean list of length $n$ for a subset of $[n]$. The function patternOf compares ranks from 0 to $n-1$ with sentinel $n$. The definition count filters all permutations by equality of the entire list. The function gaps increments a counter on unmarked positions and emits its current value at each mark and at the end. Thus both boundary gaps enter the test.

Theorems uniform and valleys prove (4) by rank symmetry and by a two-state recursion tracking the direction of the first step. The latter integrates one coordinate at a time and uses the ascending simplex integral to obtain (3). The comparison uses cross products throughout, so zero density at the boundary causes no division. Theorems balance and peakTransfer implement the exchange and its consequence. The final results are conjecture19a and allParameters.

**Independent check.** Append one rank at a time, tracking the last rank, the last comparison and the peak set. A rising step followed by a fall adds a peak at the former endpoint. This integer recursion agrees with direct enumeration through length 9. Through length 22, it tests 146,300 transfers across 46,367 positive patterns. At length 11 the lists $(2,4,6)$, $(3,4,5)$ and $(4,4,4)$ give 223,488, 619,520 and 834,560 permutations respectively. These tests are separate from the proof.

### References

[1] S. Billey, K. Burdzy and B. E. Sagan. [Permutations with given peak set](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.pdf#page=14). J. Integer Seq. 16 (2013), 13.6.1, pp. 14, 16.

[2] A. Kasraoui. [The most frequent peak set of a random permutation](https://arxiv.org/pdf/1210.5869#page=2). arXiv:1210.5869, Theorem 1.1.

[3] mikesellitto. [A counterexample to part (b) of the Equidistribution Conjecture for peak sets](https://isitsolved.com/journal/2611.00473/a-counterexample-to-part-b-of-the-equidistribution). Is it solved?, 2611.00473 (2026).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
