# When do the prophet-secretary tail bounds fit together?

## 1. The question

Suppose independent items arrive in a uniformly random order independent of their values. A fixed acceptance threshold is chosen. Select the first item that passes and receive zero if none passes. Fix a higher reward cut, so that every item reaching it passes. Call such an item a winner. An intermediate item passes but falls short of the cut.

Let $q$ be the probability that no item passes and $u$ the probability that no item wins. Thus $q,u$ are two points on the maximum CDF, with the strictness of each event chosen consistently at atoms. Write $P(u)$ for the actual chance of selecting a winner for this cut and decomposition.

[Loiseau et al., *Kernel Methods for Refined Prophet Inequalities*, Appendix E, equation (81)](https://arxiv.org/pdf/2608.08662v1#page=75) use the tail lower bound

$$
R_q(u)=(1-u)L(q/u),\qquad L(B)=\frac{1-B}{-\log B}.
$$

The preprint's first open question on [page 19](https://arxiv.org/pdf/2608.08662v1#page=19) concerns the worst decomposition of a given maximum law when arrivals are random. A distribution does not specify how many labels can produce a winning or a blocking value. That choice affects what appears first.

The scope here is one fixed acceptance rule and any finite number of reward cuts at interior probabilities $0<q<u<1$. The single-cut extremum depends only on $q,u$ and the number of labels. Its limit is $R_q(u)$. Nevertheless for distinct interior probabilities in a common experiment we find a **uniform separation** from the sum of the limiting bounds. This leaves open the infimum of the best threshold ratio under the variance constraint in the source. The arguments use finite categorical comparisons, without formally integrating over a continuum of reward cuts or optimizing against a changing threshold.

## 2. Representing an experiment

A `Mask` on a finite label set $I$ consists of failure probabilities $f_i\in[0,1]$. A sample is a set $S$ of active labels. Its probability and its chance of being empty are

$$
w_f(S)=\prod_{i\in S}(1-f_i)\prod_{i\notin S} f_i,\qquad
N(f)=\prod_i f_i.
$$

The definitions `weight`, `avg` and `noneP` use finite sums and products. Theorem `factor` evaluates any product of functions of the individual membership indicators. Applying that identity twice to the indicator of each possible union proves `avg_join`. Independent samples of $f$ and $g$ have union distributed as the mask with coordinates $f_i g_i$.

Use independent masks $h,b$. A label active in $h$ wins, a label active only in $b$ is intermediate, and the remaining labels do not pass. On one label the three probabilities are $1-h_i$, $h_i(1-b_i)$ and $h_i b_i$. Given prescribed failure probabilities $q_i\le u_i$ with $q_i>0$, this representation is exact with $h_i=u_i$ and $b_i=q_i/u_i$. Thus $N(h)=u$, $N(b)=q/u$. Independence is across labels. The two masks are auxiliary independent experiments whose simultaneous hits resolve in favor of the winner.

Given realized masks $A,D$, any active label is equally likely to appear first. This follows by exchanging any two active labels in a permutation. Lean takes this conditional symmetry as the definition of the random-order payoff.

$$
\operatorname{score}(A,D)=\frac{|A|}{|A\cup D|},\qquad
P(u)=\mathbb E_h\mathbb E_b\,\operatorname{score}(A,D).
$$

In `score` real division returns zero for $0/0$, exactly the no-selection payoff. `response` averages over $D$ for fixed $A$ and `reach` also averages over $A$. The script checks the interpretation separately using full permutations.

## 3. One named winner

Let $|I|=n+1$ with $n\ge1$. Given $A\ne\varnothing$, choose $i\in A$. For every $D$,

$$
\operatorname{score}(A,D)\ \ge\ \frac1{1+|D\setminus\{i\}|}.
$$

Indeed the union has size at most $|A|+|D\setminus\{i\}|$. If $|A|\ge2$ and $D=\{j\}$ for $j\ne i$, the difference is at least $2/3-1/2=1/6$. These pointwise statements are `score_ge` and `two_gain`.

For $0<B=N(b)\le1$ write $r^n=B$, $0<r\le1$. Set $X_y(t)=t+(1-t)y$ and

$$
F_n(r)=\int_0^1 X_r(t)^n\,dt.
$$

`card_pgf` and `integral_share` identify the expected reciprocal rank with the integral of $\prod_{j\ne i}X_{b_j}(t)$. The product appears by taking expectations of $t^{|D\setminus\{i\}|}$. The integral is a finite sum of monomial integrals.

### A loss for putting a blocker on the winning label

At each $0\le t\le1$ the product satisfies

$$
\prod_{j\ne i}X_{b_j}(t)\ge X_r(t)^n + B(1-b_i)(1-t).
$$

Here the normalization uses the failure product of **all** labels, including $i$. Removing label $i$ from the competition has a measurable price if $b_i<1$.

To prove the inequality set $X=X_r(t)$. The supporting inequality

$$
(1-t)r\log(y/r)\le X\log(X_y(t)/X)
$$

follows by applying $\log z\le z-1$ at $z=yX/(rX_y(t))$ and $z=X/X_y(t)$ with weights $(1-t)r$ and $t$. The linear remainders cancel. Summing over $j\ne i$ gives the left side $(1-t)r(-\log b_i)$. Using $\log z\le z-1$ once more on the ratio of products gives a lower bound for the difference of products of $(1-t)r X^{n-1}(1-b_i)$. Since $X\ge r$, this implies the claim (`smooth_point`). Positivity of all $b_j$ follows from $B>0$.

Integrating gives the quantitative result `smooth`. If we put $K=B(1-B)/6$, then

$$
\begin{aligned}
\mathbb E_b\operatorname{score}(A,D)&\ge F_n(r)+B(1-b_i)/2\quad(i\in A),\\
\mathbb E_b\operatorname{score}(A,D)&\ge F_n(r)+K\quad(|A|\ge2).
\end{aligned}
$$

For the second line, singleton blockers $\{j\}$ with $j\ne i$ add at least $B\sum_{j\ne i}(1-b_j)/6$ to the first estimate. Their probabilities are at least $B(1-b_j)$, and $\sum_j(1-b_j)\ge1-B$. This proves `two_response`.

[Arnosti and Ma, Lemma 2](https://www.columbia.edu/~wm2428/papers/prophet_secretary.pdf#page=17) already give an equal-probability optimizer for the auxiliary reciprocal-rank problem at capacity one and fixed empty probability. The omitted label, the costs of deviations and the compatibility of two cuts play separate roles here.

## 4. All optimizers and the rate in the number of items

Averaging the preceding bound over $A$ gives

$$
P(u)\ge(1-u) F_n(r).
$$

Equality is realized by `pivot` and `spread`. A single label $i$ wins with probability $1-u$ and otherwise does not pass. Every other label independently supplies an intermediate value with probability $1-r$. The empty probabilities are exactly $u,B$. All required categorical probabilities can be realized with deterministic prices inside their respective bands.

For the converse put $p_i=1-h_i$ and $\Delta=P(u)-(1-u)F_n(r)$. Theorems `exclusion`, `concentration` and `equalization` give

$$
\begin{aligned}
\Delta&\ge p_i B(1-b_i)/2,\\
\Delta&\ge p_i p_j B(1-B)/6 \quad(i\ne j),\\
\Delta&\ge p_i B(b_j-b_k)^2/24 \quad(j,k\ne i).
\end{aligned}
$$

The first two estimates condition on a specified hit or a specified pair of hits. For the third, replace $b_j,b_k$ by their common geometric mean. The product $B$ is preserved. At every $t$ the change in the pair of factors, before multiplying by the remaining factors, is

$$
t(1-t)(\sqrt{b_j}-\sqrt{b_k})^2.
$$

The remaining factors have product at least $B$. Integration supplies $1/6$ and $(\sqrt{b_j}+\sqrt{b_k})^2\le4$ supplies the remaining factor. These inequalities force a unique active winner label, no blocker at that label, and constant blocker probabilities elsewhere whenever $\Delta=0$, $u<1$ and $0<B<1$. Theorem `equality` proves the equivalence including the converse.

For $0<r<1$ direct integration gives $F_n(r)=(1-r^{n+1})/((n+1)(1-r))$. Theorems `limit_bounds` and `finite_rate` give

$$
0<\frac{(1+B)/2-L(B)}{n+1}
\le F_n(r)-L(B)\le\frac1{n+1}.
$$

For the upper error use $-r\log r\le1-r$ in the formula. For the lower error use $- (1+r)\log r>2(1-r)$, applied at $r$ and at $B$. This strict inequality follows by differentiating $(1+x)\log x-2x$ on $(0,1)$ and using the strict log tangent bound at $1/x$. Thus every finite nondegenerate minimum is strictly above the earlier kernel. `all_horizons` constructs a finite instance within any prescribed positive tolerance of it.

## 5. Two cuts that cannot share their worst case

For lower and upper reward cuts let $u<v$ be their two no-win probabilities. Take three independent masks $h,m,b$ with

$$
N(h)=v,\qquad N(m)=M=u/v,\qquad N(b)=B=q/u.
$$

In order of priority they produce a top value, a middle value, or a low acceptable value. The lower cut sees the union of the top and middle masks as winners. The upper cut sees only the top mask as winners and the union of the other two as blockers. These are precisely `union_response` and `upper_response`.

Let $A$ be the realized top mask and $C$ the realized middle mask. Given $A\ne\varnothing$, name any $i\in A$. For the lower cut, whenever $C$ is nonempty and misses $i$, there are at least two winning labels. This yields the gain $B(1-B)/6$ on that event. For the upper cut, the omission estimate at $i$ supplies a gain at least $MB(1-m_i)/2$ because the blocker failure probability at that label is $m_i b_i$. The quantity $1-m_i$ is exactly the probability that $C$ hits $i$. These two cases account for every nonempty $C$.

For nonnegative weights $a,d$ define

$$
c=\min\{aB(1-B)/6,\ dMB/2\}.
$$

After averaging (`coupled`), the weighted sum exceeds the two finite lower bounds by at least $(1-v)(1-M)c$. Passing to the earlier kernel bounds gives `coupled_limit`.

$$
a[P(u)-R_q(u)]+d[P(v)-R_q(v)]
\ \ge\ (1-v)(1-u/v)c .
$$

This separation stays positive for $0<q<u<v<1$ and positive weights, independently of item count. It also applies to an experiment whose values between the cuts have arbitrary distributions. Only membership in the three acceptable bands affects these two probabilities.

## 6. A finite reward profile

Let $J$ be finite and nonempty. A `Market` stores the per-item no-pass probabilities and the per-item no-win probabilities at each reward cut. Its conditions are that the products are $q,u_j$, that higher cut probabilities contain lower ones coordinatewise, and that equal CDF levels agree. At positive products the last property follows for ordered cuts since strict change of any factor would strictly change the product. Ratios of consecutive coordinates give the conditional failure masks. In Lean `ratio` truncates at one, and `ratio_eq` shows that truncation is inactive for valid inputs. The product identities in `ratio_chain` specialize the coupling to every pair of cuts.

For weights $w_j>0$ put $W=\sum_j w_j$ and $E=\sum_j w_j[P(u_j)-R_q(u_j)]$. Let $C(q,u,v)$ denote the right side of the two-cut inequality for unit weights if $u<v$, and zero otherwise. `aggregate` gives the explicit correction

$$
2W E\ge\sum_{j,k}w_j w_k C(q,u_j,u_k).
$$

For a discrete payoff with acceptable values $x_0<x_1<\cdots<x_m$, the contribution of the bottom acceptable price is $x_0(1-q)$. Each successive increment $x_j-x_{j-1}$ multiplies the chance of reaching $x_j$. This finite identity explains the weighted sum. The theorem covers interior CDF levels, so duplicate cuts may be combined and deterministic boundary terms treated separately.

**Exact criterion.** With $0<q<u_j<1$, the infimum of $E$ over all finite markets of at least two labels is zero if and only if all $u_j$ coincide (`sharp_profile`). The correction proves necessity. Conversely repeat one common cut in the two-band construction and choose the horizon to give tail error below the requested tolerance divided by $W$. This characterizes tightness of the separate kernel bounds at a prescribed profile. It provides a lower bound on the actual multicut minimum. Its exact value for general profiles is unresolved.

## 7. Audit and scope

The [script](../scripts/check.py) enumerates two- and three-label experiments on a dyadic grid of mask failure probabilities $1,1/2,1/4$. For three labels it keeps the cases with dyadic roots at both cuts. Its independent calculation forms the four categorical masses at each label and averages the selected value over explicit permutations. It checks three weighted finite inequalities, all three rigidity estimates and the nondegenerate equality test. Among 6,021 retained cases, 62 attain the nondegenerate first-cut bound. These checks do not enter the Lean proofs.

No cross-study facts are imported. The [audit](../verification/audit.txt) exposes the definitions and theorem types. The finite theorems use $n\ge1$ where the item count is $n+1$. The log formula assumes strictly interior failure products, and its use of $n-1$ in the proof is protected by $n\ge1$. The case of no possible blocker uses `flat_one`. Degenerate winner or blocker probabilities are excluded from the uniqueness claim.

The search reviewed the August 2026 preprint, Bernoulli optimization results, and subsequent indexed work on static thresholds and prophet secretary. It did not establish priority. These notes do not claim a solution of the complete open problem.
