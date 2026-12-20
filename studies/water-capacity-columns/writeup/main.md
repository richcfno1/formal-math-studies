# Water capacity by column and the signs of its differences

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove the strict increase conjectured by Blecher and Knopfmacher [1] for the total water capacity of columns of random functions. For every exchangeable law on words, we determine the signs of all finite differences, both for the depth distribution and for increasing functions of the depth. For a fixed multiset of letters, one integer determines the entire interval of maximizing columns.

## 1   The random function conjecture

A function from $[n]=\{1,\ldots,n\}$ to itself gives a word of column heights. Water escapes to the left or right. The retained depth above a column is the positive part of the smaller of the two side maxima minus the column height. An empty side has maximum zero. Let $g_n(j)$ be the sum of these depths at column $j$ over all $n^n$ functions.

**Theorem 1.** For $1\leq j,k\leq n$, we have

$$g_n(j)<g_n(k)\ \Longleftrightarrow\ \min(j-1,n-j)<\min(k-1,n-k).$$

This proves the conjecture after Corollary 4.1 in [1]. Here is a direct proof. Count a water cell of elevation $h+1$ when the chosen column has height at most $h$ and both sides contain taller columns. With $a=j-1$ and $b=n-j$ we obtain

$$g_n(j)=\sum_{h=1}^{n-1}h(n^a-h^a)(n^b-h^b).$$

In moving one step to the right, the change in the summand is $h(n-h)(n^{b-1}h^a-n^ah^{b-1})$. For $a<b-1$ it is positive for every $h$. The result follows by reflection. The next sections prove a stronger theorem that also applies with dependencies between columns.

## 2   Exchangeability and a central plateau

Use positions $0,\ldots,N$ from here on. Each word $f$ has heights in $[m]$ and weight $w(f)\geq0$. We assume invariance under every permutation of positions. This covers arbitrary independent identically distributed letters as well as the uniform distribution on the distinct rearrangements of a fixed multiset.

Write $D_i(f)$ for depth at position $i$. For $d\geq1$ and a nondecreasing function $u$ on the nonnegative integers, consider

$$T_d(i)=\sum_{D_i(f)\geq d}w(f),\qquad F(i)=\sum_f w(f)u(D_i(f)).$$

The first is a special case of the second. Dividing by total positive mass gives a probability or expectation. With $u(x)=x$ and unit weights we recover column totals.

For all functions on $[7]$, the column totals are $0,847756,1190700,1286740,1190700,847756,0$. For the 21 distinct rearrangements of two ones and five fours the totals are $0,15,18,18,18,15,0$, so three central columns attain the same maximum. Both sequences are concave. Section 5 explains the length of the plateau.

## 3   Two sides of the distinguished column

Fix a positive threshold $d$. Designate a column as the pivot. Call another column a wall if its height is at least the pivot height plus $d$. Then $D_i\geq d$ exactly when both sides of pivot $i$ contain walls.

Write $W$ for total mass. Let $A_d(r,k)$ be the mass of words with the pivot at position $N$, the first $r$ other columns required to be nonwalls, and the last $k$ other columns required to be walls. The domain is $r+k\leq N$. Exchangeability permits the pivot and the two sets of specified positions to be chosen arbitrarily, subject to disjointness.

**First identity.** By inclusion and exclusion for the two events that one side has no wall,

$$T_d(i)=W+A_d(N,0)-A_d(i,0)-A_d(N-i,0).\qquad (1)$$

For example, swapping the original pivot with the last column keeps all positions strictly to its left in place. Reversal handles the other side.

**Second identity.** When $r+k<N$, classify the first unspecified column by whether it is a wall. In the wall case swap it with the last unspecified column. This gives

$$A_d(r,k)=A_d(r+1,k)+A_d(r,k+1).\qquad (2)$$

Since depths are integers from zero to $m-1$, set $b_d=u(d)-u(d-1)\geq0$. Summing the increments of $u$ yields

$$F(i)=Wu(0)+\sum_{d=1}^{m-1}b_d T_d(i).$$

Put $A(r,k)=\sum_d b_d A_d(r,k)$. Equations (1) and (2) now say that $F(i)=c-A(i,0)-A(N-i,0)$ for a constant $c$, and $A$ satisfies (2).

## 4   All finite differences

Let $\Delta F(i)=F(i+1)-F(i)$. For $k\geq1$ and $i+k\leq N$ put $s=N-i-k$. Repeated use of (2) gives

$$\Delta^k F(i)=(-1)^{k+1} A(i,k)-A(s,k).\qquad (3)$$

Indeed the forward difference of $A(i,k)$ is $-A(i,k+1)$, and shifting the reflected argument down one gives $A(s-1,k)-A(s,k)=A(s-1,k+1)$. Starting with the formula for $F$ proves (3) by induction.

**Theorem 2.** The profile is symmetric. Each positive even-order difference is nonpositive. Each odd-order difference is nonnegative for $i<s$, zero for $i=s$ and nonpositive for $i>s$. All one-sided signs are strict if every word has positive weight and $u$ is nonconstant on the possible depth scale $0,\ldots,m-1$.

For even orders this follows by nonnegativity of $A$. At odd orders with $i<s$, (3) telescopes to

$$\Delta^k F(i)=\sum_{t=i}^{s-1} A(t,k+1).\qquad (4)$$

Reflection handles $i>s$. For strictness choose a $d<m$ with $b_d>0$. A word with pivot height one, each prescribed wall of height $d+1$ and all remaining heights one gives positive mass in every required entry of (2).

Taking the indicator of depth at least $d$ proves the assertions for each $T_d$. In particular, for an exchangeable probability law the depth increases in stochastic order toward the center. At full support the increase is strict at every threshold $1\leq d<m$ for columns of different distances from the nearer end.

## 5   Exact criteria for strictness

Call $q$ attainable if some word of positive weight with some pivot and some threshold $1\leq d<m$ with $b_d>0$ has exactly $q$ walls. Write $Q$ for the set of attainable values. Then

$$A(r,k)>0\ \Longleftrightarrow\ \exists\ q\in Q,\quad k\leq q\leq N-r.\qquad (5)$$

A word contributing positively has this property. Conversely, permute the pivot to the end and place the walls last among the other columns. The weight is unchanged. This realizes the required event for every indicated $r,k$.

For even $k\geq2$, the difference in (3) is strictly negative exactly when some attainable $q$ lies between $k$ and $N-\min(i,s)$ inclusive. For odd $k$ with $i<s$, equation (4) gives strict positivity exactly when $k+1\leq q\leq N-i$ for some attainable $q$.

**Theorem 3.** Let $q_*$ be the least attainable value at least two. The maximizing positions are precisely those satisfying

$$\min(i,N-i)\geq \min\left(\left\lfloor N/2\right\rfloor,N+1-q_*\right).$$

If $q_*$ does not exist, every position is a maximum. Indeed the first difference on the left is positive exactly when $i\leq N-q_*$ and $2i+1<N$. Thereafter the profile stays constant up to the midpoint. Symmetry gives the rest.

For a fixed multiset it suffices to test each pivot and threshold on one arrangement. In the example with two ones and five fours, the only wall count at least two is five. Hence the first maximizing position is $7-5=2$ in zero-based indexing.

## 6   Source and verification

The conjecture in [1] uses the totals for columns starting at 2 and ending at $\lfloor(n+1)/2\rfloor$. Its numerical example uses one-based positions. Reflection therefore sends $j$ to $n+1-j$. The nearby prose uses $n-j$ for this reflection. The assertion about strict increase is unaffected. The generating function for words was studied earlier in [2]. The later paper [3] counts separate reservoirs.

**Formal proof.** `Water.depth` uses actual maxima over positions on the left and right. The function `Water.g` sums depth over every map on $[n]$. The theorem `Water.main` proves the original conjecture via the exchangeable law, and `Water.all_columns` gives Theorem 1. The derivation by individual cells on page one is a second proof.

`Water.strict_transform` proves the strict sign theorem. The exact tests are `Water.even_exact` and `Water.odd_exact`. Theorems `Water.peak_iff` and `Water.plateau` describe maxima for general weights and fixed multisets.

Independent enumeration recovered the seven-column example of [1] and checked 2,470 profiles on 494 multisets. A search through December 19, 2026 found no earlier solution to the stated conjecture. Priority is uncertain.

### References

[1] A. Blecher and A. Knopfmacher. Water capacity of random functions. Contributions to Mathematics 12 (2025), 82–88. [DOI](https://doi.org/10.47443/cm.2025.097) · [Conjecture, p. 86](https://shahindp.com/Contrib_Math/v12/CM25_v12_pp82-88.pdf#page=5).

[2] A. Blecher, C. Brennan and A. Knopfmacher. Capacity of words. Journal of Combinatorial Mathematics and Combinatorial Computing 107 (2018), 249–258. [Journal record](https://combinatorialpress.com/jcmcc/vol107/).

[3] A. Blecher and A. Knopfmacher. Reservoirs in words over the alphabet $[k]$. Online Journal of Analytic Combinatorics 21 (2026), paper 7. [DOI](https://doi.org/10.61091/ojac21-07).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
