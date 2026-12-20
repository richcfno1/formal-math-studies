# Real roots of up-down polynomials with one block of zeros

*Technical note accompanying the Lean formalization.*

**Result.** Two conjectures of Shevelev concern rationality and real-rootedness of up-down polynomials. We give infinitely many polynomials that contradict both assertions at once. For a binary index consisting of a leading one, a block of zeros and a final run of ones, we classify all real zeros. A transition at gap lengths eight and ten follows from rational upper bounds on the logarithm of a product. The permutation counts and root arguments are verified in Lean.

## 1. A family of simultaneous counterexamples

For a permutation of $1,\ldots,n$, replace each ascent by a one and each descent by a zero. Read the resulting word in base two, left to right, to obtain its index. For fixed $k$, denote by $P_k(n)$ the number of permutations of index $k$ whenever $k<2^{n-1}$. Shevelev [1] studies the polynomial extension in $n$ and conjectures on p. 33 that all its real roots are rational. He also conjectures, for $k\geq1$, that all roots are real exactly when the binary expansion of $k$ has fewer than two zeros. Leading padding does not enter this test.

Write $k=k(r,d)$ for the integer with binary expansion $10^d1^r$, with exponents denoting repetition and $r,d$ nonnegative. Thus $k=2^{r+d}+2^r-1$. Put $m=r+d+1$.

**Theorem 1.** For this family $P_k$ splits over the reals precisely in the following cases.

$$ d\leq1 \quad\mathrm{or}\quad d=2,\ r\geq3. \qquad (1)$$

For $d=2$ the roots, with multiplicity, are $1,\ldots,r$, then $m$, and the roots of

$$ x^2-rx+2=0. \qquad (2)$$

At $r=4$ we get $k=79$ with real roots $1,2,3,4,7$ and $2\pm\sqrt{2}$. Every $r\geq4$ gives another simultaneous counterexample. We prove a stronger classification of the distinct real roots in Section 3.

## 2. Counting permutations and factoring the polynomial

Read the letters of each permutation from right to left, numbering them from one. A descent at position $i$ in this order is exactly bit $i-1$ of the index. In particular the descent set for our index is

$$ I=\{1,\ldots,r\}\cup\{m\}. $$

The reversed order makes the connection with descent polynomials transparent. We give the counting argument to fix the orientation of every bit. The general cutting recursion also appears in [2, Eq. (4)]. Bounds on the moduli of roots of descent polynomials are studied in [3].

Let $A(n,r)$ count permutations with descent set precisely $\{1,\ldots,r\}$, where $0\leq r<n$. For $r=0$ there is a unique increasing permutation. When $r>0$, choose the first $r$ letters, arrange them in decreasing order and sort the remaining letters increasingly. The only undecided comparison is at the cut. Hence $A(n,r)+A(n,r-1)=\binom{n}{r}$. Induction and Pascal’s rule give $A(n,r)=\binom{n-1}{r}$.

For $n>m$ choose the first $m$ letters. Prescribe the first $r$ descents and no others inside the prefix, and sort the suffix increasingly. Cutting and concatenating are inverse operations. Subtract the count with an ascent at the cut to get

$$ P_k(n)=\binom{n}{m}\binom{m-1}{r}-\binom{n-1}{r}. \qquad (3)$$

Define the polynomial $U$ and positive constant $M$ by

$$ U(x)=x\prod_{j=1}^d(x-r-j),\qquad M=m\,d!. $$

Expansion of the falling factorials in (3) yields

$$ P_k(x)=\frac{1}{r!\,M}\left(\prod_{i=1}^r(x-i)\right)(U(x)-M). \qquad (4)$$

Agreement at all $n>m$ ensures uniqueness. The extra factor $U-M$ is monic with integer coefficients, so every rational root is integral. We have $U(m)=M$. When $d=2$, division by $x-m$ gives (2). For $r=3$ its roots $1,2$ repeat earlier roots. For $r\geq4$ the roots lie in $(0,1)$ and $(r-1,r)$ and hence are irrational.

## 3. Real zeros for all gap lengths

**Theorem 2.** Besides the roots $1,\ldots,r$ contributed by the first product in (4), the factor $U-M$ has the root $m$ and exactly the additional distinct real roots listed below. The exceptional pair $1,2$ is included to indicate the overlap.

| Condition | Parameter range | Additional roots |
|---|---|---|
| $d=0$ | all $r$ | none |
| $d$ odd | all $r$ | one in $[-1,0)$ |
| $d>0$ even | $r\leq1$ | none |
| $d>0$ even | $r=2,\ d\leq8$ | none |
| $d$ even | $r=2,\ d\geq10$ | two in $(0,1)$ |
| $d>0$ even | $r\geq3$ | two, as below |

In the last row the roots are $1,2$ for $(r,d)=(3,2)$, and otherwise one each in $(0,1)$ and $(r-1,r)$. For odd $d$ the root is $-1$ exactly if $r=0$ or $d=1$. All additional roots in the open unit intervals are irrational.

**Right of the gap.** For $0\leq t\leq d$ we have

$$ \left|\prod_{i=0}^{d-1}(t-i)\right|\leq d!. $$

Induct on $d$ starting at zero. In passing to $d+1$, for $t\leq d$ the new factor has absolute value at most $d$. On $[d,d+1]$ the product is nonnegative and increasing to $(d+1)!$. Taking $t=x-r-1$ excludes every $r+1\leq x<m$ from $U(x)=M$. Above $m$ the product is strictly increasing.

**Negative axis.** Put $H(x)=x(r+1-x)\cdots(r+d-x)$, so $U=(-1)^dH$. On $x\leq0$, $H$ increases strictly from negative values to zero. Even $d$ has no such solutions. For odd $d$, $-H(-1)\geq M$ with equality exactly as claimed. Indeed the two quantities agree at $d=1$. Adding a factor multiplies the left side by $r+d+2$, and the right side by $(d+1)(m+1)/m\leq d+2$, with strict inequality when $r>0$. Continuity proves the assertion.

## 4. The transition for positive even gaps

On $0<x<r+1$ all factors of $H$ are positive. Only even $d$ can contribute here. For $d=0$ we have $U=x$. Suppose henceforth that $d\geq2$ is even. At any interior point $y$ the inequality $\log t\leq t-1$ on the individual factor ratios gives

$$ \log H(x)-\log H(y)\leq (x-y)G(y),\qquad G(y)=\frac{1}{y}-\sum_{j=1}^d\frac{1}{r+j-y}. \qquad (5)$$

The inequality is strict if $x\neq y$. Three level crossings would force opposite strict signs for $G$ at the middle crossing.

For $x\geq r$ in the interval, $H(x)\leq x\,d!<M$. If $0<x\leq1$ and $r\leq x+1$, then $H(x)\leq x(d+1)!<M$ for $r>0$. These bounds settle $r\leq1$ and give $H(1)<M$ for $r=2$.

Now let $r=2$ and $d=2,4,6,8$. The following rational choices certify $H(x)<M$ throughout $(0,3)$. In each row one checks (6) by substitution, using the endpoint that maximizes the linear function.

$$ \max\{-yG(y),(3-y)G(y)\}<1-H(y)/M\leq\log(M/H(y)). \qquad (6)$$

| $d$ | $y$ | Maximizing endpoint |
|---|---|---|
| 2 | 1 | 3 |
| 4 | 1 | 0 |
| 6 | $3/4$ | 0 |
| 8 | $61/100$ | 0 |

For $d=10$ we find $H(1/2)/M=572033/524288>1$. This persists because each new factor at $1/2$ exceeds $d+2$. Continuity gives two crossings separated by $1/2$.

For $r\geq3$ and $d=2$, the values $H(1)=r(r+1)$ and $H(r-1)=6(r-1)$ are at least $2(r+3)$, with equality only at $r=3$. The new factor at each of these points is at least $d+2$, strictly exceeding the growth factor of $M$. Since $H(0)=0$ and $H(r)<M$, this proves the last row of Theorem 2, with the equality case supplied by (2).

## 5. A test for complete real-rootedness

We finish Theorem 1 without needing multiplicity estimates for the roots in Theorem 2. The factors for $d=0,1$ split by the root $m$ and the negative root when $d=1$. Formula (2) settles $d=2$.

Let $d\geq3$. If $U-M$ splits, every root $t$, counted with multiplicity, lies outside $[a,a+2]$ where $a=r+1$, by the product bound in Section 3. Thus

$$ 0<(a-t)(a+2-t)<(a+1-t)^2. $$

Multiplying over the nonempty multiset of roots gives a strict inequality. Yet the three evaluations of the monic polynomial $U-M$ at $a,a+1,a+2$ are all $-M$, so both products equal $M^2$. This contradiction completes the proof.

## 6. Verification and scope

The Lean predicate `IsUp` compares polynomial evaluations with the cardinalities of finite sets of permutations for every admissible length. The elements are stored in reverse order and numbered from zero. Horizontal shifts of the alphabet preserve every comparison. The proof of `family` derives (4) from actual permutations. Theorems `alone`, `odd_gap`, `threshold`, `large` and `boundary` cover Theorem 2. Theorems `index_classification` and `unbounded` give (1) and arbitrarily large counterexamples.

The final statements `Up.conjecture_one` and `Up.conjecture_two` negate both conjectures in [1, Section 11, items 1 and 2]. The full classification is confined to $10^d1^r$.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] V. Shevelev. [The number of permutations with prescribed up-down structure as a function of two variables](https://math.colgate.edu/~integers/m1/m1.pdf#page=33). INTEGERS 12 (2012), A1, pp. 1–2, 33.

[2] A. Diaz-Lopez, P. E. Harris, E. Insko, M. Omar and B. E. Sagan. [Descent polynomials](https://arxiv.org/abs/1710.11033). Discrete Math. 342 (2019), 1674–1686.

[3] P. Jiradilok and T. McConville. [Roots of descent polynomials and an algebraic inequality on hook lengths](https://doi.org/10.37236/10753). Electron. J. Combin. 30 (2023), P4.41.
