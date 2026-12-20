# Convergence of partial complements and transposable dispersions

*Technical note accompanying the Lean formalization.*

**Result.** We prove Kimberling and Brown’s conjecture that even iterates of the first partial complement converge to a rank sequence or a left limit of rank sequences. Every coordinate stabilizes in a number of iterations at most linear in its index. We determine the odd limit, classify the two-cycles, and settle the four auxiliary conjectures proposed in the same paper. Three of the four fail. A comparison of two integer sums decides how a pair of stable prefixes can be extended.

## 1. The map and its limits

Let $R$ consist of strictly increasing sequences of positive integers starting with $r(0)=1$ and omitting infinitely many integers. Write $r^*(h)$ for the $h$-th omitted positive integer, counting from one. The first partial complement, with the initial 1 included, is the sequence

$$ (Tr)(0)=1,\qquad (Tr)(j+1)=r^*((Tr)(j)). \qquad (1)$$

For $\theta>0$ put

$$ r_\theta(n)=n+1+\sum_{k=1}^n\lfloor k\theta\rfloor,\qquad r_{\theta-}(n)=1+\sum_{k=1}^n\lceil k\theta\rceil. \qquad (2)$$

**Theorem 1.** Given $r\in R$, there is a $\theta>0$ such that $T^{2m}r$ and $T^{2m+1}r$ converge, respectively, to a pair $(p,q)$ of one of the forms

$$ (r_\theta,r_{(1/\theta)-}),\qquad (r_{\theta-},r_{1/\theta}). $$

In fact $(T^{2m}r)(n)=p(n)$ whenever $m\geq n r(1)$, and $(T^{2m+1}r)(n)=q(n)$ whenever $m\geq n(Tr)(1)$. Also $Tp=q$ and $Tq=p$. This proves Conjecture 5.5 of [1] and gives all fixed points of $T^2$.

## 2. The crossing test

The first formula in (2) is [1, (14)]. It counts pairs $(h,k)$ of nonnegative integers with $h+k\theta\leq n\theta$. The second formula is the left limit in [1, (25)]. Indeed for each fixed $k>0$, $\lfloor kz\rfloor$ equals $\lceil k\theta\rceil-1$ for $z$ sufficiently close to $\theta$ from below. Equation (26) in [1] uses the reciprocal parameter on its right side. The formula there for input $c/d$ computes the left limit at $d/c$. Our convention throughout is (25).

For a sequence $r$ define the gaps and their prefix sums by

$$ d_i=r(i+1)-r(i)-1,\qquad D_i=\sum_{x<i}d_x,\qquad r(i)=i+1+D_i. $$

Let $s=Tr$ and similarly define $e_j,E_j$. The map preserves $R$. In fact $r^*(h)>h$ and $s$ omits every term of $r$ after the first. Our main tool is

$$ i<e_j\quad\Longleftrightarrow\quad D_{i+1}\leq j+E_j. \qquad (3)$$

To see this, the number of terms of $r$ strictly below $s(j+1)$ is exactly $s(j+1)-s(j)=e_j+1$, by (1). Thus $i<e_j$ means $r(i+1)<s(j+1)$. The number of omitted positive integers below $r(i+1)$ is $D_{i+1}$. Hence we need $D_{i+1}<s(j)$, as asserted.

Rule (3) determines $e$ uniquely from $d$. Once the first $j$ terms of $e$ are known, the right side tests every threshold for $e_j$. It also makes $e$ weakly increasing. The first $j$ gaps of $s$ vanish exactly when $j\leq d_0$, by induction. Applying (3) to $s$ at $j=0$ tests whether $i$ is smaller than the first gap of $Ts$ by asking if $E_{i+1}=0$. This happens precisely for $i<d_0$, so $T^2$ preserves the first gap.

For example, if $r$ starts $1,3,4,7,11$, its omitted positives start $2,5,6,8,9$. Successive indices $1,2,5$ give $s$ starting $1,2,5,9$. Here $d_0=1$ and only the first gap of $s$ vanishes.

## 3. Rectangles of completed entries

Write $d^m,e^m$ for the gaps after $2m,2m+1$ applications. For any pair of gap sequences $d,e$ call a rectangle of dimensions $i,j$ admissible if the following conditions hold for $0\leq x<i$, $0\leq y<j$. Bounds with only one index are imposed even when the other dimension is zero.

$$ d_x\leq j,\quad e_y\leq i,\quad y<d_x\ \Longleftrightarrow\ e_y\leq x,\quad D_i+E_j=ij. $$

$$ d_xe_y<(x+1)(y+1),\quad i d_x<(x+1)(j+1),\quad j e_y<(y+1)(i+1). \qquad (4)$$

The two families divide the cells into complementary regions. The last two inequalities in (4) control products on the boundary. All conditions are invariant under swapping the axes and the families.

**Lemma 2.** If $D_i\leq E_j$ then $(i+1)d_x<(x+1)(j+1)$ for every $x<i$. Consequently, assigning $d_i=j$ gives an admissible rectangle of dimensions $i+1,j$.

Suppose to the contrary that $(i+1)d_x\geq(x+1)(j+1)$. For all $k<i$ one then has

$$ (k+1)(j+1)<(i+1)(d_k+1). \qquad (5)$$

This is immediate when $d_k=j$. Otherwise, $e_{d_k}\geq k+1$ by the cell condition. The strict product bound gives $d_x(k+1)<(x+1)(d_k+1)$, proving (5).

Pair $k$ with $i-1-k$. The two instances of (5) imply $d_k+d_{i-1-k}\geq j$. The inequality is strict at $k=x$ by the assumed violation and (5) at its partner. Summation yields $2D_i>ij$, a contradiction. To extend, use the proved inequality as the new boundary bound. Old boundary products cover the new row, and the area increases by $j$.

## 4. Stabilization one coordinate at a time

At stage $i+j$, maintain an admissible rectangle whose entries are the common prefixes $d_x$ for $x<i$ and $e_y$ for $y<j$ of all the sequences $d^m,e^m$ with $m\geq i+j$. Require also $d_i^m\geq j$ and $e_j^m\geq i$ for those $m$. The empty rectangle satisfies these requirements.

Write $D=D_i$ and $E=E_j$ for the completed sums. The two successive applications of (3) give

$$ i<e_j^m\ \Longleftrightarrow\ D+d_i^m\leq j+E, $$

$$ j<d_i^{m+1}\ \Longleftrightarrow\ E+e_j^m\leq i+D. \qquad (6)$$

If $D<E$, the second test fails, so $d_i^{m+1}=j$. At the next stage the first test then succeeds. Thus for every $m\geq i+j+1$ we have $d_i^m=j$ and $e_j^m\geq i+1$. Extend the row prefix by Lemma 2. Monotonicity of $d^m$ for $m\geq1$ gives $d_{i+1}^m\geq j$ as required.

If $D>E$, the first test fails, giving $e_j^m=i$. Now the second succeeds. Extend the column prefix by the symmetric lemma, using monotonicity of $e^m$.

If $D=E$, the tests say

$$ d_i^m>j\ \Longleftrightarrow\ e_j^m=i\ \Longleftrightarrow\ d_i^{m+1}>j. $$

Thus the choice at the current stage persists indefinitely. Extend the column prefix when $d_i^m>j$, and the row prefix otherwise. Lemma 2 is available in both directions.

By induction, for every $m$ there is such a rectangle with $i+j=m$. The procedure uses the original sequence only through its actual iterates in the tie case.

## 5. A linear time bound and a common slope

Put $K=d_0^0$. For every rectangle constructed above,

$$ j<(K+1)(i+1). \qquad (7)$$

If $j\leq K$ this is immediate. Otherwise $i>0$ since the first gap stays $K$ and the lower bound at the next position would fail at $i=0$. The completed entry $d_0=K$ implies $e_K\geq1$. Now use the last bound in (4). Exchanging the two sides gives $i<(e_0^0+1)(j+1)$.

Whenever $m\geq(K+2)(x+1)$, the relation $m=i+j$ and (7) force $x<i$. Thus the even gap at index $x$ has stabilized. Both prefixes grow without bound. Summing stabilized gaps proves the time bounds in Theorem 1 because $K+2=r(1)$ and $e_0^0+2=(Tr)(1)$.

Let $d,e$ now denote the full stabilized sequences. We have the cell condition and the strict product inequality for every pair $x,y$. Taking $y=d_z$ gives $e_y\geq z+1$, so

$$ \frac{d_x}{x+1}<\frac{d_z+1}{z+1}\qquad(x,z\geq0). \qquad (8)$$

Let $\theta$ be the supremum of the left sides. It is finite and positive, since $d_{e_0}>0$. We have $d_x\leq(x+1)\theta\leq d_x+1$ for every $x$.

If every upper bound is strict, then $d_x=\lfloor(x+1)\theta\rfloor$. Otherwise some upper endpoint equals the supremum. By (8) no lower endpoint can equal it, so $d_x=\lceil(x+1)\theta\rceil-1$ for all $x$. This proves the two alternatives for the even limit, including a consistent choice at all rational ties.

## 6. Identification of the cycle

Call $d,e$ dual when the cell equivalence and the first product inequality in (4) hold everywhere. Duality is symmetric. We show directly that it implies (3).

If $i<e_j$ then $d_i\leq j$ and $(i+1)d_x<(x+1)(j+1)$ for every $x$. Pairing $x$ with $i-1-x$ for $x<i$ gives $2D_i\leq ij$. Conversely, when $j<d_i$, the product test with $e_{d_x}\geq x+1$ gives

$$ (x+1)(j+1)<(i+1)(d_x+1). $$

The same pairing now gives $2D_i\geq ij$. Swapping the axes yields bounds for $E_j$ in the opposite direction. Hence if $i<e_j$ then $D_{i+1}=D_i+d_i\leq E_j+j$. If $i\geq e_j$, then $j<d_i$ and $D_{i+1}>E_j+j$. This proves (3).

The sequence reconstructed from $d$ belongs to $R$. Indeed $d_{e_j}>j$ supplies arbitrarily large gaps. By uniqueness in (3), its first partial complement has gaps $e$. Interchanging the roles gives the return map.

In particular, the following families are dual.

$$ d_x=\lfloor(x+1)\theta\rfloor,\qquad e_y=\lceil(y+1)/\theta\rceil-1. $$

The cell condition on either side means $y+1\leq(x+1)\theta$. The product inequality follows from $d_x\leq(x+1)\theta$ and $e_y<(y+1)/\theta$. Swap and invert $\theta$ to get the other pair. This proves all cycle assertions of Theorem 1. The odd limit is forced by the even one. If $T^2r=r$, the even orbit is constant, proving the converse classification.

## 7. The four proposed prefix claims

Write $r\equiv_n s$ for agreement through coordinate $n$. Whenever $r\equiv_n s$ and $(Ts)(k)$ lies strictly below both next values, we have $Tr\equiv_k Ts$ by (1), since the missing numbers coincide through $(Ts)(k)$.

Set $s=r_\theta$ and $J=\lfloor(n+1)\theta\rfloor$. For this sequence duality gives

$$ (Ts)(k)<s(n+1)\quad\Longleftrightarrow\quad k\leq J. \qquad (9)$$

For $k>0$, the left side is equivalent to $e_{k-1}\leq n$ by counting terms below $(Ts)(k)$. This means $k-1<d_n$. At zero it is immediate. If $r(n+1)\geq s(n+1)$ and $r\equiv_n s$, this proves Conjecture 5.1, even for any real $\theta>0$.

**Conjectures 5.2 and 5.3.** Use $n=1$ and let $W(a,b,c)$ have first gaps $a,b,c$, followed by $d_i=i$ for $i\geq3$. Each witness is in $R$.

| Claim | Input $r$ and slope | $(Tr)(2)$ and $(Ts)(2)$ |
|---|---|---|
| 5.2 | $W(1,0,2),\quad\theta=1$ | $5,\quad4$ |
| 5.3 | $W(0,0,2),\quad\theta=1/2$ | $8,\quad7$ |

In the first row $r$ begins $1,3,4$ against $1,3,6$. The predicted output is $4-1=3$. In the second row the beginnings are $1,2,3$ and $1,2,4$, with predicted output $7$. Both claims fail.

When $\theta\geq1$, the assertion of 5.3 does hold. The gaps of $s$ exceed the corresponding gaps of $Ts$ by at least one. Thus $(Ts)(n+1)\leq s(n+1)-(n+1)<r(n+1)$ when the input is one short at $n+1$ and $n\geq1$. This gives agreement through $n+1$.

## 8. An exact replacement for Conjecture 5.4

For $z\in R$ with $z\equiv_J Ts$, the precise condition is

$$ Tz\equiv_{n+1}s\quad\Longleftrightarrow\quad z(J+1)>s(n+1). \qquad (10)$$

By (9) and disjointness after the initial term, $(Ts)(J+1)>s(n+1)$. Since $T^2s=s$, prefix agreement gives sufficiency. For necessity, if $Tz$ agrees that far, its gap of index $n$ equals $J$. Exactly $J+1$ entries of $z$ lie below $(Tz)(n+1)=s(n+1)$ and none equals this number. This proves (10).

The proposed weakly increasing differences do not ensure (10). Take $\theta=1,n=1,J=2$ and $z=W(0,1,1)$. This begins $1,2,4,6,10$ and agrees with $Ts$ through 2. Its differences are weakly increasing, yet $(Tz)(2)=7$ and $s(2)=6$. Thus the auxiliary claims cannot justify the proposed argument for 5.5.

## 9. Verification

The Lean development defines the omitted sequence by `Nat.nth` on the complement in the natural numbers, so the zeroth term is zero. Positive indices in (1) have their journal meaning. The theorem `Dispersion.convergence` proves Conjecture 5.5 in the product topology. The separate results `R.even_stable`, `R.odd_stable`, `R.shape` and `fixed_iff` include the bounds and classification. The theorem `left_limit` verifies the left-hand convention in (2). The statements and outcomes for 5.1 through 5.4 appear in `Brown.lean`.

An independent program verifies the three examples, 200 rational cycle tests and the prefix bounds for 128 initial sequences.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### Reference

[1] C. Kimberling and J. E. Brown, [Partial Complements and Transposable Dispersions](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=20), Journal of Integer Sequences 7 (2004), Article 04.1.6, pp. 1–22. See especially (14), (25), (26) and Conjectures 5.1–5.5 on pp. 20–21.
