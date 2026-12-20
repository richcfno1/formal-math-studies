# The Lyapunov condition for truncated binomial counts

*Technical note accompanying the Lean formalization.*

**Result.** We prove Conjecture 3.3 of Gueganic et al. on generalized Zeckendorf decompositions. The fourth-moment Lyapunov ratio is at most a constant times the reciprocal of the number of bins. Our result includes all real divisors at least one. The main issue is a variance lower bound at the midpoint. An even polynomial of degree six transfers this bound from a complete binomial row to every row retaining at least its lower half.

## 1. The sampling rule

In bin $n$ choose uniformly from subsets of $n$ labelled elements having at most $m_n$ members. Let $X_n$ be the number selected. Writing $m=m_n$ and $w_i=\binom{n}{i}$, the law in equation (3.7) of [1] becomes

$$Z_m=\sum_{i=0}^{m}w_i,\qquad \mathrm{Pr}(X_n=i)=w_i/Z_m \quad(0\leq i\leq m). \qquad (1)$$

We suppress the dependence of $Z_m$ on $n$. Each permitted subset is counted once. Sets of equal size are distinct outcomes, and their sizes are weighted by multiplicity. This matters when an integer has more than one legal decomposition.

**Theorem 1.** For every fixed real $k\geq1$ and $m_n=\lfloor n/k\rfloor$, the Lyapunov condition in Theorem 3.1 of [1] holds with $\delta=2$. In particular this answers the published conjecture for every positive integer $k$.

## 2. Quantitative form of the result

Write $\mu_n=\mathbb{E} X_n$, $V_n=\mathbb{E}(X_n-\mu_n)^2$ and $Q_n=\mathbb{E}(X_n-\mu_n)^4$. With $S_N=\sum_{n=1}^N V_n$, define

$$R_N=\frac{\sum_{n=1}^N Q_n}{S_N^2}. \qquad (2)$$

It suffices to prove eventual positivity of $S_N$ and convergence of $R_N$ to zero. Indeed, the normalizing standard deviation is $\sqrt{S_N}$, whose fourth power is $S_N^2$. Under independence the classical Lyapunov theorem [2] then gives a Gaussian limit for the centered and normalized sum. We formalize the condition itself.

We will establish the following two estimates for arbitrary bin cutoffs $0\leq m_n\leq n$.

**Wide truncation.** Suppose $n\leq 2m_n+1$ for every $n$. Then $R_N\leq6\cdot4096^2/N$ for $N\geq2$.

**Narrow truncation.** Suppose $B,C\geq1$ and $J\geq0$ are fixed. Require $Bm_n\leq(B-1)(n-m_n)$ at all indices, and require $m_n\geq1$, $n\leq C m_n$ for $n\geq J$. Then for $N\geq\max(1,2J)$,

$$R_N\leq16(32B)^4(8BC)^2/N. \qquad (3)$$

The constants are chosen for direct estimates. These bounds allow the cutoffs to vary irregularly within either regime.

## 3. Centering and reflection

For one row write $T_m(f)=\sum_{i=0}^m w_i f(i)$ and $\mu=\mu_n$. A useful recentering bound holds for any real $c$.

$$Q_n Z_m\leq16\,T_m((i-c)^4). \qquad (4)$$

To see this, use $(x-y)^4\leq8(x^4+y^4)$ and the tangent inequality $y^4\leq x^4-4y^3(x-y)$. For the second inequality the difference factors as $(x-y)^2((x+y)^2+2y^2)$. Take $x=i-c$ and $y=\mu-c$. The linear term vanishes on summing, proving (4).

Now assume $n\leq2m+1$. For any nonnegative $f$ symmetric under $i\mapsto n-i$, reflection of the binomial coefficients gives

$$T_n(f)\leq2T_m(f),\qquad Z_n\leq2Z_m. \qquad (5)$$

Indeed each pair meets the retained interval and contributes equally on the two sides. Taking $f=1$ gives the mass bound.

For $z=2i-n$ the full row has centered moments

$$T_n(z^2)/Z_n=n,\qquad T_n(z^4)/Z_n=3n^2-2n,$$

$$T_n(z^6)/Z_n=15n^3-30n^2+16n. \qquad (6)$$

These follow by induction from the row at zero. Pascal’s identity replaces the test function $z^p$ at the next row by $(z-1)^p+(z+1)^p$ at the current row, and doubles the mass.

## 4. A lower bound independent of the center

The function $(z-t)^2$ lacks the symmetry needed for (5). We instead bound it below by a symmetric function whose full average is uniformly positive for every real $t$. Define

$$P(z)=(32n-z^2)(z^2-t^2)^2,\qquad D=32n+t^2.$$

We have $P(z)\leq D^2(z-t)^2$. Indeed

$$D^2-(32n-z^2)(z+t)^2$$

equals the following sum of nonnegative terms.

$$\left(D-\frac{(z+t)^2}{2}\right)^2+\frac{(z-t)^2(z+t)^2}{2}+\frac{(z+t)^4}{4}.$$

Replacing $z,t$ by their absolute values and using the reverse triangle inequality gives

$$P(z)\leq D^2(|z|-|t|)^2\leq D^2(z-t)^2. \qquad (7)$$

For $n\geq2$, formula (6) bounds the normalized fourth moment below by $2n^2$ and the sixth above by $15n^3$. Expanding $P$ therefore yields

$$T_n(P)/Z_n\geq49n^3-60n^2t^2+31nt^4\geq nD^2/128.$$

For the last inequality subtract the right side and divide by $n$. The difference is $\frac{121}{4}(n-t^2)^2+\frac{43}{4}n^2+\frac{95}{128}t^4$. This proves the required uniform lower bound.

## 5. Rows retaining the midpoint

Set $t=2\mu-n$ and $f(i)=(|z|-|t|)^2$. This function is symmetric. The estimates of Section 4 and the reflection bound imply, for $n\geq2$,

$$nZ_n\leq128T_n(f)\leq256T_m(f)\leq1024 V_n Z_m.$$

The final inequality follows from $z-t=2(i-\mu)$. Since $Z_m\leq Z_n$, we obtain $V_n\geq n/1024$. To bound the fourth moment, apply (4) with $c=n/2$, extend the sum to the full row, and use (5) and (6). Thus

$$Q_n Z_m\leq T_n(z^4)\leq3n^2 Z_n\leq6n^2 Z_m. \qquad (8)$$

The small row $n=1$ may be degenerate. Summing from $n=2$ yields $N^2\leq2048S_N+1$. In particular $N^2\leq4096S_N$ for $N\geq2$. The numerator of (2) is at most $6N^3$, proving the first estimate of Section 2.

This argument includes the exact midpoint $m=\lfloor n/2\rfloor$. At this cutoff an estimate based on a fixed geometric ratio between adjacent weights would lose uniformity. The polynomial bound avoids that loss by controlling the spread around every possible center.

## 6. Rows ending below the midpoint

Assume the narrow truncation hypotheses of Section 2. At $i<m$ the adjacent-coefficient relation $w_i(n-i)=w_{i+1}(i+1)$ gives

$$B w_i\leq(B-1)w_{i+1},\qquad Z_m\leq B w_m. \qquad (9)$$

The mass bound follows on summing and dropping the nonnegative endpoint contribution $(B-1)w_0$. Put $d=m-i$. Multiplying the first inequality by $d^4$ and shifting the index gives

$$B T_m(d^4)\leq(B-1)T_m((d+1)^4). \qquad (10)$$

For every $d\geq0$,

$$2(B-1)((d+1)^4-d^4)\leq d^4+(32B)^4. \qquad (11)$$

If $d\leq32B$, the increment is at most $15(32B)^3$ by expansion. For $d>32B$ it is at most $15d^3$. Both bounds give (11). Subtract $(B-1)T_m(d^4)$ in (10) and apply (11) to get $T_m(d^4)\leq(32B)^4 Z_m$. Now (4) at $c=m$ shows that

$$Q_n\leq16(32B)^4. \qquad (12)$$

This remains true when the only admissible subset is empty. The positive lower bound for the variance will use the second hypothesis, which applies only at sufficiently large indices.

## 7. The last two weights

For $n\geq J$ we have $m\geq1$ and $n\leq Cm$. Hence

$$w_m m=w_{m-1}(n-m+1)\leq Cm w_{m-1}.$$

The last two weights are both at least $w_m/C$. At least one of the distances from $\mu$ to $m$ and $m-1$ is at least $1/2$. Its contribution alone, together with (9), gives

$$V_n Z_m\geq w_m/(4C),\qquad V_n\geq1/(4BC). \qquad (13)$$

Consequently $N\leq4BC S_N+J$, so $N\leq8BC S_N$ once $N\geq2J$. Together with (12) this proves (3).

**Application to the conjecture.** With $m=\lfloor n/k\rfloor$ we have $km\leq n<k(m+1)$. If $1\leq k\leq2$, integrality gives $n\leq2m+1$. If $k>2$, choose

$$B=1+\frac{1}{k-2},\qquad C=2k,\qquad J=k.$$

Then $(B-1)k=2B-1$, which gives $Bm\leq(B-1)(n-m)$. When $n\geq k$ we have $m\geq1$ and $n<k(m+1)\leq2km$. Both regimes give eventual bounds of the form $R_N\leq c(k)/N$, proving Theorem 1.

## 8. Checks near the transition

We computed test values by accumulating raw integer moments $s_j=\sum_{i=0}^m w_i i^j$ for $0\leq j\leq4$. For example, the fourth central moment equals

$$\frac{s_4s_0^3-4s_1s_3s_0^2+6s_1^2s_2s_0-3s_1^4}{s_0^4}.$$

The following entries give the ratio (2) rounded to six decimal places. All operations before display used rational arithmetic.

| $k$ | $N=48$ | $N=96$ | $N=192$ |
| --- | --- | --- | --- |
| 1 | 0.080782 | 0.041022 | 0.020671 |
| 2 | 0.101546 | 0.051867 | 0.026264 |
| 2.01 | 0.109961 | 0.054722 | 0.027249 |
| 3 | 0.148601 | 0.079635 | 0.042280 |
| 11 | 0.411353 | 0.188904 | 0.091095 |

For every $0\leq m\leq n\leq192$, the program checked the applicable row bounds, a total of 18,721 pairs. Up to $n=14$ the weights were also recovered by enumerating all 32,767 subsets across these rows. This tests the multiplicity convention in (1) independently of the proof.

The constants in (3) grow as $k$ approaches two from above. The result concerns each fixed $k$ and makes no claim of an optimal constant near the transition.

## 9. The formal statement

The theorem **probability** counts subsets of a given size and divides by the total number of admissible subsets. The function **L** in the Lean development uses a real exponent $2+\delta$ and the square root of the cumulative variance. The theorem **conversion** identifies its specialization at two with (2).

The theorems **wide_rate** and **narrow_rate** handle the general cutoff sequences. The explicit starting indices in Section 2 are used inside their proofs of eventual bounds. The proof of **real_cutoff** obtains a positive constant for each real divisor. The theorem **natural** identifies natural number division with the floor of real division, and **journal** proves Conjecture 3.3 for positive integer divisors.

The result concerns the sampling law in [1], with bin size $n$ as in its preceding Theorem 1.4. The normal limit cited in Section 2 uses the published central limit theorem separately.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] A. Gueganic, G. Carty, Y. H. Kim, S. J. Miller, A. Shubina, S. Sweitzer, E. Winsor and J. Yang. [Limiting Distributions in Generalized Zeckendorf Decompositions](https://www.fq.math.ca/Papers/57-2/miller02162019.pdf#page=10). The Fibonacci Quarterly 57 (2019), 109–125. Conjecture 3.3, p. 118.

[2] Same article, [Theorem 3.1 and the Lyapunov condition](https://www.fq.math.ca/Papers/57-2/miller02162019.pdf#page=6), p. 114.

[3] Same authors. [Preprint, arXiv:1810.03053](https://arxiv.org/abs/1810.03053).
