# Log-convexity of higher forward differences of A005773

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

**Summary.** Zhao asked whether the fourth forward differences of A005773 are eventually log-convex. LuminaBench [3] established strict log-convexity from the optimal index 3. We recover this result and extend it to all orders. For arbitrary order $k$, we give a sufficient starting index of order $\log(k+2)$. The proof represents the differences as signed trigonometric moments and bounds the quadratic forms of the corresponding two-by-two Hankel matrices from below. This treats odd and even differences simultaneously.

## 1. The problem and the results

Take $A_0=A_1=1$ and define the sequence by

$$(n+1)A_{n+1}=2(n+1)A_n+3(n-1)A_{n-1}\quad(n\geq1).\qquad (1)$$

For any sequence $f$ write $\Delta f_i=f_{i+1}-f_i$. Put $D_{i,k}=\Delta^k A_i$, including $D_{i,0}=A_i$. The sequence in (1) is A005773 [2]. Zhao [1] proved log-balancedness for orders 2 and 3 on the tail starting at 3. Conjecture 1 on p. 8 asks for log-convexity on some positive-index tail of order 4.

**Theorem 1 (LuminaBench [3]).** For $i\geq3$, $D_{i,4}>0$ and

$$D_{i+1,4}^2<D_{i,4}D_{i+2,4}.$$

The weak inequality fails at $i=2$.

**Theorem 2.** Let $j,k$ be nonnegative integers with $k\leq4\cdot2^j$. Then $D_{i,k}>0$ and $D_{i+1,k}^2<D_{i,k}D_{i+2,k}$ for every $i\geq29+3j$.

A direct application of Cauchy–Schwarz would require nonnegative weights. The integral in §2 need not have them. Instead we compare it to a positive weight whose quadratic form we can estimate explicitly. The cost of this comparison falls exponentially as the starting index increases.

## 2. A signed moment representation

Throughout, let $v=\cos^2\theta$, write $X=4v-1$, and define the average

$$L(f)=\frac{2}{\pi}\int_0^{\pi/2} f(\cos^2\theta)\,d\theta.$$

For $n,k\geq0$ we claim

$$D_{n+1,k}=2L\left(v X^n (X-1)^k\right).\qquad (2)$$

To prove it, first observe that the cosine reduction formula gives $M_0=1$ and

$$M_m=L(v^m),\qquad \frac{M_{m+1}}{M_m}=r_m=\frac{2m+1}{2m+2}.\qquad (3)$$

In particular $2L(v)=1$ and $2L(vX)=2$. These match $A_1$ and $A_2$. The index shift in (2) avoids any negative exponent at $A_0$.

For $n\geq0$ differentiate $\sin\theta\cos^3\theta\,X^{n+1}$. The derivative equals

$$\frac{v}{2}\left((n+3)X^{n+2}-2(n+3)X^{n+1}-3(n+1)X^n\right).$$

Indeed the derivative of the initial trigonometric factor is $v(4v-3)$, and $X^2-2X-3=16v(v-1)$. The primitive vanishes at both endpoints, so the integral gives precisely recurrence (1) at index $n+2$ for the proposed moments. Uniqueness proves (2) for $k=0$. Increasing the difference order multiplies the integrand by $X-1$, proving the general case.

The interval $0\leq v\leq1$ contains two possible changes of sign. The factor $X$ is negative below $1/4$, and $X-1$ is negative below $1/2$. Both are positive near $v=1$, where their absolute values attain their maxima of 3 and 2, respectively. The second maximum is attained also at $v=0$.

## 3. A lower bound for positive moments

Let $a,b$ be real, $T(v)=(a+bv)^2$, and $S=a^2+b^2$. For $0\leq v\leq1$, we have $T(v)\leq2S$.

**Lemma 3.** For every nonnegative integer $m$,

$$S\leq24(m+2)^3 L(v^m T(v)).\qquad (4)$$

**Proof.** By (3), $M_m\geq1/(2m+1)$, as is seen by induction from $(2m+3)r_m\geq2m+1$. Expanding the square and using (3) twice gives

$$L(v^m T)=M_m\left((a+b r_m)^2+b^2\sigma_m^2\right),$$

where the variance in the tilted measure is

$$\sigma_m^2=r_m(r_{m+1}-r_m)=\frac{2m+1}{4(m+1)^2(m+2)}\geq\frac{1}{4(m+2)^2}.$$

Since $0\leq r_m\leq1$, the bound $a^2\leq2(a+b r_m)^2+2b^2 r_m^2$ implies

$$S\leq2(a+b r_m)^2+3b^2\leq12(m+2)^2\,\frac{L(v^m T)}{M_m}.$$

Now apply the lower bound on $M_m$ and use $2m+1\leq2(m+2)$ to finish the proof.

For our application it matters that the loss is polynomial in $m$. It is uniform in both coefficients of the linear polynomial, so the test function can be chosen after the moments have been computed. In particular, the estimate still works if $a+b$ is zero, when the square vanishes at the endpoint where the moment weight concentrates.

## 4. Controlling the signed weight

Write $m=4(n+k)+1$ and put

$$w(v)=v\left(\frac{X}{3}\right)^n\left(\frac{X-1}{2}\right)^k.$$

We have on the entire integration range

$$v^m\leq w(v)+2\cdot2^{-n}.\qquad (5)$$

To see this, take first $v\geq5/8$. Then $v+v^2+v^3\geq1$. Multiplying by $1-v$ yields $v^4\leq2v-1$, and $2v-1\leq(4v-1)/3$. Both bases in $w$ are therefore at least $v^4$, giving $v^m\leq w$. For $v\leq5/8$, we have $|X/3|\leq1/2$, $|(X-1)/2|\leq1$ and $v^4\leq1/2$. Hence $|w|$ and $v^m$ are at most $2^{-n}$, proving (5).

Multiplying (5) by $T$ and averaging gives

$$L(v^m T)\leq L(wT)+4\cdot2^{-n}S.$$

Combining with (4), we obtain $L(wT)>0$ for every $S>0$ provided that

$$96(m+2)^3<2^n.\qquad (6)$$

The rescaling factor $3^n2^k$ is positive. Setting $T=1$ proves $D_{n+1,k}>0$. Let $d=D_{n+1,k}$ and $c=D_{n+2,k}$. With $T=(dX-c)^2$, (2) gives

$$0<d^2D_{n+3,k}-2dcD_{n+2,k}+c^2D_{n+1,k}.$$

The right side equals $d(dD_{n+3,k}-c^2)$, which proves strict log-convexity at the indicated triple. This argument establishes strict positivity of the entire quadratic form before selecting a particular test.

## 5. Explicit starting indices

**Proof of Theorem 2.** For $n=28+3j$ and $k\leq4\cdot2^j$, the bound $j+1\leq2^j$ implies

$$m+2=4(n+k)+3\leq131\cdot2^j.$$

Since $96\cdot131^3<2^{28}$, (6) holds. Increasing $n$ by one adds 4 to $m+2$ and doubles the right side of (6). For $u\geq20$ we have $(u+4)^3\leq2u^3$, so the strict comparison persists. Returning to $i=n+1$ proves the assertion.

**Proof of Theorem 1.** With $j=0$, Theorem 2 applies from $i=29$. Recurrence (1) gives the following initial data.

| Index $i$ | $D_{i,4}$ | $D_{i,4}D_{i+2,4}-D_{i+1,4}^2$ |
|---|---|---|
| 2 | 16 | $-20$ |
| 3 | 46 | 135 |
| 4 | 131 | 366 |
| 5 | 376 | 3900 |

For the complete finite check take the first 36 entries of $A$ from (1). For $2\leq i\leq30$ form $D_{i,4}=A_{i+4}-4A_{i+3}+6A_{i+2}-4A_{i+1}+A_i$. All 26 tests of positivity and strict log-convexity from 3 to 28 pass. The negative determinant at 2 excludes any earlier start.

**Verification.** The main declarations include `Zhao.conjecture_one`, `classification` and `all_orders`. Lean checks the integral representation, estimates, and finite table against the recurrence. Independent integer checks cover orders through 512 at starting indices through 300.

### References

[1] F.-Z. Zhao, [The Log-Behavior of Some Sequences Related to a Linear Recurrence Sequence](https://math.colgate.edu/~integers/z100/z100.pdf), INTEGERS 25 (2025), A100, pp. 1, 8.

[2] OEIS Foundation, [A005773](https://oeis.org/A005773).

[3] LuminaBench, [Log-convex fourth differences of the meander numbers](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity), Lean proof and paper, verification dated 2 December 2026.

## Reproducing the examples

From the study directory run `python -B scripts/check.py`. These finite computations are separate from the formal proof.
