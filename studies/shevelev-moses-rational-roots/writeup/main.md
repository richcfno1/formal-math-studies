# Rational zeros of the Shevelev polynomials

*Technical note accompanying the Lean formalization.*

**Result.** We classify the rational zeros of the polynomial sequence of Shevelev and Moses. The only possibilities are a linear exception and the center of each row indexed by a multiple of four. At each of these points the derivative is positive. The odd indices require an arithmetic restriction on denominators. We obtain it from the primitive leading coefficient and a sum of consecutive squares.

## 1. Classification

Conjecture (4) of Shevelev and Moses [1, p. 2] asks for the indices admitting a rational zero and predicts uniqueness at multiples of four. We use the recurrence in that paper. Its initial values are $P_1=P_2=1$.

**Theorem 1.** For every positive integer $n$ and every rational number $x$, we have $P_n(x)=0$ precisely in the following two cases.

$$n=3,\quad x=-4/3,\qquad\mathrm{or}\qquad 4\mid n,\quad x=-n/2. \qquad (1)$$

In either case $P_n'(x)>0$. Thus every rational zero is simple. The assertion concerns rational points only. A real zero may escape this list. For instance, $P_7$ has odd degree and hence at least one real zero, while (1) excludes all rational zeros of that row.

The two basic examples are $P_3=3X+4$ and $P_4=2X+4$. After translating each row by the integer part of half its index, the exceptional arguments become $-1/3$ and zero. These are the two points to which the proof will return.

## 2. Centered coordinates

Let $D_m(y)=\prod_{i=1}^m(y-i)$ and $L_m(X)=\prod_{i=1}^m(X+i)$. Define $F_0=0$ and, for $m\geq0$, put

$$F_{m+1}=D_m+(y+m)F_m,\qquad T_m=2(y+m)F_m+D_m. \qquad (2)$$

The identification with the journal sequence is

$$P_{2m}(X)=F_m(X+m),\qquad P_{2m+1}(X)=T_m(X+m), \qquad (3)$$

using the first equation for $m>0$. Indeed, writing $E_m=P_{2m}$, (2) gives $E_{m+1}=(X+2m+1)E_m(X+1)+L_m$ and $P_{2m+1}=2(X+2m)E_m+XL_{m-1}$ for $m\geq1$. These are (30) and (31) of [1]. The included proof verifies the defining equations (1) and (2) of [1] directly, and proves uniqueness in characteristic zero.

Two consequences of (2) are particularly useful.

$$2F_{m+1}=T_m+D_m,\quad T_{m+1}=(y+m+1)T_m+2yD_m. \qquad (4)$$

The leading coefficient of $T_m$ is $N=2m+1$ in degree $m$. For $m\geq1$ let $B$ be its next coefficient. In passing from $m$ to $m+1$ the next coefficient increases by $(m+1)N-m(m+1)=(m+1)^2$. This follows by using the sum of the roots of $D_m$ in (4). Since $T_1=3y+1$,

$$B=1^2+\cdots+m^2,\qquad 6B=N m(m+1). \qquad (5)$$

## 3. The arithmetic input

Let $c$ be the gcd of the coefficients of $T_m$. We need $N/c$ squarefree. In fact $N/c=\mathrm{rad}(N)$, the product of the distinct primes of $N$. This is the odd part of the coefficient-content theorem. Its proof is included here.

Use upper triangular factors whose diagonal entries are $y-i-1,y+i$ and whose upper right entry is one. The product in increasing order for $0\leq i<r$ has upper right $F_r$. Modulo a divisor of $N$, reflection about factor $m$ interchanges the diagonal entries and reverses the order. The middle factor has equal diagonal entries. Consequently

$$F_N(y)=D_m(y)T_m(y)\; (\mathrm{mod}\ q),\qquad q\mid N. \qquad (6)$$

The monic factor can be cancelled. Both contents divide $N$ by their leading coefficients.

For a length $r$ with $r^2=0$ in the residue ring, put $a=\prod_{i=0}^{r-1}(y+i)$ and $s=F_r$. For block $k$ starting at $kr$, expansion in the offset gives entries $a-(k+1)w,s+kg,a+kw$ in upper triangular order. Both $w$ and $g$ are multiples of $r$. Inductive multiplication using $w^2=wg=0$ gives

$$a^2 F_{kr}=a^k\left[a\left(ks+\binom{k}{2}g\right)+\binom{k}{3}ws\right]. \qquad (7)$$

This identity will only be needed at odd primes. The monic powers of $a$ have no effect on tests for vanishing.

## 4. Exact divisibility and the denominator

Modulo $r$, (7) tests $F_{kr}=0$ by $kF_r=0$. For an odd prime $p$ dividing $r$, work modulo $pr$ and take $k=p$. Both correction terms vanish if $p>3$, and also for $p=3$ once $3$ divides the content of $F_r$. Thus $pr$ divides all coefficients of $F_{pr}$ exactly when $r$ divides all those of $F_r$.

For the initial step set $p=2d+1$. At $y=-d$ equation (6) gives $F_p(-d)=D_d(-d)^2\ne0$ modulo $p$. The coefficient of $y^7$ in $F_9$ is 84. These supply the upper bounds by induction. For the lower bounds take $r=p^e$ modulo $p^e$ and $k=p$ in (7), gaining one power at a time. Coprime multipliers do not change the test modulo $p^e$. This proves the asserted content formula.

**Lemma 2.** If $T_m(a/b)=0$ in lowest terms with $b>0$, then $b\mid3$.

We may take $m\geq1$. Write $d=N/c$. Clearing denominators after dividing by $c$ gives

$$b^2\mid d a^m+b(B/c)a^{m-1}. \qquad (8)$$

First $b\mid d$ by coprimality. Multiply (8) by six. By (5) the second term becomes a multiple of $bd$, hence of $b^2$. We get $b^2\mid6d$. Writing $d=bu$, squarefreeness gives $\gcd(b,u)=1$. It follows that $b\mid6$. Since $d$ is odd, $b\mid3$ as claimed.

## 5. The nonnegative half-line

The recurrence starts at $T_0=D_0=1$. For $y>0$ we claim

$$T_m(y)>|D_m(y)|\qquad (m\geq1). \qquad (9)$$

For the first step $3y+1>|y-1|$. Suppose (9) holds. If $D_m$ is nonnegative at $y$, then by (4) the next term exceeds $(y+m+1)|D_m|$, which dominates $|D_{m+1}|$.

If $D_m$ is negative, some factor $y-i$ is negative, so $y<m$. In this case (4) gives

$$T_{m+1}>(y+m+1)|D_m|-2y|D_m|=|D_{m+1}|.$$

This finishes the induction. Both $T_m$ and $F_{m+1}$ are strictly positive here, by (4) and the initial values.

At zero the same recurrences specialize to

$$T_m(0)=m!,\qquad D_m(0)=(-1)^m m!,$$

$$2 F_{m+1}(0)=(1+(-1)^m)m!. \qquad (10)$$

There is no central zero in any odd row. In an even row with index $2(m+1)$ the center is a zero precisely for odd $m$. Equivalently, the index is divisible by four. To prove uniqueness we still need to exclude negative arguments of the centered even polynomials.

## 6. Bounds at negative arguments

For $z>0$ the denominator in $U_m(z)=T_m(-z)/D_m(-z)$ never vanishes. Drop the argument in intermediate formulas. By (4) we have $U_0=1$ and

$$(z+m+1)U_{m+1}=2z+(z-m-1)U_m. \qquad (11)$$

For $0<2z\leq1$ induction gives $-1<U_m\leq1$. Indeed the coefficient of $U_m$ in the numerator is negative. The value at $U_m=1$ gives a strict lower bound above $-1$ after division, while substitution of $-1$ gives one.

For $2z>1$ we claim $0<U_m\leq2z$. This holds initially. In (11) the upper bound follows by using $2z$ when the coefficient is nonnegative and zero otherwise. For strict positivity, if $z>m$ the numerator is positive. In the only delicate case $m<z<m+1$ it is at least $2z(z-m)$.

If $z\leq m$, then $m\geq1$. Eliminate the intermediate term, writing $j=m-1$. We obtain

$$(z+j+2)(z+j+1)U_{j+2}=$$

$$2z(2z-1)+(z-j-2)(z-j-1)U_j. \qquad (12)$$

The first term is positive and the second nonnegative. Strong induction proves the claim. In both ranges $U_m>-1$, so (4) excludes every negative zero of $F_{m+1}$. A real zero of $T_m$ must have $0<z\leq1/2$.

## 7. The one remaining candidate

By Lemma 2 a rational zero of $T_m$ has denominator dividing three. Within the interval $-1/2\leq y<0$ this forces $y=-1/3$. We can decide this point for all indices using the sign in (12).

Set $z=1/3$. Then $U_1=0$. The constant term on the right of (12) is strictly negative and the coefficient of $U_j$ is positive. Starting at $j=1$ and advancing by two shows

$$U_{2k+1}<0\quad(k\geq1). \qquad (13)$$

For every even subscript after zero, (11) uses a nonpositive odd term with a negative multiplier. Its numerator is strictly positive. Together with $U_0=1$, this gives exactly one zero, at subscript one.

| $n$ | $m$ | $T_m(0)$ | $3^mT_m(-1/3)$ |
|---|---|---|---|
| 3 | 1 | 1 | 0 |
| 7 | 3 | 6 | 8 |
| 11 | 5 | 120 | 1792 |
| 15 | 7 | 5040 | 725760 |

The positive entries in the last column after the first agree with (13) because $D_m(-1/3)$ is negative at odd $m$. Reversing the translation in (3) sends the unique odd exception to $x=-4/3$. The even centers become $x=-n/2$, proving (1).

## 8. Simplicity

The linear exception has derivative three. To handle all remaining zeros, combine the two successive steps in (2). For every $m\geq0$ this gives

$$F_{m+2}=2yD_m+(y+m+1)(y+m)F_m. \qquad (14)$$

If $m$ is even, then $F_m(0)=0$, including the case $m=0$. Differentiate (14) and evaluate at zero. Equation (10) yields

$$F_{m+2}'(0)=2m!+m(m+1)F_m'(0). \qquad (15)$$

The first value $F_2'(0)=2$ is positive. Induction proves strict positivity at every even subscript of $F$ from two onwards. Translation preserves this derivative at the corresponding center, proving the last assertion of Theorem 1.

As a closed form, divide (15) by $(m+1)!$ and sum over even $m$. For $k\geq1$ the result is

$$P_{4k}'(-2k)=2(2k-1)!\sum_{i=0}^{k-1}\frac{1}{2i+1}. \qquad (16)$$

For instance the first two values are 2 and 16. The formal proof establishes positivity directly from (15) and verifies the summation separately by induction.

## 9. What is verified

The included Lean development begins with the published equations and the existence and uniqueness of their polynomial solution. It includes the full content argument summarized in Sections 3–4. No external theorem about this sequence is assumed.

The theorem **odd_den** uses a finite coefficient expansion with denominators cleared. The arguments of Sections 5–7 are performed over the rationals, which suffice for the question. The same sign inequalities hold over the reals by the displayed algebra. The existential and uniqueness claims are recorded together as **fourth**. The theorem **classification** characterizes the rational points individually. The theorem **simple** proves strict positivity of the derivative at all of them. The exact derivative in (16) follows in **slope**.

The coefficient lemmas establish the common-divisor formula used in the argument. The present question concerns rational roots and requires the separate location argument.

An independent calculation builds 300 rows by exact polynomial division in the original recurrence. It checks the next coefficients in (5), 3,900 translated rational evaluations and the derivatives at the 75 even centers that are zeros. These data illustrate the proof and impose no upper limit on the theorem.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] V. Shevelev and P. J. C. Moses. [On a Sequence of Polynomials with Hypothetically Integer Coefficients](https://math.colgate.edu/~integers/n9/n9.pdf#page=2). INTEGERS 13 (2013), A9. Conjecture (4) and equations (30)–(31).

[2] The same authors. [Preprint, arXiv:1112.5715](https://arxiv.org/abs/1112.5715).

[3] OEIS Foundation. [A174531, coefficient array](https://oeis.org/A174531).
