# The content of the Shevelev polynomials

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Shevelev and Moses proved integrality for a recursively defined polynomial sequence. They left open the common divisor of its coefficients. We compute it for every positive index. The proof uses a reflection of an upper triangular matrix product and a formula for its first-order change under block translation. This gives a separate test for each prime power, including the exceptional first lift at three.

## 1   The coefficient question

Write $P_n$ for the polynomials of [1, p. 2]. The content $c(f)$ is the nonnegative gcd of all coefficients of $f$ in the ordinary power basis, constant term included. For example,

$$P_9=9X^4+174X^3+1323X^2+4614X+6144.$$

The leading coefficient allows a common divisor of nine. The coefficient 174 rules this out, and the actual content is three.

**Theorem 1.** For $n\geq 1$, the recurrence has a unique polynomial solution on positive indices over the rationals. Its terms are integral and

$$c(P_n)=n/\mathrm{rad}(n),\qquad \mathrm{rad}(n)=\prod_{p\mid n}p. \qquad (1)$$

Here and below $p$ denotes a prime. This proves the outstanding clause of Conjecture (1) in [1]. In particular, primitive polynomials occur exactly at squarefree indices. For example, $X^2-X$ takes even values at all integers but has content one. This distinction matters in using the congruence of values in [1, Proposition 11].

## 2   An integral model for the recurrence

Set $L_m=\prod_{i=1}^m(X+i)$. In the following two equations a superscript $+$ means translation of the argument by one. The initial terms are $P_1=P_2=1$. For $n\geq 2$, [1, equations (1) and (2)] prescribes, in order of odd and even parity,

$$4(2X+n)P_{n+1}=2(X+n)P_n+(2X+n)P_n^+ +(4X+n)L_m,$$

$$4P_{n+1}=4(X+n)P_n+2(2X+n+1)P_n^+ +(4X+n)L_m,$$

where $n=2m+1$ and $n=2m+2$, respectively. Each left multiplier is nonzero, so the initial terms force uniqueness.

For indeterminates $x,y$ define the following ordered product with factors indexed from zero. The empty product is the identity.

$$M_r=\prod_{i=0}^{r-1}[(x-i-1)e_{11}+e_{12}+(y+i)e_{22}]. \qquad (2)$$

Here the $e_{ij}$ are matrix units. Denote the diagonal entries by $D_r(x),B_r(y)$ and the upper right by $S_r(x,y)$. Put $F_r(x)=S_r(x,x)$. The last factor gives

$$S_{r+1}(x,y)=D_r(x)+(y+r)S_r(x,y). \qquad (3)$$

Define $E_m(X)=F_m(X+m)$ and

$$O_m(X)=2(X+2m)E_m(X)+D_m(X+m). \qquad (4)$$

We will prove $P_{2m}=E_m$ for $m\geq1$ and $P_{2m+1}=O_m$ for $m\geq0$. In particular all divisions in the defining recurrence are exact in the integer polynomial ring.

## 3   Checking the model

Reversing the factors in the scalar product gives $D_m(X+m)=B_m(X)$. Thus (3) yields

$$E_{m+1}=(X+2m+1)E_m^+ +L_m. \qquad (5)$$

This agrees with equation (30) in [1]. To verify both original equations directly, first observe that

$$(2X+2m+3)E_{m+1}^+=2(X+2m+2)E_{m+1}-(m+1)L_m. \qquad (6)$$

For $m=0$ use $E_1=1$. In the induction step expand both new terms by (5). The two terms involving earlier $E$ reduce by (6) at $X+1$, multiplied by $X+2m+4$. The remaining terms cancel using $L_{m+1}=(X+1)L_m^+$ and $L_{m+1}^+=(X+m+2)L_m^+$.

By (4), $O_{m+1}=2(X+2m+2)E_{m+1}+XL_m$. This and (6) give the even equation. For the odd equation use

$$(2X+2m+1)E_{m+1}=(X+2m+1)O_m+XL_m,$$

$$2E_{m+1}=O_m^++L_m. \qquad (7)$$

The first follows by inserting (5) and then (6) with index $m-1$ when $m>0$. At zero it follows directly. The second is immediate from (4) and (5). Twice the first identity plus $2X+2m+1$ times the second gives the required equation. Since $O_0=E_1=1$, the verification is complete.

## 4   Reflection reduces the odd indices

Translation by an integer preserves content, since both it and its inverse preserve coefficient divisibility. Hence $c(E_m)=c(F_m)$. We claim that $c(O_m)=c(F_{2m+1})$ as well.

For $r>0$ the top coefficient of $F_r$ in degree $r-1$ is $r$, by (3) and monicity of $D_{r-1}$. The coefficient of $X^m$ in (4) is $2m+1$. Thus both contents in the claim divide $2m+1$. Fix any divisor $q>1$ of that number and work modulo $q$ throughout this paragraph. Write $y=X+m$ and evaluate the two arguments of (2) at $y$. The change of index $i\mapsto 2m-i$ swaps the two diagonal entries of each factor. On upper triangular matrices, swapping the diagonal entries and retaining the upper right reverses the order of multiplication.

The central factor has equal diagonal entries $y+m$. If the first $m$ factors have entries $D,S,B$, the last $m$ have entries $B,S,D$. Multiplication gives

$$F_{2m+1}(y)=D[D+2(y+m)S]=D_m(y)O_m(X). \qquad (8)$$

For clarity, the upper right after the first $m+1$ factors is $D+(y+m)S$. Appending the remaining factors gives $D(y+m)S+[D+(y+m)S]D$, as in (8).

A monic factor preserves nonvanishing over any nonzero coefficient ring, by the highest nonzero term of the other factor. Thus reduction to zero is equivalent on the two sides after removing $D_m(y)$. Testing all $q$ proves the claim. This argument also works at $m=0$, when both contents are one.

## 5   A block formula over rings

Fix $n\geq1$ in a commutative ring in which $n^2=0$, with integers interpreted as scalars. Set $a=B_n(x)$ and $s=F_n(x)$. For a block of length $n$ starting at $kn$, the entries of the product in (2) with both arguments $x$ are

$$a-(k+1)w,\qquad s+kg,\qquad a+kw, \qquad (9)$$

in the order upper left, upper right, lower right. Here $w,g$ are multiples of $n$. Indeed each entry is a polynomial in the offset $kn$, so all terms of degree two and above vanish. The lower right is $B_n(x+kn)$. The upper left is $D_n(x-kn)=B_n(x-(k+1)n)$, giving the same slope with opposite sign.

**Lemma 2.** For every $k\geq0$ the product of $k$ blocks satisfies

$$a^2F_{kn}=a^k\left[a\left(ks+\binom{k}{2}g\right)+\binom{k}{3}ws\right]. \qquad (10)$$

To see this, first multiply the upper left entries in (9). Since $w^2=0$,

$$aD_{kn}=a^k\left[a-\binom{k+1}{2}w\right].$$

For the upper right use $F_{(k+1)n}=D_{kn}(s+kg)+F_{kn}(a+kw)$. After multiplying by $a^2$ and inserting the two induction formulas, the terms containing $w^2$ or $wg$ vanish. The additional coefficient of $ws$ inside the bracket is $k^2-\binom{k+1}{2}=\binom{k}{2}$. Pascal's identity finishes the induction. Keeping the factor $a^2$ avoids division in (10). At $k=0$ the right side is zero and the diagonal formula reads $a=a$, giving both initial conditions.

## 6   One prime at a time

Take $x=X$ over the residue ring modulo $q$. If $q$ divides $n$, then $w=g=0$. Since $a$ is monic, (10) gives

$$q\mid c(F_{kn})\quad\Longleftrightarrow\quad kF_n=0\; (\mathrm{mod}\ q). \qquad (11)$$

When $k$ is coprime to $q$ this equivalence removes the multiplier $k$ entirely. It will let us pass from a power of a prime to an arbitrary index with the same exponent.

Suppose $p\mid n$ and take $q=pn$, $k=p$. The condition $n^2=0$ holds in this ring. For $p>3$ both binomial coefficients in (10) are divisible by $p$, so only $ps$ remains after removing monic factors. For $p=3$ the same conclusion holds if $3\mid c(F_n)$, because $w$ is a multiple of $n$. Thus in either situation

$$pn\mid c(F_{pn})\quad\Longleftrightarrow\quad n\mid c(F_n). \qquad (12)$$

The cancellation of $p$ here takes place in the integers. For each coefficient $b$ of $F_n$, the test $pn\mid pb$ is exactly $n\mid b$. No inverse of $p$ in the residue ring is needed.

At $p=2$ assume $n$ even and $2\mid c(F_n)$. For the second block its upper right entry is $S_n(X-n,X+n)$. The two arguments coincide modulo $2n$. Write $F_n=2H$ over the integers. The difference $H(X+n)-H(X)$ is divisible by $n$, so the second upper right equals $F_n$ modulo $2n$. Hence $g=0$, proving (12) in this case as well.

Since $F_2=2X$, induction yields $2^e\mid c(F_{2^e})$. By (11) the same power divides $c(F_r)$ whenever it divides $r$. The leading coefficient proves the converse.

## 7   Exactness for odd primes

Write $p=2d+1$. In the field of $p$ elements apply (8) at $X=-2d$. The second term of (4) survives, and we get

$$F_p(-d)=D_d(-d)^2\ne0\; (\mathrm{mod}\ p). \qquad (13)$$

Indeed the factors are the negatives of $d+1,\ldots,2d$. This proves that $p$ does not divide $c(F_p)$. At three one extra base calculation is needed. The term $\binom{3}{3}ws$ in (10) need not vanish. Applying (3) eight times after $F_1=1$ gives

$$F_9=9X^8+84X^7+2058X^6+6096X^5+\cdots+40320.$$

Thus $9$ does not divide the content. This coefficient test is performed on the auxiliary polynomial before the translation and reflection in (8).

For every $e\geq0$ we now have

$$p^e\mid c(F_{p^{e+1}}),\qquad p^{e+1}\nmid c(F_{p^{e+1}}). \qquad (14)$$

For the lower bound start with $e=0$. For $e>0$ apply (11) with $n=q=p^e$ and $k=p$, then cancel one $p$ in the coefficient test. For the upper bound use (13) and apply (12) successively. When $p=3$ the calculation at nine takes care of the first lift. From that point on the lower bound supplies divisibility by three.

Suppose $p^{e+1}\mid c(F_r)$ with $r>0$. Write $r=kp^{e+1}$ using the leading coefficient. If $p$ did not divide $k$, (11) would contradict (14). Conversely $p^{e+2}\mid r$ implies $p^{e+1}\mid c(F_r)$ by the lower bound in (14) at $e+1$ and (11).

## 8   Recovering the content

Let $r$ be positive. The preceding arguments say exactly that the exponent of two in $c(F_r)$ is the exponent of two in $r$. For every odd prime its exponent drops by one if positive and stays zero otherwise. Reflection and translation now give, for every prime and every $e\geq0$,

$$p^{e+1}\mid c(P_n)\quad\Longleftrightarrow\quad p^{e+2}\mid n. \qquad (15)$$

For $n=2m$ we used $F_m$. Halving the index accounts for the drop at two. For $n=2m+1$ we used $F_n$ and both sides of (15) are false at two.

To identify the resulting integer directly, fix a prime dividing $n$ and factor $\mathrm{rad}(n)=pu$, where $p$ is coprime to $u$. In $n=pu\,(n/\mathrm{rad}(n))$ cancel a single $p$ and then use coprimality to see that $n/\mathrm{rad}(n)$ has exactly the tests (15). Primes outside $n$ divide neither integer. This proves Theorem 1, including the empty product at $n=1$.

| Index | Degree | Leading coefficient | Content |
|---|---|---|---|
| 9 | 4 | 9 | 3 |
| 18 | 8 | 9 | 3 |
| 72 | 35 | 36 | 12 |
| 125 | 62 | 125 | 25 |
| 225 | 112 | 225 | 15 |

For example, the prime divisors of 72 are two and three. Formula (1) gives $72/6=12$, consistent with the separate contributions four and three.

## 9   Formal scope and verification

In Lean 4 the predicate **Source** imposes both initial values and the two equations over a coefficient ring. There is no condition at index zero. The theorem **sourceP** constructs an integral solution. The uniqueness theorem **determine** works over any integral domain of characteristic zero, on positive indices. Base change gives the solution over the rationals.

The file Journal.lean concludes with **conjecture** for every integral solution, **all_coefficients** for the individual divisibility tests, and **rational** for the existence of integral representatives of rational solutions with the stated content. The modular arguments use formal polynomial equality over residue rings. Equation (13) uses an evaluation only to certify nonvanishing.

An independent integer calculation uses the defining equations and exact long division through index 300. The calculation checks the degrees, endpoint coefficients and contents. No bound on the index enters the proof.

The sequence entry [2] and its associated problem list [3] include several related claims. The question addressed here is the gcd clause explicitly left open on page 3 of [1]. We make no priority claim.

### References

[1] V. Shevelev and P. J. C. Moses. [On a Sequence of Polynomials with Hypothetically Integer Coefficients](https://math.colgate.edu/~integers/n9/n9.pdf#page=2). INTEGERS 13 (2013), A9, pp. 2–3 and 11–13.

[2] OEIS Foundation. [A174531, coefficients of the Shevelev polynomials](https://oeis.org/A174531).

[3] Left to Solve. [A174531, collection of statements](https://lefttosolve.com/p/oeis-a174531). Accessed 19 December 2026.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
