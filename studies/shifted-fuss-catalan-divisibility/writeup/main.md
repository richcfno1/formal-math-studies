# Prime clusters and simultaneous divisibility of binomial coefficients

> Technical note for the Lean formalization. The main statement is [`Ballot.conjecture`](../lean/BallotResult.lean). This study has not undergone journal peer review.

**Result.** For fixed integers $b,h\geq 1$, $k\geq 0$ and $A\geq 2$, infinitely many positive integers $n$ make $h(bn-k)$ a positive divisor of every binomial coefficient $\binom{an}{n}$ with $2\leq a\leq A$. This proves Ballot's conjecture on shifted Fuss–Catalan denominators. We use two groups of primes in one short interval. Choosing the size of each group separately places an entire product close to two different multiples of prime powers. A single carry at each prime then works for every multiplier in the prescribed range.

## 1   The conjecture and a stronger theorem

In [1, pp. 2–4], the identity sequence $I_m=m$ gives the ordinary binomial coefficient as its Lucasnomial. Thus for $a\geq 2$ and $k\geq 0$ the positive-subscript part of Ballot's set is

$$D_{I,a,-k}=\left\{n\geq 1:\ 0<(a-1)n-k,\quad (a-1)n-k\mid\binom{an}{n}\right\}.\qquad (1)$$

Immediately before Theorem 16 on [page 15 of his paper](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf#page=15), Ballot conjectures that this set is always infinite. His theorem covers $k=m(a-1)$ with $\gcd(a-1,m+1)=1$ and gives a quantitative lower bound there.

**Theorem 1.** For positive integers $b,h$, a nonnegative integer $k$ and an integer $A\geq2$, there are arbitrarily large integers $n$ satisfying $bn>k$ and

$$(A-1)!(b+k)h\mid n+1,\qquad h(bn-k)\mid\binom{an}{n}\quad(2\leq a\leq A).\qquad (2)$$

Take $b=a-1$, $A=a$ and $h=1$ to obtain (1). More generally, even after fixing $b$, one can change $a$ throughout a finite range while keeping both $n$ and the divisor fixed. The same construction also forces any chosen positive integer $h$ to divide every resulting quotient.

## 2   A product with two normalization targets

Write $P(S)=\prod_{p\in S}p$ and $L=|S|$ for a finite set of primes. The key is to control the size of the same product relative to $p^L$ for each of its factors.

**Lemma 2.** Fix an integer $q\geq 1$, real numbers $0<e<c<d$, an error $\eta>0$ and a lower bound $N$. There exists a set $S$ of distinct primes exceeding $N$, all congruent to $-1$ modulo $q$, of odd cardinality $L$, such that every $p\in S$ satisfies

$$\left|\frac{cP(S)}{p^L}-d\right|<\eta\quad\mathrm{or}\quad\left|\frac{cP(S)}{p^L}-e\right|<\eta.\qquad (3)$$

**Idea of the proof.** Suppose one could take $i$ copies of a number $x$ and $j$ copies of a slightly larger number $y$. Relative to $x^{i+j}$ the product is $(y/x)^j$. Relative to $y^{i+j}$ it is $(x/y)^i$. Consequently the second count controls the first ratio, and the first count controls the second ratio. On the logarithmic scale the two equations decouple.

We replace copies by distinct primes within two narrow groups. The separation must be small enough for accurate rounding of $i,j$ and large enough that the required counts fit in the groups. Sections 3 and 4 prove both estimates from divergence of a weighted series over primes.

## Application to Theorem 1

Put $u=A-1$ and $c=b+k$. The intended equation is $bn=cP(S)+k$. We choose the following parameters in Lemma 2.

$$q=b\,u!\,h,\quad e=b-\frac{1}{4u},\quad d=b(c+1)-\frac{1}{4u},\quad\eta=\frac{1}{8u}.\qquad (4)$$

Here $e<c<d$ since $b\geq1$ and $c\geq b$. At the prime $p$, the ratio $n/p^L$ will be just below either $1$ or $c+1$. This places the remainders of $n$ and $jn$ modulo $p^L$ high enough to produce a carry for every $1\leq j\leq u$.

## 3   Two groups inside a short interval

**Lemma 3.** For any fixed $q\geq 1$, arbitrarily large integers $m$ admit two disjoint sets $E,F$ of primes congruent to $-1$ modulo $q$ in the interval

$$[m^{16},(m+1)^{16}),\qquad |E|,|F|\geq m^5.\qquad (5)$$

There are $x\in E$ and $y\in F$ with $y-x\geq m^{12}$. Each prime of $E$ lies within $m^9$ of $x$, and each prime of $F$ within $m^9$ of $y$.

**Proof.** We use the divergence in [4] for the unit class $-1$,

$$\sum_{p\equiv-1\ (\mathrm{mod}\ q)}\frac{\log p}{p}=\infty,\qquad p\ \mathrm{prime}.\qquad (6)$$

If every sufficiently late interval in (5) contained fewer than $m^{13}$ such primes, its contribution to (6) would be at most

$$m^{13}\frac{16\log(m+1)}{m^{16}}\leq\frac{16}{m^2}.$$

These intervals partition the positive integers for $m\geq1$. Summing the bound contradicts (6). Choose a qualifying $m>65539$. The upper endpoint in (5) is at most $65536m^{16}$. Below this bound partition the integers into $65536m^7$ intervals of length $m^9$. Any subset of our primes with more than $65536m^{12}$ elements has more than $m^5$ members in one interval.

Apply this observation once to obtain $E$, and choose $x\in E$. Remove all primes within $m^{12}$ of $x$. At most $2m^{12}+1$ integers are removed, including all of $E$. The remaining count exceeds $65536m^{12}$, so a second application gives $F$. Choose $y\in F$ and interchange the two groups if necessary. This proves the lemma.

The exponents in (5) leave one power of $m$ in reserve for the number of primes needed later. The proof uses no asymptotic formula for primes in short intervals.

## 4   Balancing the logarithms

Let $\delta=\log y-\log x$ for the centers in Lemma 3. The inequality $\log t\leq t-1$ gives $\delta\geq (y-x)/y$ and $\delta\leq 16\log(1+1/m)$. Thus

$$\frac{1}{65536m^4}\leq\delta\leq\frac{16}{m}.\qquad (7)$$

Inside either group the logarithm differs from that of the center by at most $m^{-7}$. Indeed, the two arguments differ by at most $m^9$ and both exceed or equal $m^{16}$.

**Proof of Lemma 2.** Put $X=\log(c/e)$ and $Y=\log(d/c)$. For large enough qualifying $m$, (7) implies $m^5\delta\geq X+Y+2\delta$. Choose

$$i=2\left\lfloor\frac{X}{2\delta}\right\rfloor+2,\qquad j=2\left\lfloor\frac{Y}{2\delta}\right\rfloor+1.\qquad (8)$$

Both counts are positive, at most $m^5$, and their sum $L$ is odd. Also $|i\delta-X|,|j\delta-Y|\leq2\delta$. Let $S$ consist of $i$ primes from $E$ and $j$ from $F$. For a selected prime $p$ in $E$,

$$\log\frac{cP(S)}{p^L}=\log c+\sum_{r\in S}(\log r-\log p).$$

Replacing each logarithm by that of the corresponding center changes the sum by at most $2Lm^{-7}\leq 4/m^2$. The resulting sum is $j\delta$. If $p$ is in $F$ the sum becomes $-i\delta$. Hence the logarithm of the normalized product differs from the appropriate target logarithm by at most

$$\frac{4}{m^2}+2\delta\leq\frac{36}{m}.\qquad (9)$$

Choose $m>N$ large enough for the continuity of the exponential at both target logarithms to convert (9) into (3). This finishes the proof. In particular, no prime is repeated, which will allow us to use just one carry for each factor of $P(S)$.

## 5   Combining the fixed and variable factors

**Proof of Theorem 1.** Fix a lower bound $N$. Apply Lemma 2 with (4) and require all the primes to exceed $N+8uk+ch$. Abbreviate $P=P(S)$. The odd cardinality gives $P\equiv-1\pmod{q}$. Define $n$ by

$$n+1=\frac{c(P+1)}{b},\qquad bn=cP+k.\qquad (10)$$

Since $q=bu!h$, we have $u!ch\mid n+1$. Also $n\geq P>N$ since $c\geq b$ and the set is nonempty. Fix any $1\leq j\leq u$ and set $M=(j+1)n$.

**The fixed factor.** The integer $jch$ divides $n+1$. The identity

$$(n+1)\binom{M}{n+1}=jn\binom{M}{n}$$

shows after cancellation of $j$ that $ch$ divides $n\binom{M}{n}$. Since $ch\mid n+1$, it is coprime to $n$ and divides the binomial coefficient.

**The prime factors.** For $p\in S$ put $D=p^L$. Equations (3) and (4) give a $t$ in $\{1,c+1\}$ such that $bt-3/(8u)<cP/D<bt-1/(8u)$. Now $8uk<p\leq D$, so (10) yields

$$0<tD-n<\frac{3D}{8bu}<\frac{D}{2u}.\qquad (11)$$

Write $r=tD-n$. The residues of $n$ and $jn$ modulo $D$ are $D-r$ and $D-jr$. Their sum exceeds $D$ because $(j+1)r\leq 2ur<D$. By Kummer's theorem $p$ divides $\binom{M}{n}$. The distinct primes in $S$ are all greater than $ch$, so their product combines with the fixed factor to give the divisor $chP=h(bn-k)$. This works simultaneously for all $j$ and proves (2).

## 6   An explicit instance and independent checks

Take $b=2$, $k=h=1$, $A=3$. The two target values are $63/8$ and $15/8$, each with tolerance $1/16$. The small set $S=\{191,307,311\}$ satisfies (3), and each prime is $-1$ modulo 4. It gives

$$P=18236107,\qquad n=27354161,\qquad 2n-1=3P.$$

For each prime the table displays the normalized value, rounded to six places, and the sum of the residues for the larger multiplier $j=2$. The latter exceeds $p^3$ in all three rows.

| $p$ | $3P/p^3$ | $n\bmod{p^3}+2n\bmod{p^3}$ |
|---|---|---|
| 191 | 7.851512 | 12383773 |
| 307 | 1.890768 | 53128040 |
| 311 | 1.818747 | 51982252 |

For $j=1$ each sum is twice the residue of $n$, again exceeding $p^3$. Thus $2n-1$ divides both $\binom{2n}{n}$ and $\binom{3n}{n}$. This example illustrates the product criterion. The existence proof does not give a useful upper bound on the first witness.

**Direct searches.** A second check scans the congruence class in (2) in increasing order. The following witnesses were confirmed by direct integer binomials and independently by the valuations of factorials. The third column is the common divisor.

| $(b,k,h,A)$ | $n$ | $h(bn-k)$ |
|---|---|---|
| $(2,1,1,3)$ | 23 | 45 |
| $(3,2,1,4)$ | 269 | 805 |
| $(2,1,2,4)$ | 143 | 570 |
| $(5,3,2,4)$ | 479 | 4784 |
| $(7,0,1,5)$ | 28055 | 196385 |

The script [`check.py`](../scripts/check.py) reproduces both tables. None of these finite checks enters the proof of infinitude.

## 7   Formal statement, verification and scope

**Matching the journal definition.** In [`BallotResult.lean`](../lean/BallotResult.lean) the numerator of the identity Lucasnomial is the product of $m-i$ for $0\leq i<n$. The denominator is $n!$. The theorem `identity_eq` proves agreement with the ordinary binomial coefficient. The set `D` uses a signed integer shift. The final theorem `Ballot.conjecture` specializes that shift to $-k$ and requires a strictly positive subscript. Thus a negative subscript cannot become zero through subtraction on the natural numbers.

**Verification.** Theorem `Ballot.strengthened` states (2). The argument uses Mathlib's result on the divergence of (6) and `Nat.factorization_choose'` for the number of carries. All intermediate estimates, the choice of the distinct primes, and the quantifiers in (2) are formalized. The permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Literature and limits.** Pomerance [2] treated the central case $a=2$. Ford and Konyagin [3] proved a positive-density result for powers of $n$ dividing the central binomial coefficient. A search on 19 December 2026 by Ballot's title, the shift, and related divisibility problems, including arXiv and ProbXiv, found no earlier resolution of the full assertion (1). Priority remains subject to further review. The present argument gives infinitude and the extra constraints in (2). The general density question remains outside this result.

### References

[1] C. Ballot. [Lucasnomial Fuss-Catalan Numbers and Related Divisibility Questions](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf#page=15). Journal of Integer Sequences 21 (2018), Article 18.6.5, pp. 2–4 and 14–16.

[2] C. Pomerance. [Divisors of the Middle Binomial Coefficient](https://math.dartmouth.edu/~carlp/amm2015.pdf). American Mathematical Monthly 122 (2015), 636–644.

[3] K. Ford and S. Konyagin. [Divisibility of the central binomial coefficient](https://arxiv.org/abs/1909.03903). Transactions of the American Mathematical Society 374 (2021), 923–953.

[4] Mathlib contributors. [Dirichlet's theorem on primes in arithmetic progressions](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/LSeries/PrimesInAP.lean) and [the factorization of binomial coefficients](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Choose/Factorization.lean). Lean 4.37.1.
