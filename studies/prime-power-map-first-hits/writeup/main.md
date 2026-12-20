# First hits and positive lower densities for the prime-power map

*Technical note accompanying the Lean formalization.*

**Result.** Steven and Hoseana predicted power-law decay for the proportion of initial states whose orbit meets a prime power. We disprove both this prediction and the weaker density-zero assertion. At least half the orbits starting in any prefix of length at least two meet a prime power. Furthermore every possible first hit, including 1, has positive lower density. The proof of this stronger statement combines a uniform interval bound, an elementary lower bound on the number of primes, and an induction with a decreasing slope. The argument gives explicit constants without assuming a distribution law for prime gaps.

## 1. The orbit and the question

Write $E$ for the set consisting of 1 and all $p^j$ with $p$ prime and $j\geq1$. For $x\geq1$ let $q(x)$ be the largest member of $E$ at most $x$. The map in [1, p. 2] fixes 1, sends $p^j$ to $p^{j-1}$, and sends every $x$ outside $E$ to $x-q(x)$. All orbits start at $x_1=x$ and obey $x_{i+1}=P(x_i)$. Define

$$ S(x)=\min\{i:x_i\in E\},\quad T(x)=\min\{i:x_i=1\},\quad W(x)=x_{S(x)}. $$

Both minima exist by strict descent above 1. The orbit meets a prime power precisely when $W(x)\geq2$. If $W(x)=1$, every later state is also 1. Put

$$ F(n)=\#\{1\leq x\leq n:W(x)\geq2\},\qquad d_n=F(n)/n. $$

Conjecture 19 in [1, p. 19] asserts $d_n\sim c n^\alpha$ for some $0<c<1$ and $-10^{-2}<\alpha<-10^{-3}$. It would follow that $d_n$ tends to zero.

## 2. A lower bound for every prefix

For $w\in E$, let $G_w(n)$ count $1\leq x\leq n$ with $W(x)=w$, and let $A(n)$ count the elements of $E$ in this prefix. Set all counts at zero to zero. Write $n=b+1+t$, where $b+1=q(n)$. Every $i$ with $1\leq i\leq t$ satisfies $P(b+1+i)=i$, so $W(b+1+i)=W(i)$. Thus

$$ F(n)=F(b)+\mathbf{1}_{b+1\geq2}+F(t),\quad A(n)=A(b)+1. \qquad (1)$$

$$ G_w(n)=G_w(b)+\mathbf{1}_{b+1=w}+G_w(t). \qquad (2)$$

**Theorem 1.** For all $n\geq2$ one has $d_n\geq1/2$, with equality at $n=2$. In particular Conjecture 19 is false.

**Proof.** The first two values of $W$ are 1 and 2. For $n\geq3$ one has $b\geq2$, because 3 is prime. By strong induction, $2F(b)\geq b$ and $2F(t)\geq t-1$, the latter being immediate also at $t=0,1$. Now (1) yields $2F(n)\geq b+2+t-1=n$. No negative power of $n$ times a fixed real constant can be asymptotically equivalent to $d_n$.

**Theorem 2.** For every $w\in E$ there is an explicit integer $R(w)>0$ such that $n\leq R(w)G_w(n)$ whenever $n\geq w$. In particular,

$$ \frac{1}{2}\leq d_n\leq1-\frac{1}{R(1)}\quad(n\geq2). $$

The upper bound follows from $F(n)+G_1(n)=n$. Proving Theorem 2 requires more than (2) alone. At each split of a prefix we can lose the term at $b+1$. We first establish two arithmetic bounds to control the cumulative loss.

## 3. Uniform control of short intervals

For a positive integer $d$ set $y=2^{4d}$, $m=y!$ and $M=(d+1)m$.

**Lemma 3.** For $0\leq i\leq n$ one has

$$ d(A(n)-A(i))\leq n-i+M. \qquad (3)$$

**Proof.** We first show $d(\varphi(m)+y)\leq m$, with $\varphi$ Euler's totient. For $j\mid m$, each residue prime to $m$ is prime to $m/j$. Counting in full periods gives $\varphi(m)\leq j\varphi(m/j)$. The estimate with $j+1$ in place of $j$ suffices. For $t=1,2,4,\ldots,y/2$ the integers $t\leq j<2t$ all divide $m$, whence

$$ t\varphi(m)\leq 2t\sum_{t\leq j<2t}\varphi(m/j). $$

After cancelling $t$ and summing over $4d$ bands, the divisor identity $\sum_{j\mid m}\varphi(m/j)=m$ gives $4d\varphi(m)\leq2m$. Also $2dy\leq m$ as $y-1\geq2d$. Together these give the claimed bound.

In a block $(a,a+m]$ with $a\geq m$, exactly $\varphi(m)$ integers are prime to $m$. Any member of $E$ in this block which shares a factor with $m$ is a power of a prime at most $y$. For each such prime there is at most one power in the block, because the larger of two would be at least twice the smaller. Consequently $d(A(a+m)-A(a))\leq m$.

Use the trivial upper bound $m$ on the count in $(i,i+m]$. Starting at $i+m$, append $\lfloor(n-i)/m\rfloor$ full blocks to reach or pass $n$. The resulting estimate gives (3), even with $dm$ in place of $M$.

## 4. The global bound and the choice of scales

**Lemma 4.** If $8\leq n\leq2^r$, then $n\leq3rA(n)$.

**Proof.** Put $s=\lfloor n/2\rfloor$. For $s\geq4$, the central binomial estimate $4^s<s\binom{2s}{s}$ and $s<2^s$ give the lower bound in

$$ 2^s\leq\binom{2s}{s}\leq(2s)^{\pi(2s)}\leq 2^{rA(n)}. $$

Indeed the power of each prime dividing the binomial coefficient is at most $2s$. In the factorial valuation formula, every prime-power layer up to $2s$ contributes either zero or one. All primes at most $2s$ belong to $E$ and are at most $n$. Thus $s\leq rA(n)$, and $n\leq3s$ gives the result.

For the rest of the proof let $B=w$ be fixed. For each positive integer $k$ put

$$ d=D(k,B)=4k(B+1),\quad U(d)=2^{y^4},\quad L(d)=6y^8, \qquad (4)$$

where $y=2^{4d}$ and $M=M(d)=(d+1)y!$ as in Lemma 3. Passing from $k$ to $2k$ doubles $d$ and squares $y$. The scales satisfy

$$ U(2d)=2^{y^8},\quad L(d)(M(d)+d)\leq U(d). \qquad (5)$$

For the inequality, use $d+1\leq y$ and $y!\leq y^y$ to bound $M+d$ by $2y\,y^y$. With $y\leq2^y$ the product on the left is at most $2^{4+9y+y^2}\leq2^{y^4}$ since $y\geq4$. Thus we can afford an interval error of size $M$ on the smaller scale while applying Lemma 4 throughout the larger one.

## 5. Propagating a lower bound

**Lemma 5.** Write $G=G_w$, $U=U(d)$ and $L=L(d)$ with (4). Suppose a fixed $R>0$ satisfies

$$ (k+2)t\leq kR G(t)\quad(B\leq t\leq U). $$

Then $(k+1)n\leq kR G(n)$ for $B\leq n\leq U(2d)$.

**Proof.** To track losses in the recursion set

$$ Z(n)=(k+1)n+A(n)-kR G(n)-n/L. $$

By strong induction on $n\leq U(2d)$ we prove the conclusion when $n\geq B$ and simultaneously find $i\leq n$ such that

$$ Z(n)\leq d(A(n)-A(i))-(n-i). \qquad (6)$$

This implies $Z(n)\leq M$ by (3). At zero take $i=0$. For $n>0$, split as in (1). Since $G(n)\geq G(b)+G(t)$,

$$ Z(n)-Z(b)\leq (k+1)(t+1)+1-kR G(t)-(t+1)/L. $$

If $t\leq U$, the hypothesis gives $kR G(t)\geq(k+2)(t-B)$, also valid trivially for $t<B$. The increment is at most $d-(t+1)$ because $d\geq(k+2)B+k+3$. The same $i$ as for $b$ works in (6).

If $t>U$, then $t\geq B$ and induction gives $kR G(t)\geq(k+1)t$. Hence $Z(n)\leq M+k+2-(t+1)/L\leq0$ by (5), so take $i=n$.

Finally for $n>U$ Lemma 4 gives $LA(n)\geq2n$ and (5) gives $LM\leq n$. Consequently $Z(n)\leq M$ yields the desired inequality. For $B\leq n\leq U$ it follows directly from the hypothesis.

## 6. Positive lower density and the time difference

**Proof of Theorem 2.** Take

$$ R(w)=2U(D(2,w)). \qquad (7)$$

We claim for each $j\geq0$ that

$$ (2^j+1)n\leq 2^j R(w)G_w(n)\quad(w\leq n\leq U(D(2^{j+1},w))). $$

At $j=0$ the single occurrence $W(w)=w$ suffices. For the next step multiply the old inequality by 2 and apply Lemma 5 with $k=2^{j+1}$. This proves the claim. The right endpoints exceed $n$ for large enough $j$, proving Theorem 2. Formula (7) is deliberately large. It gives a uniform proof of positivity, with no prediction of a limiting frequency.

**Corollary 6.** Each nonnegative integer $r$ occurs as $T(x)-S(x)$ with positive lower density. For every $n\geq2$,

$$ \frac{1}{n}\sum_{x=1}^n (T(x)-S(x))\geq\frac{1}{2}. $$

**Proof.** When $W(x)=p^r$, exactly $r$ more steps are needed to reach 1. This includes $r=0$. Apply Theorem 2 to $w=2^r$. Every orbit counted by $F(n)$ contributes at least 1 to the sum, so Theorem 1 gives the mean bound.

This rules out convergence of the mean difference to zero, a possibility discussed immediately before Conjecture 19 in [1]. The estimate does not determine the limit of the ratio of the two means. Nor do we infer that any of the lower densities proved here are limits.

## 7. Formal statement and numerical checks

The Lean definition of `P` uses the least prime divisor of a prime power. The identity `P_power` recovers the specified division by its prime base. `S` uses the least iterate entering $E$, plus one. The theorems `T_reaches` and `T_min` prove that adding the exponent of $W$ to $S$ gives exactly the first index reaching 1. `visits_iff` checks the event, including the initial state. All prefix counts use integers 1 through $n$.

The statements `PrimeMap.refuted` and `not_sparse` disprove the conjectured asymptotic and its qualitative consequence. `propagate` proves Lemma 5 using integer inequalities after clearing $L$. `fibre_bound` proves Theorem 2 and `support` characterizes all values of positive lower density. `time_fibres` and `mean_bound` give Corollary 6.

As an independent check, direct iteration after sieving prime powers verifies the first hits, (1) and the time differences for all initial states up to one million. The last column records the sum of the time differences.

| $n$ | $F(n)$ | $\sum_{x\leq n}(T-S)(x)$ |
|---|---|---|
| $10^2$ | $70$ | $98$ |
| $10^3$ | $753$ | $989$ |
| $10^4$ | $7418$ | $10012$ |
| $10^5$ | $72852$ | $101091$ |
| $10^6$ | $717875$ | $1015772$ |

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### Reference

[1] Steven and J. Hoseana, [The Prime-Power Map](https://cs.uwaterloo.ca/journals/JIS/VOL24/Hoseana/hoseana4.pdf#page=19), Journal of Integer Sequences 24 (2021), Article 21.2.2. See pp. 2, 8 and 19 for the orbit, density and Conjecture 19.
