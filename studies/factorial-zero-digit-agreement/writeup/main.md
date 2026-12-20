# Leading digits of factorial trailing-zero counts

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We reprove two known results on trailing zeros. Conjecture 23 holds [2] and Conjecture 26 fails [3]. One squarefree example attains the bound in Conjecture 23 and exceeds the one in Conjecture 26. The proof compares prime valuations of the factorial with multiples of a power of the base.

## 1   Two digit questions

For integers $b\geq2$ and $n\geq1$ let $Z_b(n)$ be the largest $t$ with $b^t$ dividing $n!$. Let $D_b(n)$ denote the number of base-$b$ digits of a positive integer, and put $D_b(0)=0$. For $k\geq1$ set

$$\theta_b=\lim_{n\to\infty}\frac{Z_b(n)}{n},\qquad T_k=\lceil\theta_b b^k\rceil-1,\qquad Z=Z_b(b^k).$$

As in [1, p. 4], we take the expansion with an infinite tail of maximal digits whenever there is a choice. Thus $T_k$ gives the first $k$ fractional digits. Put $\alpha=T_k-Z$ and $\eta=D_b(\alpha)$.

**Theorem 1.** The two strings agree outside their last $D_b(k)+1$ places. In particular, at most $D_b(k)+1$ digits disagree, as claimed in Conjecture 23 of [1, p. 15]. Equality is possible even for a squarefree base.

**Theorem 2.** Conjecture 26 of [1, p. 15] asserts $\eta\leq D_b(k)$ for squarefree bases. It fails for $b=2310$ and $k=2309$. Here $\alpha=2569$ and exactly two digits disagree.

These are different statistics. A subtraction can propagate a borrow far beyond the digits of the amount being subtracted. We control the common prefix directly.

## 2   Divisibility and the limit

For each prime $p$ dividing $b$, write $e_p$ for its exponent in $b$, and $s_p(n)$ for the base-$p$ digit sum. Put

$$L_p=(p-1)e_p,\qquad L=\max_{p\mid b}L_p.$$

Legendre's formula gives $(p-1)v_p(n!)=n-s_p(n)$. Comparing each prime exponent with that in $b^t$ proves the exact test

$$t\leq Z_b(n)\quad\Longleftrightarrow\quad L_p t+s_p(n)\leq n\quad\mathrm{for\ every}\ p\mid b.\qquad (1)$$

Here and below the divisors indexed by $p$ are prime. Choosing a maximizing prime gives $L Z_b(n)<n$ for $n>0$. The strict inequality matters when $L$ divides $n$.

For completeness, $L<b$ since $p e_p\leq p^{e_p}\leq b$. Each $s_p(n)$ is at most $b(\lfloor\log_2 n\rfloor+1)$ for $n>0$. Apply (1) to $Z_b(n)+1$. At least one inequality must fail, giving

$$0<n-LZ_b(n)\leq b(\lfloor\log_2 n\rfloor+2).$$

Dividing by $n$ and passing to the limit recovers the value of $\theta_b$ recorded in [1]. It follows that

$$\theta_b=1/L,\qquad T_k=\left\lfloor\frac{b^k-1}{L}\right\rfloor,\qquad Z\leq T_k<b^k.\qquad (2)$$

Finally, $b^r$ divides $(br)!$ by taking the multiples of $b$. With $r=b^{k-1}$ this gives $Z\geq b^{k-1}$. Thus the two integers being compared both have exactly $k$ digits.

## 3   The cost of the digit sums

**Lemma 3.** At a power of the base, every prime divisor $p$ of $b$ satisfies the uniform bound

$$s_p(b^k)<bk.\qquad (3)$$

Write $b=pc$. The factor $p^k$ merely appends zeros, so it suffices to bound the digit sum of $c^k$. Since $c<2^c\leq p^c$, we have $c^k<p^{ck}$. Hence

$$s_p(b^k)=s_p(c^k)\leq ck(p-1)<bk.$$

This estimate uses just one copy of $p$ in $b$, even when the exponent of $p$ is large. Its purpose is to control all the inequalities in (1) at a common scale.

For $0\leq j\leq k$, write $M=b^j$ and set $T_0=0$. Deleting the last $j$ digits of $T_k$ gives

$$\left\lfloor T_k/M\right\rfloor=T_{k-j}.\qquad (4)$$

Indeed for an integer $t\geq0$, $tM\leq T_k$ is equivalent to $LtM<b^k$ by (2). Cancelling $M$ gives $Lt<b^{k-j}$, equivalent to $t\leq T_{k-j}$.

We can now characterize prefix agreement. By $Z\leq T_k$ and (4), the prefix after dropping $j$ places agrees exactly when $M T_{k-j}\leq Z$. By (1) this means

$$s_p(b^k)\leq b^k-L_p M T_{k-j}\qquad(p\mid b).\qquad (5)$$

This criterion retains the divisibility information even when two different primes maximize $L_p$.

## 4   Proof of the common prefix bound

Fix $D=D_b(k)$ and let $j=D+1$. If $j\geq k$, Theorem 1 is automatic. Otherwise put $M=b^j$ as before. Since $k<b^D$, we have

$$s_p(b^k)<bk<M.$$

On the other hand $L T_{k-j}<b^{k-j}$. Both sides are integers, so their difference is at least one. Multiply by $M$ and use $L_p\leq L$ to obtain

$$b^k-L_p M T_{k-j}\geq b^k-L M T_{k-j}\geq M.$$

This proves (5) for every prime divisor. Thus the prefixes coincide. All unequal positions, counted from the right starting at zero, belong to the set

$$\{0,1,\ldots,D\}.$$

There are at most $D+1$ such positions. This proves Theorem 1 apart from sharpness.

**Corollary 4.** In every base one has $\eta\leq D+1$.

Indeed the two numbers lie in the same interval of $M$ consecutive integers beginning at a multiple of $M$, so $0\leq\alpha<M$. The same conclusion holds when $j\geq k$ since both numbers are smaller than $b^k$.

The argument distinguishes two possible uses of truncation. At an exact expansion ordinary flooring can make $L T_{k-j}=b^{k-j}$, losing the entire lower bound for the right side of (5). The journal convention ensures a strict inequality even there.

## 5   A sharp squarefree criterion

Let $b$ be squarefree and let $p$ be its largest prime factor. Then $L=p-1$. For every prime $q$ dividing $b$, termwise comparison of Legendre's sums gives

$$v_q(n!)=\sum_{i\geq1}\left\lfloor n/q^i\right\rfloor\geq\sum_{i\geq1}\left\lfloor n/p^i\right\rfloor=v_p(n!).$$

Each prime occurs only once in $b$, so $Z_b(n)=v_p(n!)$. Thus $(p-1)Z+s_p(b^k)=b^k$. Substitution in (2) yields

$$\alpha=\left\lfloor\frac{s_p(b^k)-1}{p-1}\right\rfloor.\qquad (6)$$

The subtraction of one comes from the infinite expansion. It affects the quotient precisely when the digit sum is divisible by $p-1$.

**Proposition 5.** With $D=D_b(k)$ we have

$$\eta\leq D\quad\Longleftrightarrow\quad s_p((b/p)^k)\leq(p-1)b^D.\qquad (7)$$

Indeed $\eta\leq D$ means $\alpha<b^D$. Apply (6) and use the integrality of the digit sum. Removing the $k$ trailing zeros in base $p$ gives (7). By Corollary 4 the opposite strict inequality is equivalent to $\eta=D+1$.

In particular, even a digit sum of exact size $(p-1)b^D$ is compatible with the proposed bound. One must cross that threshold to refute it. Formula (7) makes the search possible without constructing any factorial.

## 6   A witness for both bounds

Take $b=2\cdot3\cdot5\cdot7\cdot11=2310$ and $k=2309$. Then $p=11$ and $D=1$. The integer $210^{2309}$ has 5,149 digits in base eleven. Their sum is 25,700. In particular

$$25700>10\cdot2310=23100.$$

By (7) this disproves Conjecture 26. More precisely (6) gives $\alpha=2569=2310+259$. Since $10$ divides $2310$, the last two digits of $T_k$ are both $2309$. Subtracting $\alpha$ changes them to $2308$ and $2050$, with no effect on the earlier digits. Thus two positions disagree, attaining the bound of Conjecture 23.

**Certificate.** For independent reproduction of the large digit sum let $F_0(x)=x$ on single digits and put $m=11^{2^a}$. Define

$$F_{a+1}(x)=F_a(x\bmod m)+F_a(\lfloor x/m\rfloor).$$

Induction shows that $F_a(x)$ equals $s_{11}(x)$ whenever $0\leq x<11^{2^a}$. The two pieces at the next step each have at most $2^a$ digits. Left padding with zeros has no effect on the sum. A zero upper part is allowed.

The kernel checks the inequality $210^{2309}<11^{8192}$ and the equality

$$F_{13}(210^{2309})=25700.$$

The recursion has depth thirteen. The remainder of the argument uses the proved identities, keeping the extremely large factorial out of the finite arithmetic.

## 7   Formal statements and tests

**Lean proof.** Trail.Z is the multiplicity of the whole base in the factorial. Theorem divisor verifies its meaning for composite bases as well. Theorem limit establishes the limiting ratio and first_eq identifies the ceiling expression with the natural quotient in (2).

In Journal, fractional reads one digit of the limiting expansion. For position $i$ from the right of $Z$ the comparison uses fractional position $k-i$ from the left. Theorems position and count_eq identify the resulting mismatch set with that for the two integers in (2). Theorem journal23 includes both lengths and the cardinality bound.

Theorems gap_test and match_test implement the squarefree criterion. In Witness, actual checks the large sum, counter gives the integer difference, and refutation negates Conjecture 26. In Sharp the same parameters give the two equalities simultaneously.

**Independent computation.** A separate program evaluates the valuations by repeated division. It generates the fractional digits by long division with positive remainder, keeping the remainder equal to $L$ when ordinary division would leave zero.

Among 12,800 pairs with $2\leq b\leq161$ and $1\leq k\leq80$, the bound in Theorem 1 is attained 451 times. The program also checks the example in Section 6 by successive single-digit divisions. No experimental result is used as a premise.

### References

[1] A. M. Oller-Marcén and J. M. Grau. [On the Base-b Expansion of the Number of Trailing Zeros of bᵏ!](https://cs.uwaterloo.ca/journals/JIS/VOL14/Oller/oller3.pdf#page=15). Journal of Integer Sequences 14 (2011), Article 11.6.8, pp. 4, 15.

[2] LuminaBench. [Digit agreement for factorial trailing zeros](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/factorial-digit-agreement). Lean proof, 4 December 2026.

[3] wray-lee. [The same counterexample to Conjecture 26](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/JIS_11_6_8.lean). Lean 4, a5c7084.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
