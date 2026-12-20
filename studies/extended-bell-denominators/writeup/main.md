# Denominators and parameter recovery for extended Bell numbers

*Technical note accompanying the Lean formalization.*

**Result.** Sixdeniers, Penson and Solomon conjectured that each choice of positive integral parameters gives a different integer sequence by hypergeometric exponentiation. We separate two readings of the normalization. Using the denominator of the input series always distinguishes the parameters, but even one parameter can give fractions. We construct a uniform integral normalization and a variant preserving the original examples. All three rules recover the parameters even from unordered value sets. We also determine a sharp common denominator at the second index and locate infinitely many prime divisors of denominators for repeated parameters.

## 1. The two readings

Let $K$ be a finite multiset of positive integers. Write $(k)_n=k(k+1)\cdots(k+n-1)$ with $(k)_0=1$. Define

$$ Q_n=\prod_{k\in K}(k)_n,\qquad H_K(z)=\sum_{n\geq0}\frac{z^n}{n!Q_n}. \qquad (1)$$

The natural rule uses the same denominators after exponentiation,

$$ \exp(H_K(z)-1)=\sum_{n\geq0} B_K(n)\frac{z^n}{n!Q_n}. \qquad (2)$$

This specializes to [1, (3)] for all ones and [1, (51)] for $K=(1,2)$. The conjecture just before [1, (50)] allows an “appropriate adaptation” without fixing the denominator. Accordingly we also ask for a single explicit multiplier rule making all sequences integral and distinct. We prove distinctness both for indexed sequences and for unordered ranges. We retain parameter multiplicities because [1] treats repeated parameters.

## 2. Recovery from the coefficients

**Theorem 1.** Every term of $B_K$ is positive. The map $K\mapsto B_K$ is injective, including when the number of parameters varies.

**Proof.** Differentiate (2) formally. The derivative is the product of the same series with $H_K'$. Comparing coefficients of degree $n$ and multiplying by $n!Q_{n+1}$ gives, with $B=B_K$,

$$ B(n+1)=\sum_{j=0}^{n}\binom{n}{j}\frac{Q_{n+1}}{Q_j Q_{n+1-j}}B(j). \qquad (3)$$

The constant term is $B(0)=1$. The term $j=0$ contributes 1 at every step. This proves positivity and gives $B(1)=1$.

Set $V_n=Q_n/Q_1^n$. The ratios in (3) are unchanged by replacing $Q$ by $V$. Since $V_0=V_1=1$, we can recover $V$ inductively from the identity

$$ B(n+1)-1=V_{n+1}\sum_{j=1}^{n}\binom{n}{j}\frac{B(j)}{V_j V_{n+1-j}}. \qquad (4)$$

For $n\geq1$ the sum is positive and only involves indices at most $n$. The values $V_{n+1}/V_n$ at nonnegative integers $n$ now determine the polynomial

$$ P_K(X)=\prod_{k\in K}(1+X/k), $$

because this polynomial takes those values there. The negatives of its roots recover the parameters with multiplicity. Equivalently, two equal such products with a common root $-k$ admit cancellation of $1+X/k$, reducing the assertion to multisets of smaller size. This includes the empty multiset, whose polynomial is 1.

## 3. Integral families

Put $R_m(n)=(1)_n(2)_n\cdots(m)_n$, with $R_0(n)=1$. A block is a multiset $1,2,\ldots,m$. Its $Q_n$ is precisely $R_m(n)$.

**Lemma 2.** For nonnegative $m,a,b$,

$$ R_m(a) R_m(b)\mid R_m(a+b),\qquad R_m(a)=R_a(m). \qquad (5)$$

**Proof.** Symmetry follows from the rectangular product of $i+j+1$ over $0\leq i<m$ and $0\leq j<a$. The quotient in the divisibility is MacMahon’s boxed plane partition product [2]. We give a direct arithmetic proof. For each $q>0$ put

$$ C_q(m,n)=\sum_{0\leq i<m}\left(\left\lfloor\frac{i+n}{q}\right\rfloor-\left\lfloor\frac{i}{q}\right\rfloor\right). $$

Increasing $n$ by $q$ adds $m$, and increasing $m$ by $q$ adds $n$ since the sum over a complete residue interval is $n$. Hence to prove superadditivity in $n$ we may reduce $m,a,b$ modulo $q$ separately. For $m,n<q$ the count is $(m+n-q)_+$, where $x_+=\max(x,0)$. Write $d=q-m$. If $a+b<q$, the assertion follows from

$$ (a-d)_+ + (b-d)_+ \leq (a+b-d)_+. $$

If $a+b\geq q$, the right side of the desired bound is $m+(a+b-q-d)_+$. Each summand on the left is at most $m$. When both are positive their sum is $a+b-2d$, again within the bound. For each prime $p$, sum these inequalities over $q=p,p^2,\ldots$ to compare the valuations of the two sides of (5). Indeed each factor $(i+1)_n$ contributes the multiples of $q$ in $(i,i+n]$ at the corresponding layer, giving

$$ v_p(R_m(n))=\sum_{\ell\geq1} C_{p^\ell}(m,n). $$

The terms for $n=a,b,a+b$ vanish once $q>m+a+b$.

## 4. A uniform adaptation

**Lemma 3.** Suppose $S_n$ are positive integers and $U_n=S_nQ_n$ satisfies $U_iU_j\mid U_{i+j}$ for all $i,j\geq0$. Then $S_n B_K(n)$ is integral for every $n$.

**Proof.** The base term is $S_0$. After multiplying (3) by $S_{n+1}$, the factor next to the binomial coefficient, with $t=n+1-j$, becomes

$$ \frac{U_{j+t}}{U_j U_t}S_t\left(S_j B_K(j)\right). $$

This is integral by induction. With $S_n=1$, Lemma 2 applies to any union of blocks, since the divisibility is preserved under products. In particular this proves integrality of [1, (51)], whose $Q_n$ is $n!(n+1)!$.

**Theorem 4.** Write $w(K)$ for the sum of $k-1$ over all entries. For every $w\geq w(K)$ the product $R_w(n)B_K(n)$ is integral. The rule

$$ A_K(n)=R_{w(K)+1}(n) B_K(n) \qquad (6)$$

gives distinct integer sequences for all parameter multisets.

**Proof.** Take $S_n$ to be the product of $R_{k-1}(n)$ over $K$. This completes each factor $(k)_n$ to a block, so Lemma 3 applies. By (5) in the other variable $S_n$ divides $R_{w(K)}(n)$, which divides $R_w(n)$. Finally $A_K(1)=(w(K)+1)!$ determines the weight, so equality of two sequences in (6) lets us cancel the common multiplier. Theorem 1 proves the claim.

We may keep $B_K$ unchanged for every union of blocks and use (6) elsewhere. Indeed in the latter case $w(K)>0$, so the term of index one separates the two families. This variant retains both (3) and (51) of [1].

## 5. Sharp results at small indices

**Theorem 5.** With normalization (2), a nonempty repeated parameter gives an integer sequence exactly when the parameter is 1. For two parameters in increasing order, allowing equality, exactly $(1,1)$ and $(1,2)$ give integer sequences.

**Proof.** Formula (3) gives

$$ B_K(2)=1+\prod_{k\in K}\frac{k+1}{k}. \qquad (7)$$

For $r$ copies of $k$, the denominator in lowest terms is $k^r$. In particular $B_{(2)}(2)=5/2$, refuting universal integrality in (2). For a pair $a\leq b$ we need $ab\mid a+b+1$. If $a\geq3$ then $ab>a+b+1$. For $a=1$ one needs $b\mid2$, giving two unions of blocks. For $a=2$ the bound $2b\leq b+3$ leaves $b=2,3$, of which only 3 passes. But (3) gives $B_{(2,3)}(3)=53/3$. The all-ones case follows from Lemma 3.

**Theorem 6.** The least common denominator of $B_K(2)$ for $w(K)\leq w$ is the Todd number [3, (7)]

$$ T_w=\prod_{p\ \mathrm{prime}}p^{\lfloor w/(p-1)\rfloor}. \qquad (8)$$

**Proof.** For $e=v_p(k)$, the inequality $1+e(p-1)\leq p^e\leq k$ bounds the valuation cost by $k-1$. Summing shows $Q_1\mid T_w$, proving sufficiency via (7). Conversely take $\lfloor w/(p-1)\rfloor$ copies of $p$ separately for each prime $p\leq w+1$. The repeated-parameter formula forces the corresponding prime power. This proves sharpness even though no single multiset is required to attain the common denominator.

## 6. Infinitely many obstructing primes

**Theorem 7.** For $a\geq1$, take $r\geq2$ copies of $a+1$ and let $p>2a$ be prime. Put $h=p-a$. Then

$$ v_p(B_K(m))\geq0\quad(0\leq m<2h),\qquad v_p(B_K(2h))=1-r. \qquad (9)$$

Consequently for any positive integer $c$, the sequence $c^n B_K(n)$ has nonintegral entries at arbitrarily large indices.

**Proof.** Write $v=v_p$. Since $Q_m=((m+a)!/a!)^r$, its valuation is zero for $m<h$ and equals $r$ from $h$ through $2h$. Indeed $2h+a=2p-a<2p$. In (3) at index $m=n+1<2h$, at most one of $j,m-j$ is at least $h$. Thus every ratio $Q_m/(Q_jQ_{m-j})$ is integral at $p$, and induction gives the first inequality in (9).

At $m=h$ each summand other than $j=0$ has valuation at least $r$. Hence $v(B_K(h))=0$. Now take $m=2h$. Only $j=h$ can give a negative valuation. In that term the ratio has valuation $-r$ and

$$ v\left(\binom{2h-1}{h}\right)=1 $$

since $p\leq2h-1<2p$ while both $h$ and $h-1$ are smaller than $p$. Thus this term has valuation $1-r<0$. It is the unique term of least valuation, giving (9).

Choose $p$ arbitrarily large with $p>c$. The factor $c^{2h}$ is a unit at $p$. This proves the final assertion. In particular, a fixed exponential scaling of the variable in (2) cannot have the effect of the normalization (6) in this family.

**Example.** For $K=(2,2)$ and $p=5$ we obtain $h=4$. The first term whose denominator is divisible by 5 is $B_K(8)=6403367633/20$. At $p=3$ the analogous term is $B_K(4)=3187/12$.

## 7. Recovery from an unordered set of values

**Theorem 8.** For each of the three rules in (2), (6) and the variant preserving unions of blocks, the set of values determines the parameter multiset, even after discarding the order and multiplicities of the values.

**Proof.** For $n\geq1$ the summand $j=n$ in (3) is at least $B_K(n)$ because $Q_{n+1}\geq Q_nQ_1$. The term $j=0$ gives another 1. Thus $B_K$ increases strictly from index 1, as does $A_K$ since its positive multiplier is nondecreasing. All three rules begin with 1. The ordered list of values greater than 1 is determined by the range, by successively removing its least element. When two sequences have the same number of initial ones, the injectivity results above now suffice. In (2) there are always two initial ones.

For (6), a mismatch requires $K$ of weight zero, say $r$ copies of 1, and $L$ of positive weight $w$. Matching the least values above 1 gives

$$ A_K(2)=2(1+2^r)=(w+1)!=A_L(1). $$

The value 4 at $r=0$ is not a factorial. For $r>0$ the left side is at least 6 and is 2 modulo 4, forcing $w=2$ and $r=1$. But (3) gives $B_{(1)}(3)=16$, hence $A_K(3)=96$, whereas $A_L(2)=144B_L(2)>144$.

For the variant, a mismatch requires a union of blocks $K$ and a multiset $L$ admitting no such decomposition. Then $w=w(L)>0$. The two least values of $A_L$ above 1 are even. Indeed $(w+1)!$ is even and $A_L(2)=(w+1)(w+2)R_w(2)B_L(2)$ is even by Theorem 4, since its last two factors have integral product. Matching the first value makes $B_K(2)$ even. Yet (3) gives

$$ B_K(3)=1+(2+B_K(2))\frac{Q_3}{Q_1Q_2}. $$

Here $Q$ is for $K$, so (5) makes the quotient integral. This second value is odd, ruling out the last mismatch.

## 8. Verification and scope

In Lean the parameter multiset stores each $k$ as $k-1$. The functions `hyper`, `bellSeries` and `B` in `Hyper.lean` implement (1) and (2) in formal power series over the rationals. The recursion is derived by differentiation after substitution. The theorem `integer_iff` identifies the natural-number witness used in `IntegerAt` with the existence of an integer witness, using positivity.

The statement `ExtendedBell.refuted` negates universal integrality together with injectivity under (2). The theorem `distinct` proves injectivity itself. The theorems `adaptation`, `preserved_integral` and `preserved_distinct` give the two positive rules. The theorems `pair_iff`, `minimal_second` and `denominator_prime` prove the classifications and sharp bounds. We make no classification claim for arbitrary larger multisets.

In `Ranges.lean`, the theorems `distinct_range`, `corrected_range` and `preserved_range` prove Theorem 8. As an independent check, direct expansion of the exponential gives distinct sets of values through index 9 for each rule on the 462 multisets of size at most five drawn from 1 through 6. The following values use (2).

| Parameters | $B_K(2)$ | $B_K(3)$ |
|---|---|---|
| $(1,2)$ | $4$ | $37$ |
| $(2,3)$ | $3$ | $53/3$ |
| $(1,2,3)$ | $5$ | $71$ |

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] J.-M. Sixdeniers, K. A. Penson and A. I. Solomon, [Extended Bell and Stirling Numbers From Hypergeometric Exponentiation](https://cs.uwaterloo.ca/journals/JIS/VOL4/SIXDENIERS/bell.pdf#page=7), Journal of Integer Sequences 4 (2001), Article 01.1.4, p. 7.

[2] M. Ciucu, [Plane partitions I. A generalization of MacMahon’s formula](https://arxiv.org/abs/math/9808017), arXiv:math/9808017, version 4 (2004).

[3] K. Zainoulline, [Degree formula for connective K-theory](https://arxiv.org/pdf/0808.2592#page=6), Invent. Math. 179 (2010), 507–522. See (7) in the preprint.
