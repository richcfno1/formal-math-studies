# Cyclotomic orders for partitions with short profile steps

*Technical note accompanying the Lean formalization.*

**Formal reproof.** An earlier [Lean formalization](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/INT_20_A78.lean) already treats both conjectures, including the counterexample and corrected congruence.

**Result.** We determine the exact powers of the third and ninth cyclotomic polynomials dividing the generating polynomials for partitions that are simultaneously 3-distinct and 3-flat. We independently reprove Keith’s Conjecture 1 [4] and the first clause of Conjecture 2. The second clause holds precisely when its index is divisible by 3. A parity calculation with 270 states of the coefficient sequence witnesses all the required nondivisibilities at the ninth cyclotomic polynomial. Lean checks the recurrence, the finite certificate and the extension to every index.

## 1. The questions

Let $P_N(q)$ count partitions by weight, with largest part at most $N$. Include the empty partition. Each positive part size may occur once or twice if present. Consecutive occupied sizes differ by at most 2, and the smallest occupied size is at most 2. This is the polynomial denoted by Keith [1] using the conditions 3-distinct and 3-flat. Work throughout in $\mathbb{Z}[q]$, and put

$$ E=1+q+q^2,\qquad Q=1+q^3+q^6. $$

Write $\nu_R(P)$ for the largest exponent $j$ such that $R^j$ divides $P$.

**Theorem 1.** For all $N\geq0$ the two orders are

$$ \nu_E(P_N)=N\bmod 3,\qquad \nu_Q(P_N)=\mathbf{1}_{N\equiv7\pmod{9}}. \qquad (1)$$

For integers $k\geq0$ the following corrected equivalence holds.

$$ P_{3k}\equiv P_{3k+3}\equiv P_{3k+6}\pmod{Q}\quad\Longleftrightarrow\quad 3\mid k. \qquad (2)$$

Thus the proposed unrestricted congruence in [1, p. 7] already fails for $k=1$. Section 2 also recovers both of the more precise congruences on p. 6 of [1], and supplies the next nonzero term in the class $N\equiv2\pmod{3}$.

## 2. The recurrence and the first coefficients

Put $H_n=1+q^n+q^{2n}$. We use the recurrence from [1, p. 4] in the form

$$ P_n=H_n(P_{n-1}-P_{n-3})+P_{n-3}\qquad(n\geq3). \qquad (3)$$

The initial polynomials are $P_0=1$, $P_1=H_1$ and $P_2=H_2H_1$. Removing all copies of a present size $n\geq3$ leaves a partition with largest size $n-1$ or $n-2$. Conversely such a partition can receive either one or two copies. Partitions without $n$ contribute $P_{n-1}$. This proves (3), including the cut at the empty partition.

Define integer sequences

$$ B_k=(-2)^k,\qquad D_0=0,\quad D_k=3B_{k-1}\binom{k+1}{2}\quad(k\geq1), $$

$$ F_k=\sum_{j=0}^k(3j+1)B_j,\qquad T_k=\sum_{j=0}^k(3j+2)F_j. $$

**Theorem 2.** For every $k\geq0$ we have

$$ P_{3k}\equiv B_k+D_k(1-q^3)\pmod{E^2}, \qquad (4)$$

$$ P_{3k+1}\equiv F_k E\pmod{E^2}, \qquad (5)$$

$$ P_{3k+2}\equiv -q T_k E^2\pmod{E^3}. \qquad (6)$$

For positive $k$, factoring $B_{k-1}$ out of the right side of (4) gives the first printed expression in Conjecture 1. At $k=0$, the definition of $D_0$ avoids any negative exponent. Formula (6) gives a test for strict divisibility in the remaining class. For instance $T_0=2$ and $T_1=-33$, so the leading residues of $P_2$ and $P_5$ after removing $E^2$ are $-2q$ and $33q$.

## 3. Proof at the third cyclotomic polynomial

First reduce modulo $E^2$. Put $d=q^3-1=(q-1)E$, so $d^2=dE=0$ in the quotient. Using $q^{3k}=1+kd$ and expanding $H_{3k+r}$ gives

$$ H_{3k}=3+3kd,\quad H_{3k+1}=(3k+1)E,\quad H_{3k+2}=-(3k+2)qE. \qquad (7)$$

For example, the coefficients of $k$ in the last two cases are $d(q+2q^2)$ and $d(q^2+2q^4)$. Dividing the expressions by $E$ before reducing modulo $E$ gives 3 and $-3q$.

Prove (4), (5) and $P_{3k+2}\equiv0\pmod{E^2}$ simultaneously. The initial values give the case $k=0$. At $3k+3$, equation (3) multiplies $P_{3k}$ by $-2-3(k+1)d$, giving the new coefficients

$$ B_{k+1}=-2B_k,\qquad D_{k+1}=-2D_k+3(k+1)B_k. $$

The latter recurrence follows from Pascal’s identity. At $3k+4$ the coefficient of $E$ increases by $(3k+4)B_{k+1}$. At $3k+5$ both factors of the product in (3) vanish modulo $E$, as required.

To lift the last congruence to (6), use (3) modulo $E^3$. In a product of two multiples of $E$, both factors need only be known modulo $E^2$. At $3k+5$ the product contributes $-(3k+5)qF_{k+1}E^2$. At the start, $H_2H_1\equiv-2q E^2\pmod{E^3}$. Summing gives (6).

**Nonvanishing.** Set $f_k=(-1)^kF_k$ and $t_k=(-1)^kT_k$. Then $f_0=1$ and $f_{k+1}=(3k+4)2^{k+1}-f_k$. Induction gives $0<f_k\leq(3k+1)2^k$ and $f_{k+1}>f_k$. Since $t_0=2$ and $t_{k+1}=(3k+5)f_{k+1}-t_k$, we obtain $0<t_k\leq(3k+2)f_k$. After removing the displayed powers of $E$ the three leading residues are nonzero polynomials of degree below 2. This proves the first order in (1).

## 4. A cycle at the ninth cyclotomic polynomial

Work now modulo $Q$. We have $q^9=1$, since $q^9-1=(q^3-1)Q$. The coefficients $H_n$ therefore depend only on $n\bmod 9$. Both $H_3$ and $H_6$ vanish. Equation (3) gives

$$ P_{9k}=P_{9k+3}=P_{9k+6}=A \pmod{Q}, \qquad (8)$$

where $A$ depends on $k$. The three positions $9k+1,9k+4,9k+7$ have a common preceding value $A$. At each of these positions (3) takes the form

$$ P_n-A=(1-H_n)(P_{n-3}-A). $$

For the initial position use $P_{-2}=0$, which gives $P_1=H_1$ as desired. The product of the three multipliers is

$$ -q^{12}(1+q)(1+q^4)(1+q^7)=1\pmod{Q}. \qquad (9)$$

Indeed the last three factors multiply to $1+q^3$. To see this, the sum of their three individual powers is $qQ$, the sum of pairwise products is $q^5 Q$, and the triple product is $q^{12}=q^3$ in the quotient. Finally $-q^3(1+q^3)=1$ there. Hence $P_{9k+7}=P_{9k-2}$ modulo $Q$ and induction from zero proves the required divisibility for every $9k+7$.

**The block boundary matters.** Equality in (8) is confined to its block. Direct expansion illustrates the first change. Modulo $Q$ one finds

$$ P_3=P_6=1,\qquad P_9=7+9q-9q^2+18q^4+9q^5. $$

It remains to prove that every successive block changes value, that $Q$ divides no other class, and that its order is exactly one whenever present. We do this by a finite calculation over the field of two elements.

## 5. A finite certificate over two elements

For a polynomial $P$, let $a_j(P)$ be the sum modulo 2 of the coefficients of all powers with exponent congruent to $-j$ modulo 18. Use cyclic indices $j$. With $a_j=a_j(P)$, define two tests

$$ V_j(P)=a_j+a_{j+3}+a_{j+9}+a_{j+12},\qquad U_j(P)=a_j+a_{j+6}. $$

If $Q$ divides $P$ then all $V_j(P)$ vanish. Expanding the four terms on a multiple of $1+q^3+q^6$ pairs every summand twice. If $Q^2$ divides $P$ then all $U_j(P)$ vanish by the same calculation with $Q^2\equiv1+q^6+q^{12}$ modulo 2. These are necessary tests, which suffices for exclusion.

**Reproduction.** Put $a_{n,j}=a_j(P_n)$. Begin with two zero rows for $n=-2,-1$, and $a_{0,j}=\mathbf{1}_{j=0}$. In characteristic two, (3) and the initial values give, for every $n\geq1$,

$$ a_{n,j}=a_{n-1,j}+\sum_{h=1}^2(a_{n-1,j+hn}+a_{n-3,j+hn}). \qquad (10)$$

Generate rows through 278. Rows 270, 271 and 272 agree with rows 18, 19 and 20. As 252 is divisible by 18, (10) proves period 252 from row 18 onward. For each $0\leq n<270$ the following finite tests succeed.

| Condition | At least one successful index $j$ |
|---|---|
| $n\bmod9\ne7$ | $V_j(P_n)\ne0$ |
| $n\bmod9=7$ | $U_j(P_n)\ne0$ |
| $n\bmod9=0$ | $V_j(P_n)\ne V_j(P_{n+9})$ |

The first two tests need only $0\leq j\leq5$, the last only $0\leq j\leq2$. All tests extend by periodicity. The first two give the second order in (1). The last makes consecutive blocks in (8) unequal. The three entries in (2) stay in a single block precisely when $3$ divides $k$, proving (2).

## 6. Formal verification and scope

**Semantics.** A partition is represented by a list of occupied sizes in strictly decreasing order. A Boolean records whether each occurs once or twice. The empty suffix has top size zero. Thus the condition that each jump is at most 2 also controls the smallest part. The inductive enumeration in `Partitions.lean` is proved equivalent to this definition by `mem_parts`. A disjoint decomposition then proves (3) for the actual finite generating polynomial.

**The certificate.** The array in `Table.lean` stores row $n$ as an integer with bit $j$ equal to $a_{n,j}$. For example, the first four integers are 1, 196609, 176129 and 191681. The proposed extension reads row $18+((n-18)\bmod252)$ at all $n\geq18$. The proof checks the first three rows, all recurrence transitions, and each witness in Section 5 by kernel reduction. Induction proves equality to the true coefficient parities at every index. No assumption of periodicity enters the result.

The final statements include `Profile.conjecture_one`, `conjecture_two`, `corrected_two` and `both_orders`. Independent integer computations enumerate the partitions directly through $N=12$, check residues through $N=39$ and regenerate all three arrays. They are separate from the Lean proof.

**Literature.** Keith’s earlier question [2] concerns a generating function. An online discussion [3] also considers this earlier problem. The two conjectures studied here concern exact orders and congruences for bounded polynomials in [1]. An existing formalization [4] proves Conjecture 1 and the first clause of Conjecture 2 and gives a counterexample and correction for the second. We claim no priority. The further request in [1] for explicit matchings of partitions is separate and remains outside the present proof.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] W. J. Keith, [A Note on Partitions with Short Profile Steps](https://math.colgate.edu/~integers/u78/u78.pdf#page=6), INTEGERS 20 (2020), A78, pp. 3-4, 6-7. [Conjecture 2](https://math.colgate.edu/~integers/u78/u78.pdf#page=7).

[2] W. J. Keith, [Partitions into Parts Simultaneously Regular, Distinct, and/or Flat](https://arxiv.org/abs/1911.04755), arXiv:1911.04755.

[3] ProbXiv, [Discussion of the generating-function question](https://probxiv.com/problems/partitions-into-parts-simultaneously-regular-distinct-and-or-flat-3), 17 August 2026.

[4] wray-lee. [Formal results on both of Keith’s conjectures](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/INT_20_A78.lean). Lean 4, a5c7084.
