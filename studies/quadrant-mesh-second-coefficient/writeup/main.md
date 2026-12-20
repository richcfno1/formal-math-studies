# Quadrant mesh statistics on 132-avoiding permutations

*Technical note accompanying the Lean formalization.*

**Result.** We answer the question posed just before Theorem 11 of Kitaev, Remmel and Tiefenbruck [1]. A transfer identity moves a requirement from the upper right quadrant to the upper left while preserving the complete distribution. We then evaluate the second highest coefficient for every threshold, including the first length at which the polynomial is linear.

## 1. The second highest coefficient

For a permutation avoiding 132, a match at a position requires at least $a$ larger entries on its right, $b$ larger entries on its left, and one smaller entry on its left. There is no restriction on smaller entries to its right. Write $Q_n(a,b)$ for the sum of $x$ raised to the number of matches over these permutations. This is the polynomial for $\mathrm{MMP}(a,b,1,0)$ in [1].

**Theorem 1.** For all $n,\ell\geq0$ we have

$$Q_n(1,\ell)=Q_n(0,\ell+1). \qquad (1)$$

Put $C_i=\binom{2i}{i}/(i+1)$. For $n\geq\ell+4$ the degree is $n-\ell-2$ and the leading coefficient is $C_{\ell+1}$. The next coefficient is

$$C_{\ell+1}\binom{n-\ell-1}{2}+2(C_{\ell+2}-C_{\ell+1}). \qquad (2)$$

The two-quadrant statistics in [2] will be used to organize the proof. The leading term agrees with Theorem 9(ii) of [1]. Before Theorem 11 the authors conjecture that a formula exists for general $\ell$. Formula (2) recovers the two previously displayed special cases and gives a quadratic in the length for every fixed threshold.

## 2. Cutting at the maximum

A permutation avoids 132 if no three positions in increasing order carry values $y,z,w$ with $y<w<z$. Cut a nonempty permutation at its largest entry. If $i$ entries occur to its left and $j$ to its right, every entry in the left block exceeds every entry in the right block. Otherwise the intervening maximum completes a forbidden triple.

Conversely, take two avoiders of lengths $i,j$. Increase every left value by $j$, insert the maximum and append the right block. A forbidden triple cannot have its middle position at the maximum by separation. If the middle position belongs to either block, a triple crossing the cut would again contradict separation. This is a bijection for $i+j=n-1$.

Let the upper right requirement $a$ be zero or one. The maximum supplies a larger point to the right of each left position. In the right block all $i+1$ preceding external entries are larger. Thus the two block weights multiply as

$$Q_i(0,b)\,Q_j(a,\max(0,b-i-1)). \qquad (3)$$

The maximum contributes one additional factor $x$ precisely when $a=b=0$ and $i>0$. Summing gives the recurrence used below. This derives the relevant specialization of [1, Eq. (5)] directly from the patterns.

There must be at least $b+1$ entries before a match and at least $a$ after it. Hence the degree is at most $\max(0,n-b-a-1)$. In particular the polynomial equals $C_n$ when $n\leq b+a+1$, using the Catalan recurrence supplied by the same cut.

## 3. Two families indexed by excess length

Shift the length parameter so the two families have the same degree bound. Set

$$A_l(s)=Q_{l+s}(0,l),\quad B_l(s)=Q_{l+1+s}(1,l). \qquad (4)$$

Use $F_l=\sum_{s\geq0}A_l(s)z^s$ and $G_l=\sum_{s\geq0}B_l(s)z^s$. All series are formal in $z$, with polynomial coefficients in $x$. Write $N=F_0$ and $H_l=\sum_{i=0}^l C_i F_{l-i}$.

In $A_{l+1}$, left lengths $i\leq l$ contribute $H_l$. The left block is too short for a match. For $i=l+1+u$, the right block has length $s-1-u$ and its upper left restriction is exhausted. Thus

$$F_{l+1}=H_l+zNF_{l+1}. \qquad (5)$$

In $B_l$, left lengths $i<l$ give the sum in (6). Among the remaining terms, the empty right block contributes $F_l$. If both $i=l+u$ and $j=1+v$, then $s=u+v+1$, and the product uses $G_0$. We obtain

$$G_l=\sum_{i=0}^{l-1} C_iG_{l-i-1}+(1+zG_0)F_l. \qquad (6)$$

Put $D=1+zG_0$. Taking $l=0$ in (6) gives $G_0=DN$. Consequently $D=1+zND$, and (5) gives $F_{l+1}=DH_l$. Both assertions can also be proved by multiplying and cancelling common additive terms.

## 4. Transfer of one quadrant requirement

We prove by strong induction on $l$ that

$$DF_l=C_lN+zNF_{l+1}. \qquad (7)$$

At zero this is $DN=N+zNF_1$, since $F_1=DN$. Suppose (7) holds through $l$. Multiplying the definition of $H_l$ by $D$ and using $C_{l+1}=\sum_{i=0}^{l} C_i C_{l-i}$ gives

$$DH_l=C_{l+1}N+zN W,\quad W=\sum_{i=0}^{l}C_i F_{l+1-i}.$$

Multiply once more by $D$. Use $D=1+zND$ on the first term and note $H_{l+1}=W+C_{l+1}N$. The result is

$$DF_{l+1}=C_{l+1}N+zND H_{l+1},$$

which is (7) at the next index.

Now substitute (7) into (6), using $G_j=F_{j+1}$ inductively for smaller indices. The finite sum supplies exactly the first $l$ terms of $H_l$, and $C_lN$ supplies the last. Equation (5) finishes the induction. Hence $G_l=F_{l+1}$, which implies (1) at lengths $n\geq l+1$. Shorter lengths give constant polynomials on both sides.

This is an identity of distributions. For example the increasing permutation of length three has one match for $(a,b)=(1,0)$ and none for $(0,1)$.

## 5. The starting row

Write $P_s=A_0(s)$, so $P_0=P_1=1$. In this case only the smaller entry on the left is required. When the left block is nonempty the maximum itself matches. For $s\geq0$, (3) yields

$$P_{s+2}=P_{s+1}+xP_{s+1}+x\sum_{i=0}^{s-1} P_{i+1}P_{s-i}. \qquad (8)$$

The first two terms come from an empty left or right block, respectively. Since $P_{i+1}$ has degree at most $i$, the only contribution at degree $s+1$ comes from the second term. Inducting from $P_1$ shows that each $P_{s+1}$ has degree $s$ and leading coefficient one.

For $s\geq1$, take degree $s$ in (8). The first term contributes one. Each of the $s$ inner products contributes one after the shift by $x$. The second term passes on the previous second coefficient. With $P_2=1+x$, this proves

$$[x^{s-2}]P_s=\binom{s}{2}\quad(s\geq2). \qquad (9)$$

For example (8) gives

$P_3=1+3x+x^2,\qquad P_4=1+6x+6x^2+x^3.$

In $P_4$ the two interior products contribute two units to the coefficient of $x^2$. The empty left block contributes one and the empty right block contributes three. This argument uses only the splitting rule.

## 6. The two endpoints

Write $M_l(s)=[x^{s-1}]A_l(s)$ for $s\geq2$. By (5) the term outside $H_l$ contributes to $A_{l+1}(s)$ the polynomial

$$R_{l+1}(s)=\sum_{u=0}^{s-1} A_{l+1}(u)P_{s-1-u}. \qquad (10)$$

Each summand has degree at most

$$\max(0,u-1)+\max(0,s-2-u).$$

This is at most $s-2$. It follows that the highest coefficients satisfy $M_{l+1}(s)=\sum_{i=0}^{l} C_i M_{l-i}(s)$. The starting value is one by Section 5. The Catalan recurrence now gives

$$M_l(s)=C_l\quad(s\geq2). \qquad (11)$$

For $s\geq3$, the only summands in (10) that can reach degree $s-2$ are $u=0$ and $u=s-1$. At zero the left factor is the constant $C_{l+1}$ and the right one is monic. At the other endpoint $P_0=1$ and (11) applies. Therefore

$$[x^{s-2}]R_{l+1}(s)=2C_{l+1}. \qquad (12)$$

The assumption on $s$ ensures that at each endpoint the factor indexed by $s-1$ lies in the range of (11). When $s=2$ we will use the total number of permutations instead.

## 7. Summing the second coefficients

Fix $s\geq3$ and set $U_l=[x^{s-2}]A_l(s)$. By (5), (9) and (12),

$$U_0=\binom{s}{2},\quad U_{l+1}=\sum_{i=0}^{l} C_i U_{l-i}+2C_{l+1}. \qquad (13)$$

The useful quantity is $U_l+2C_l$. We claim

$$U_l+2C_l=C_l\binom{s}{2}+2C_{l+1}. \qquad (14)$$

It holds at zero. Multiply the identity at index $l-i$ by $C_i$ and sum from zero to $l$. The left side becomes $U_{l+1}$ by (13). On the right the first term sums to $C_{l+1}\binom{s}{2}$. The remaining convolution uses

$$\sum_{i=0}^l C_i C_{l+1-i}=C_{l+2}-C_{l+1}.$$

This proves (14) by induction. Now use (1), replace $l$ in (14) by $\ell+1$, and put $s=n-\ell-1$. We obtain (2). The Catalan numbers are positive and nondecreasing by their recurrence. The binomial term is positive, so the computed coefficient really is the second highest nonzero coefficient.

For $\ell=1$ the answer is $2\binom{n-2}{2}+6$. For $\ell=2$ it is $5\binom{n-3}{2}+18$, in agreement with [1, Theorems 8 and 11].

## 8. The boundary and a numerical check

At $n=\ell+3$, (11) and the degree bound give a linear polynomial with coefficient $C_{\ell+1}$ at degree one. The sum of the coefficients is $C_n$. Thus

$$Q_{\ell+3}(1,\ell)=C_{\ell+3}-C_{\ell+1}+C_{\ell+1}x. \qquad (15)$$

For $n\leq\ell+2$ the polynomial is constant. These cases determine the range in which a second coefficient exists. At length nine the following table lists the last two nonzero coefficients in descending order of degree.

| $\ell$ | Degree | Leading | Second |
|---|---|---|---|
| 0 | 7 | 1 | 30 |
| 1 | 6 | 2 | 48 |
| 2 | 5 | 5 | 93 |
| 3 | 4 | 14 | 196 |
| 4 | 3 | 42 | 432 |
| 5 | 2 | 132 | 990 |
| 6 | 1 | 429 | 4433 |

A direct enumeration visits 409,114 permutations of lengths zero through nine and selects 6,918 avoiders. It compares the two match counts by histogram in 65 parameter pairs, using the inequalities on each side of every position. This check does not use the decomposition at the maximum.

## 9. Formal verification

The Lean development uses natural-number lists that permute the range from zero to $n-1$. Relabelling by adding one preserves all comparisons. A position is specified by a prefix, the value and a suffix. **Avoid** excludes a smaller prefix value and an intermediate suffix value at every such cut. **Hit** counts the required strictly larger and smaller entries. A zero threshold on the fourth quadrant is automatic.

The proof of **convolution** establishes a bijection of finite indexing sets, including uniqueness of both component permutations. The proof of **split_score** handles the effects of both blocks on each other. Their combination gives **recursion** for the polynomial defined by a finite sum over the avoiders.

The formal power series argument takes place over polynomials with natural coefficients. The theorem **distribution** proves (1) at every length. The theorem **journal** proves that the coefficient immediately below the actual degree is positive and has the stated value. The theorem **exact_count** expresses this value as the cardinality of a set of permutations. The theorem **boundary** handles (15).

The separate enumeration checks examples only. All the stated identities in the two length parameters have unbounded proofs.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] S. Kitaev, J. Remmel and M. Tiefenbruck. [Quadrant Marked Mesh Patterns in 132-Avoiding Permutations III](https://math.colgate.edu/~integers/p39/p39.pdf#page=14). INTEGERS 15 (2015), A39, p. 14, immediately before Theorem 11.

[2] The same authors. [Quadrant Marked Mesh Patterns in 132-Avoiding Permutations II](https://math.colgate.edu/~integers/p16/p16.pdf#page=25). INTEGERS 15 (2015), A16, Theorem 16.

[3] The same authors. [Preprint of Part III, arXiv:1303.0854](https://arxiv.org/abs/1303.0854).
