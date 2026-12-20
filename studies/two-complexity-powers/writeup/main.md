# Counterexamples and effective stability for 2-complexity

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We disprove both equalities in Zhang’s Conjecture 2 by expressions for $6^{16}$ and $10^{10}$ with 47 and 39 copies of 2. The resulting savings grow linearly along both families. Two further expressions improve the bounds for mixed products. We give the exact optimal saving from the four replacements. For any odd part we also bound explicitly when repeated doubling starts to increase complexity by exactly one at every step. A cubic inequality for the binary digit sum controls the powers of two that an expression can acquire at an addition.

## 1. The conjecture and its failure

Write $C(n)$ for the minimum leaf count of a binary tree of value $n$, with leaves labelled 2 and internal operations $+$ and $\times$. The domain is the positive even integers. Multiplication concatenates separate expressions, so two copies of the same factor incur twice its cost. Exponents in displayed expressions stand for repeated multiplication.

Zhang [1, p. 2] conjectured that for $m\geq 0$ and $r\geq 1$ the two left sides below equal $m+3r$ and $m+4r$, respectively. He proved these identities up to $r=7$ and $r=4$ and explicitly raised the possibility of failure for large powers.

**Theorem 1.** Throughout this same range,

$$ C(2^m6^r)\leq m+3r-\lfloor r/16\rfloor, \qquad (1)$$

$$ C(2^m10^r)\leq m+4r-\lfloor r/10\rfloor. \qquad (2)$$

Thus the equalities fail for each $m$, throughout $r\geq 16$ and $r\geq 10$ respectively. We make no claim about the earliest failures.

The separate stability problem concerns $C(2^h q)-h$ for fixed odd $q$. This sequence is nonincreasing for $h\geq 1$ and bounded below, so it stabilizes. Section 5 gives a computable cutoff in terms of a single expression for a multiple of $q$.

## 2. Four expression trees

**Proof of Theorem 1.** The main step is to build twice the odd part of each target. Define two expressions $P=2+2^2$ and $U=2+2^7$, with 3 and 8 leaves. Direct arithmetic gives

$$ 2\cdot 3^{16}=2+2^5(2+2^3(2+2^3))(2+2^2(2+2^2(2+2^{11}))), \qquad (3)$$

$$ 2\cdot 5^{10}=2+2P(2+2^3 U)(2+2PU). \qquad (4)$$

The factors after $2^5$ in (3) are 82 and 32810, using 8 and 18 leaves. Thus (3) has $1+5+8+18=32$ leaves. The two parenthesized factors in (4) are 1042 and 1562, using 12 and 13 leaves. The total is $1+1+3+12+13=30$.

Appending 15 doublings to (3) or 9 to (4) builds $6^{16}$ or $10^{10}$. Use as many disjoint copies as possible and build the residual factors as $6=P$ or $10=2+2^3$. Append $m$ doublings. Each full block saves one leaf, proving (1) and (2).

**Mixed powers.** Two additional identities give different exchanges between the exponents.

$$ 2\cdot 3^8\cdot 5=2+2^2(2+2^3(2+2^{11})), \qquad (5)$$

$$ 2\cdot 3^2\cdot 5^6=2+2^3(2+2^5)(2+2^2(2+2^8)). \qquad (6)$$

| Exponents $(r,s)$ | Leaves before scaling | Leaves for $6^r10^s$ |
|---|---|---|
| $(16,0)$ | 32 | 47 |
| $(0,10)$ | 30 | 39 |
| $(8,1)$ | 19 | 27 |
| $(2,6)$ | 22 | 29 |

The third and fourth rows save one leaf even though neither pure block fits. In particular, repeating the third construction $d$ times saves $d$ leaves on $6^{8d}10^d$, whereas the pure blocks alone would save at most $3d/5$.

## 3. The optimal use of the four replacements

Let $K(r,s)$ be the largest number of disjoint blocks from the table. For $r+s>0$ we have $C(2^m6^r10^s)\leq m+3r+4s-K(r,s)$. This optimizes only the four replacements. Put

$$ E=\min\{\lfloor(r+8s)/16\rfloor,\lfloor(5r+6s)/46\rfloor,\lfloor(2r+s)/10\rfloor\}. \qquad (7)$$

**Theorem 2.** We have $E-1\leq K\leq E$. To determine $K$, test whether $k=E$ blocks fit. For any $k\geq 0$, the test is as follows.

**(i)** If $r\geq 8k$, require $16k\leq r+8s$. **(ii)** If $r<2k$, require $10k\leq s+4\lfloor r/2\rfloor$. **(iii)** Otherwise write $r-2k=6z+d$, with $0\leq d<6$. Require

$$ 6k\leq s+5z+\epsilon,\qquad \epsilon={\bf 1}_{\{d\geq 4,\ z+2\leq k\}}. \qquad (8)$$

**Proof.** Write the four multiplicities in table order as $a,b,u,v$ with sum $k$. The costs in the two exponents are $16a+8u+2v$ and $10b+u+6v$. Each weight in (7) charges every block at least one, so $k\leq E$. In case (i) take $a=\max(0,k-s)$ and $u=k-a$. In (ii) each block saves at most 4 units of the second exponent per pair of units of the first, relative to $(0,10)$. Take $v=\lfloor r/2\rfloor$ and $b=k-v$.

In (iii), relative to $k$ copies of $(2,6)$, write $D=6a-4b+5u$ for the saving in the second exponent. Then $6D\leq 30z+5d-34a-14b$. If $D>5z$, this forces $a=0$, $b\leq 1$. With $b=0$ one has $u\leq z$. Thus $b=1$, forcing $u=z+1$, $d\geq4$, $z+2\leq k$. Conversely use $u=z+\epsilon$, $b=\epsilon$, $a=0$, filling the rest with $v$.

Finally $k=E-1$ always passes when $E>0$. Case (i) follows directly from the first weight. In (ii), $10k+10\leq s+2r$ and $2r-4\lfloor r/2\rfloor\leq2$. In (iii), $46k+46\leq5r+6s$, which reads

$ 36k+46\leq 30z+5d+6s\leq 30z+25+6s. $

Even $6k\leq s+5z$ follows. Both values occur, as $(4,5)$ gives $K=0<E=1$ and $(8,11)$ gives $K=E=2$.

## 4. A binary digit inequality

For $n>0$, let $w(n)$ be its number of binary ones. Carrying in a binary sum cannot increase weight. Thus $w(a+b)\leq w(a)+w(b)$ and $w(ab)\leq w(a)w(b)$ by expanding the product as a sum of shifts.

**Lemma 3.** If an expression has value $n$ and $c$ leaves, then

$$ n\leq 2^c,\qquad w(n)n^3\leq 8^c. \qquad (9)$$

If $n$ is not a power of two, then $4n\leq3\cdot 2^c$.

**Proof.** Every subtree has even value at least 2. Use structural induction with children of values $a\geq b$ and sizes $i,j$. The size bound follows from $a+b\leq ab$. The leaf satisfies (9), and multiplication preserves both inequalities. A product that is not a power of two inherits the factor $3/4$ from at least one child. For addition, the case $a=b=2$ gives a power of two, and otherwise $a\geq4$ gives $4(a+b)\leq3ab$.

For the weight bound at an addition, if $b\geq4$ then

$$ w(a+b)(a+b)^3\leq 16w(a)w(b)a^3\leq w(a)a^3w(b)b^3. $$

Indeed both weights are positive and $a+b\leq 2a$. When $a\geq4$, $b=2$, use $a+2\leq 3a/2$ and $w(a+2)\leq 2w(a)$. The factor $2(3/2)^3$ is below $8$, paid by the other child. At $a=b=2$, the sum has weight one.

**Lemma 4.** Define $R(n,c)=\lfloor 8^c/n^3\rfloor$. If the root is an addition and $n=2^h q$ with $q\geq3$, then $2h+1\leq c+R(n,c)$.

**Proof.** Keep the order $a\geq b$. Since $3\cdot2^h\leq2a$, we have $i\geq h+1$. If $h>j$, then $\lfloor a/2^j\rfloor=2^{h-j}q-1$ because $0<b\leq2^j$. This quotient ends in at least $h-j$ ones. Hence $h\leq j+w(a)$ in both cases. Finally $n\leq 2^j a$ and (9) imply $w(a)\leq R(n,c)$. Add the inequalities.

## 5. Effective stability under doubling

**Lemma 5.** Let an expression of size $c$ have value $2^H q$ with $q$ odd and $q\geq3$. There is an expression of size $y$ for $2^h q$ with

$$ h\leq H,\qquad y+H-h\leq c,\qquad 2h+1\leq y+R(2^h q,y). \qquad (10)$$

**Proof.** Induct on the tree. A root addition already satisfies (10) by Lemma 4. At multiplication, a pure power child $2^d$ uses at least $d$ leaves by (9), so it may be removed and its exponent added to the number of released doublings. When neither child is a pure power, multiply the two reduced expressions. The retained exponents add and so do the retained sizes.

To check the last inequality, write $R_1,R_2$ for the two retained ratios rounded down. Both are at least 2 by the gap bound of Lemma 3, since $(4/3)^3>2$. The new ratio rounded down is at least $R_1R_2\geq R_1+R_2$. This proves (10) by addition. Unique factorization identifies the odd part at every step.

**Theorem 6.** Suppose an expression of size $s+t$ gives $2^s q$ with $q\geq3$ odd. For any $H,k\geq0$ satisfying the displayed condition,

$$ H+1\geq\max\{s,t+R(q,t)\}\quad\Longrightarrow\quad C(2^{H+k}q)=C(2^H q)+k. \qquad (11)$$

**Proof.** Take an optimal expression of size $c$ at $H+1$. Extending the given expression shows $c\leq H+1+t$. Apply (10) at $H+1$. The retained size satisfies $y\leq h+t$, so $R(2^h q,y)\leq R(q,t)$. Consequently

$$ h+1\leq t+R(q,t)\leq H+1. $$

Extend the reduced expression to exponent $H$ using $H-h$ leaves. Its cost is at most $c-1$. The reverse inequality comes from one doubling. Iterating this one-step identity proves (11).

## 6. Consequences and verification

The choice $s=1$ and $t=C(2q)-1$ gives an explicit cutoff

$$ H_0=t+\lfloor 8^t/q^3\rfloor-1. \qquad (12)$$

Taking $t=q-1$ instead uses only the sum of $q$ leaves. These cutoffs are sufficient and can be quite loose. For example, $q=3$ gives $H_0=3$, although Zhang’s theorem yields stability from $H=1$. For $q=1$, the identity $C(2^h)=h$ for $h\geq1$ follows directly from (9).

Zhang’s Question 3 asks about existence of a stable translate in a wider model with leaves labelled by a fixed integer greater than 1. Qualitative existence is also addressed in [2]. Here (11) supplies a quantitative bound in the binary model. The two directions are compatible with Theorem 1. At each fixed odd part the difference eventually stops decreasing, while varying the odd part permits arbitrarily large improvements over the proposed formulas.

**Formal verification.** The Lean relation `Build n c` has exactly three constructors. The leaf represents 2 and both binary operations add the two costs. Existence for every positive even input follows by addition. The function `cost` takes the least feasible size on this domain. The auxiliary empty product is eliminated by a value test before any bound is asserted about a nonempty expression.

The proposition `Twos.conjecture_two` reproduces [1, p. 2]. The declarations `both_false` and `refutation` distinguish the individual and combined claims. The block calculation uses `packing_test`, `best` and `mixed_best`. The quantitative argument uses `Build.cubic`, `compress`, `stable` and `stable_cutoff`. The accompanying Python computations serve only as independent finite checks.

### References

[1] P. Zhang. [The 2-Complexity of Even Positive Integers](https://math.colgate.edu/~integers/y109/y109.pdf#page=2). INTEGERS 24 (2024), A109. [DOI 10.5281/zenodo.14340011](https://doi.org/10.5281/zenodo.14340011).

[2] The Omega Institute. [Zhang L-Complexity Eventual Stability](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Congruence/ZhangLComplexityEventualStability.html). trureturing, Theorem 1.5, accessed 19 December 2026.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
