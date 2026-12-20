# The largest coefficients of products of nested partial sums

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Fried proposed a greedy algorithm for finding a largest monomial coefficient in a product of nested partial sums. We prove its correctness for every way of breaking ties. The proof transfers a single unit at the last crossing of two sequences of partial sums. It works also with an arbitrary multiplicity of the last linear factor. At each fixed degree, a local maximum under single-unit transfers is global. An equality version yields a test for nonuniqueness and two distinct maxima at degree 34.

## 1. The question and the algorithm

Use zero-based indices throughout. Put $L_j=X_0+\cdots+X_j$ and

$$P_n=\prod_{j=0}^{n-1}L_j,\qquad m_n=\max_a [X^a]P_n.\qquad (1)$$

The variables in [1] are numbered from one. Fried conjectured on p. 2 that the coefficients produced by Algorithm 1 on p. 12 equal $m_n$. Section 3, question 2, asks for a proof or counterexample. We give a proof.

Start from exponent vector $(1)$ with score one. Given a row of length $n\geq1$, append a zero to obtain $a=(a_0,\ldots,a_n)$. Retain index $i$ precisely when

$$(i=0\ \mathrm{or}\ a_i\neq a_{i-1})\quad\mathrm{and}\quad (i=n\ \mathrm{or}\ a_i=a_{i+1}).\qquad (2)$$

At each retained index try $a+e_i$, where $e_i$ is the unit vector, and compute its coefficient in $P_{n+1}$. Select any candidate with maximum score. This is the three-branch rule in [1], with the two boundary cases written so that no nonexistent entry is inspected. A candidate and its score keep the same index, including at a tie.

**Theorem 1.** There is always a retained index. For every $n\geq1$, the recorded score is $m_n$ in every run of Algorithm 1.

A numerical error in the worked step on p. 11 of [1] affects its choice of monomial. Section 6 recalculates that step directly from (1). The rule of Algorithm 1 itself gives the correct choice.

## 2. A formula for a repeated last factor

For $n,t\geq0$ consider $P_nL_n^t$. Let $C_t(a)$ denote its coefficient at $a$ for this fixed $n$. It vanishes unless $a$ is supported on $0,\ldots,n$ with total $n+t$. Define

$$S_j(a)=\sum_{i<j}a_i,\qquad u_j(a)=S_{j+1}(a)-j,\qquad 0\leq j<n.$$

Use zero for a negative $u_j$. Put $W_l(a)=\prod_{j<l}u_j(a)$ for $l\leq n$, and $D(a)=\prod_{i=0}^n a_i!$.

**Lemma 1.** For vectors with the stated support and total,

$$C_t(a)D(a)=t!\,W_n(a).\qquad (3)$$

Such a vector is feasible, meaning that its coefficient is positive, precisely if $S_{j+1}(a)\geq j+1$ for every $j<n$.

Here is a telescoping proof to make the equality with polynomial coefficients explicit. Write

$$B_l(i)=\prod_{j<l}\max(0,u_j(a)-\mathbf{1}_{i\leq j}).$$

For $a_i>0$ this is $W_l(a-e_i)$. We claim

$$\sum_{i<l} a_iB_l(i)=\max(0,S_l(a)-l)W_l(a).\qquad (4)$$

Both sides are zero at $l=0$. Going from $l$ to $l+1$, the old terms acquire the common factor $\max(0,u_l-1)$ and the new term is $a_l W_l\max(0,u_l-1)$. If $S_l\geq l$, the combined multiplier of $W_l\max(0,u_l-1)$ is $S_l-l+a_l=u_l$. If $S_l<l$, then $W_l=0$ since its last factor is zero. This proves (4).

For total $n+t+1$, the final summand with $i=n$ has $B_n(n)=W_n$. Adding it to (4) yields

$$\sum_{i=0}^{n} a_iB_n(i)=(t+1)W_n(a).\qquad (5)$$

## 3. From the formula to a greedy step

**Completion of Lemma 1.** Multiplication by $L_n$ gives

$$C_{t+1}(a)=\sum_{i:\,a_i>0} C_t(a-e_i).$$

This recurrence first proves the support and total requirements by induction. Multiply by $D(a)$, apply (3) at $t$ and then (5). This gives (3) at $t+1$. To initialize each new $n$, use $P_{n+1}=P_nL_n$. The appended exponent is zero, so the additional factor $u_n$ is one. If the appended exponent is positive, both the coefficient and the added factor vanish at the prescribed total. The empty product starts the induction.

**Lemma 2.** Let $a$ be feasible at $t$ and $b$ feasible at $t+1$. There exist $i$ and a feasible vector $c$ at $t$ such that $b=c+e_i$ and

$$C_{t+1}(b)C_t(a)\leq C_t(c)C_{t+1}(a+e_i).\qquad (6)$$

Choose the largest $i$ with $S_i(b)\leq S_i(a)$. The zero prefix qualifies and the full prefix does not, so $0\leq i\leq n$. Then $b_i>a_i$ and $c=b-e_i$ has $c_i\geq a_i$. All prefixes ending before $i$ are unchanged. All longer prefixes of $c$ are at least those of $a$. Thus $c$ is feasible.

For $j\geq i$ and $j<n$ we have $u_j(c)\geq u_j(a)>0$. Consequently

$$(u_j(c)+1)u_j(a)\leq u_j(c)(u_j(a)+1).$$

Multiplying these inequalities, and including the identical earlier factors, gives $W_n(b)W_n(a)\leq W_n(c)W_n(a+e_i)$. Also $D(b)=(c_i+1)D(c)$ while $D(a+e_i)=(a_i+1)D(a)$. Since $c_i\geq a_i$, substitution in (3) proves (6).

The choice of the last crossing is important. Subtracting at the first index with excess need not leave later prefix constraints intact.

## 4. Why the discarded candidates are safe

If $a$ maximizes $C_t$, (6) implies $C_{t+1}(b)\leq C_{t+1}(a+e_i)$. Thus the best unrestricted increment attains the global maximum at $t+1$. If $b$ itself is optimal, equality holds and $c$ must also be optimal. Repeating backwards proves that every optimum can be reached from some optimum at $t=0$ by unrestricted greedy increments.

For the pruning step assume $a$ is weakly decreasing. Write $G_i=C_{t+1}(a+e_i)$. All these numbers are positive. The only prefix factor distinguishing neighbors $i$ and $i+1$ is the one at $j=i$. Formula (3) gives

$$G_i(a_i+1)u_i=G_{i+1}(a_{i+1}+1)(u_i+1),\qquad i<n.\qquad (7)$$

Inside a constant run, $G_i>G_{i+1}$. At a strict drop $a_i>a_{i+1}$, feasibility gives $S_i(a)\geq i$ and hence $u_i\geq a_i$. Thus

$$(a_{i+1}+1)(u_i+1)\leq a_i(u_i+1)\leq(a_i+1)u_i.$$

In this case $G_i\leq G_{i+1}$. Choose the rightmost unrestricted maximizing index. It is first in its run since the preceding equal entry would improve the score. If it is not final, it cannot precede a drop since the next index would do at least as well. It therefore passes (2).

**Proof of Theorem 1.** At least one unrestricted maximizer is retained. Every maximum among the retained candidates has the same optimal score. The first test in (2) keeps the incremented vector weakly decreasing. The base row $(1)$ is optimal and decreasing. Viewing a degree-$n$ row with a zero appended as an exponent of $P_nL_n^0$, the result just proved gives the next row since $P_nL_n=P_{n+1}$. This proves the induction for arbitrary choices at ties.

The argument only needs a weakly decreasing input for the pruning step. It also works for arbitrary $t$ with the same $n+1$ variables when weakly decreasing order is maintained.

## 5. A local criterion at fixed degree

Write $a^{i\to j}=a-e_i+e_j$, requiring $a_i>0$ and $i\ne j$. This time both vectors have the same total $n+t$.

**Theorem 2.** A feasible $a$ is globally optimal for $C_t$ if and only if

$$a_i W_n(a^{i\to j})\leq (a_j+1)W_n(a)\qquad (0\leq i,j\leq n,\ i\ne j,\ a_i>0).\qquad (8)$$

An optimum is unique if and only if all these inequalities are strict.

**Proof.** By (3), (8) is exactly the condition that no single transfer improve the coefficient. Let $a,b$ be distinct vectors of the same support range and total. After exchanging names if necessary, find a first strict excess $S_{i+1}(a)>S_{i+1}(b)$. Take the first later $j$ such that $S_{j+1}(a)\leq S_{j+1}(b)$. Then $a_i>b_i$, $b_j>a_j$. On the interval $i\leq l<j$, the partial sums of $a$ exceed the corresponding ones of $b$ by at least one.

Put $a'=a^{i\to j}$ and $b'=b^{j\to i}$. For a changed prefix with positive low factor, $(u_l(a)-1)(u_l(b)+1)\geq u_l(a)u_l(b)$. Zero factors cause no problem. The factorial denominators satisfy $D(a')D(b')\leq D(a)D(b)$ by the strict component differences. Hence

$$C_t(a)C_t(b)\leq C_t(a')C_t(b').\qquad (9)$$

The symmetric inequality persists upon restoring the names. If $a$ passes (8) and $b$ is better, then $b'$ does at least as well as $b$ and decreases $\sum_i\max(0,b_i-a_i)$. Iteration gives a contradiction since this gap vanishes only at $b=a$.

If both are optimal, (9) forces equality, giving an equally good neighbor of $a$. Conversely equality in a test at an optimum immediately supplies a distinct optimum. This proves both assertions.

## 6. Ties and a correction to the worked example

**Question 4 of [1].** The list of degrees with a tie observed below 30 is incomplete for the full sequence. At degree 34 two maximizing vectors are

$$a=(4,4,3,3,2^5,1^{10},0^{15}),\qquad b=(5,3,3,3,2^5,1^{10},0^{15}).$$

Here a superscript denotes repetition. Both satisfy (8), and $b=a^{1\to0}$. For a short certificate one can use $P_{34}=P_{34}L_{34}^0$ and pad each vector by a zero. For each pair $0\leq i,j\leq34$, compute the left side of (8) by multiplying $a_i$ by

$$\prod_{l=0}^{33}\max(0,S_{l+1}(a)+\mathbf{1}_{j\leq l}-\mathbf{1}_{i\leq l}-l).$$

Use the same expression for $b$. The Lean kernel checks all comparisons by reduction. For general degrees Theorem 1 supplies one optimum, after which (8) decides nonuniqueness using only quadratically many comparisons.

**The step from 15 to 16.** The vector in [1, p. 11] is $(3,3,2,2,1^5,0^6)$. Computing the coefficients in the printed candidate order gives the following, using the article's one-based positions.

| Incremented position | Coefficient in $P_{16}$ |
|---|---|
| 10 | 370594350 |
| 5 | 361267200 |
| 3 | 321126400 |
| 1 | 385351680 |

The last value replaces 48168960 in the illustration. It wins, agreeing with Table 2 of [1].

**Formal verification.** The formalization uses `MvPolynomial` over the naturals. Main statements include `Fried.conjecture`, `all_best`, `local_global`, `tie_iff`, `extra_tie` and `correction` in the same namespace. A separate dynamic program checks finite examples.

### Reference

[1] S. Fried, [On the Coefficients of the Distinct Monomials in the Expansion of x1(x1+x2) … (x1+…+xn)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Fried/fried3.pdf), Journal of Integer Sequences 25 (2022), Article 22.4.2, pp. 2, 4, 11–13.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
