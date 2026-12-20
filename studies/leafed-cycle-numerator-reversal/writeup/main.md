# Denominators and near-symmetry for leafed cycles

*Technical note accompanying the Lean formalization.*

**Result.** For a cycle with a single leaf and cycle length a power of two, Braun and coauthors conjectured a denominator and a reversal identity for a lattice-point series. We prove that the proposed denominator is reduced and determine the exact numerator degree. The reversal identity fails at every proposed length. We give the corrected formula for that denominator and a second identity for the denominator of the fundamental parallelepiped. Lean verifies the full argument starting with the Laplacian inequalities.

## 1. Statement and the first example

Attach a leaf to vertex zero of an $n$-cycle, $n=2^k$, $k\geq2$. Delete the leaf’s row and column from the Laplacian to get $L$. With indices taken cyclically, its rows act by

$$ (Lx)_i=2x_i-x_{i-1}-x_{i+1}+\mathbf{1}_{i=0}x_0. $$

Write $G_k(q)$ for the sum of $q^{x_0}$ over all $x\in\mathbb{Z}^n$ with $Lx\geq0$. For $p$ of degree $j$, appending a zero at the high end of the coefficient list and subtracting the reversed list gives the polynomial

$$ \Delta p(q)=p(q)-q^{j+1}p(1/q). $$

In the notation below, Conjecture 7.1 of [1] proposes $G_k=f_k/D_k$ with $\Delta f_k=(1-q^n)^{n-2}$.

$$ T_k=\prod_{i=0}^{k-1}(1-q^{2^{k-i-1}})^{2^i},\qquad D_k=(1-q^n)T_k. \qquad (1)$$

**Theorem 1.** The denominator $D_k$ works and has no common complex zero with the numerator $f_k$. This numerator has integer coefficients and satisfies

$$ \deg f_k=k2^{k-1}-1,\qquad \Delta f_k=T_k. \qquad (2)$$

The printed right side is symmetric while every such difference is antisymmetric. Already at $n=4$ the numerator is $1-q+q^2+q^3$, giving $\Delta f_2=1-2q+2q^3-q^4$.

## 2. From the cone to a cyclic congruence

We prove a coordinate description equivalent to the inverse matrix in [1, Proposition 5.2]. It is useful for checking the choice of vertex, the sign at the leaf and the statistic being counted. Put $c=Lx$, $s=\sum_jc_j$ and $u=\sum_j jc_j$, with all indices from zero through $n-1$. Then $s=x_0$ by summing the rows. We claim that the integer points of the cone correspond bijectively to

$$ c\in\mathbb{Z}_{\geq0}^n,\qquad n\mid u. \qquad (3)$$

Indeed, let $x_n=x_0$ and $t=x_n-x_{n-1}$. The rows with positive indices fix all the first differences by backward substitution. Summing these differences gives

$$ x_{i+1}-x_i=t+\sum_{j>i}c_j,\qquad x_i=s+it+\sum_j\min(i,j)c_j. \qquad (4)$$

Closure at $i=n$ requires $nt+u=0$. Conversely, given (3), take $t=-u/n$ and define $x$ by (4). The first differences recover each row with positive index, and the sum of the rows then gives $c_0$. The inverse uses only integer coordinates. In particular the exponent $x_0=s$ is nonnegative, and each fixed exponent has finitely many solutions.

## 3. Clearing the character denominators

Let $z$ be a primitive $n$-th root of unity. Orthogonality of the characters of the cyclic group expresses the series as

$$ G_k(q)=\frac{1}{n}\sum_{a=0}^{n-1}\frac{1}{A_k(a)},\qquad A_k(a)=\prod_{i=0}^{n-1}(1-qz^{ai}). \qquad (5)$$

For $|q|<1$ all the geometric series converge absolutely. Multiplying them gives the term $q^s z^{au}$ for each vector $c$. Averaging on $a$ retains exactly the solutions of (3). This method is standard for linear systems on graphs [2]. A support-refined formula for arbitrary finite abelian groups appears in [3, Proposition 2.6].

## 4. A dyadic recursion and integral coefficients

Start from the auxiliary case $k=0$ with $n=1$. In passing from $k$ to $k+1$, let the new primitive root square to the previous one. For an even character the factors in (5) repeat in two identical sets. For an odd character, pairing $i$ and $i+n$ gives a factor $1-q^2(z^2)^{(2a+1)i}$ with $z$ now the new root. Induction on $k$ therefore yields

$$ A_{k+1}(2a)=A_k(a)^2,\qquad A_{k+1}(2a+1)=1-q^{2n}. $$

Write $B_k=1+q^n$. Then $T_0=1$ and (1) gives

$$ T_{k+1}=(1-q^n)T_k^2,\qquad D_{k+1}=B_kD_k^2. $$

Consequently the polynomials $Q_k(a)=D_k/A_k(a)$ have integer coefficients, starting at $Q_0(0)=1$ and satisfying

$$ Q_{k+1}(2a)=B_kQ_k(a)^2,\qquad Q_{k+1}(2a+1)=T_{k+1}. \qquad (6)$$

By (5), $f_k$ must be their average. We prove a stronger divisibility for every $t\geq0$. Set $b=2^t$, $S_k(t)=\sum_{a=0}^{n-1} Q_k(a)^b$ and $E_k(t)=S_k(t)-nT_k^b$. Then

$$ 2^{k+t}\mid E_k(t)\qquad\mathrm{in}\quad\mathbb{Z}[q]. \qquad (7)$$

At $k=0$ the difference vanishes. Equation (6) gives

$$ E_{k+1}(t)=B_k^b E_k(t+1)+n(B_k^b-(1-q^n)^b)T_k^{2b}. $$

The first term is divisible by $2^{k+t+1}$ by induction. Since $B_k$ and $1-q^n$ agree modulo two, each squaring gains at least one factor of two in the difference, by factoring a difference of squares. This proves (7). Taking $t=0$ proves integrality of $f_k$. Formula (5) proves that $f_k/D_k$ represents $G_k$ throughout the open disk. The infinitely many evaluations ensure uniqueness even among complex polynomials.

## 5. Reversal and exact degree

Put $H_0=0$ and $H_{k+1}=n+2H_k$, so $H_k=k2^{k-1}$ for $k\geq1$. Reflect a polynomial of degree at most $H$ by $R_H p=q^H p(1/q)$. Reflection respects products when the widths are added. At each stage, $T_k$ and every $Q_k(a)$ have degree at most $H_k$.

The factor $1-q^n$ changes sign under reflection of width $n$, while $B_k$ is fixed. Squaring removes either sign. Induction using (6) shows that the even terms at level $k+1$ are fixed by $R_{H_{k+1}}$, and each odd term $T_{k+1}$ changes sign. Half the terms are odd. Subtracting the reflected average gives

$$ f_{k+1}-R_{H_{k+1}}f_{k+1}=T_{k+1}. \qquad (8)$$

It is essential to verify that this reflection appends exactly one zero. All $Q_k(a)$ and $T_k$ have constant term one, and hence so does $f_k$. Comparing constants in (8) shows that the coefficient of $q^{H_{k+1}}$ in $f_{k+1}$ is zero.

Write $u_k$ and $v_k$ for the linear coefficients of $f_k$ and $T_k$. In (6) the contributions of $q^n$ cancel between the two parities, leaving $u_{k+1}=u_k+v_k$. The recursion for $T$ gives $v_1=-1$ and $v_{k+1}=2v_k$ for $k\geq1$. Since $u_0=v_0=0$, we have

$$ v_k=-2^{k-1},\qquad u_k=1+v_k\qquad(k\geq1). $$

The linear coefficient comparison in (8) now shows that the coefficient at $H_{k+1}-1$ is one. This proves both formulas in (2) and shows directly that the linear coefficient of the true difference is nonzero. The printed sum in [1] contains only powers divisible by $n$, so the proposed identity fails at every index.

For $n=8$ the coefficients, grouped in increasing order, illustrate the padding step. The last zero is appended to a degree-eleven polynomial.

| Degrees | $f_3$ with padding | $\Delta f_3$ |
|---|---|---|
| 0–3 | $1,-3,5,3$ | $1,-4,4,4$ |
| 4–7 | $-4,4,6,-4$ | $-11,8,0,-8$ |
| 8–11 | $7,-1,1,1$ | $11,-4,-4,4$ |
| 12 | $0$ | $-1$ |

## 6. Poles and the unreduced denominator

The zeros of $D_k$ are exactly the $n$-th roots of unity. At each such root $w$ the values $Q_k(a)(w)$ are either zero or a single common nonzero number, with at least one nonzero value. We prove this assertion inductively. It holds at $k=0$. At level $k+1$, if $w^n=1$ then the odd terms vanish and the even terms are twice the squares of the previous values by (6). If $w^n=-1$, all even terms vanish. The odd terms equal $2T_k(w)^2\neq0$, since every zero of $T_k$ is an $n$-th root of unity. This proves the assertion. The average cannot vanish, so there is no cancellation in $f_k/D_k$.

Theorem 5.1 of [1] uses the denominator $(1-q^n)^n$. Its numerator is the enumerator of the residue box obtained by imposing $c_i<n$ in (3), with weight $q^s$. This follows by writing each coordinate as a residue plus a multiple of $n$. We can now specify the exact difference for this second normalization as well.

**Theorem 2.** If $F_k=(1-q^n)^nG_k$, then for $k\geq1$,

$$ \Delta F_k=(1-q^n)^{n-1}. \qquad (9)$$

To see this, define $V_0=1$ and $V_{k+1}=B_k^{2n-1}V_k^2$. Induction shows

$$ T_k V_k=(1-q^n)^{n-1},\qquad F_k=f_k V_k. $$

Each $V_k$ is reciprocal in its actual degree since $B_k$ is. Thus for nonzero $f_k$ the operation of appending one zero and subtracting the reverse commutes with multiplication by $V_k$. Multiplying (2) by $V_k$ proves (9).

The exponent in the printed conjecture is $n-2$. Under the denominator in (1) the correct polynomial is the product $T_k$, and under the denominator of Theorem 5.1 it is the power in (9). Neither normalization gives the proposed difference.

## 7. Scope and verification

The formal argument begins with the row inequalities over integer coordinates. The extension $x_i=x_0$ for $i\geq n$ provides the cyclic neighbor at the final row and introduces no freedom. The correspondence in (4) proves both the weight formula and the equivalence of point sets. Lean uses `HasSum` over the actual index type of integer points, with unconditional convergence in the complex numbers. The exponents are converted to natural numbers after proving $x_0=s$.

| Lean result | Meaning |
|---|---|
| `weight`, `coordinates` | Inversion and weight preservation |
| `molien` | Character average on the open disk |
| `precision` | Coefficient divisibility (7) |
| `no_cancel` | Numerator nonzero at each pole |
| `degree_complex` | Exact degree with complex coefficients |
| `true_relation` | Corrected difference with denominator (1) |
| `Leaf.conjecture` | Negation of Conjecture 7.1 |
| `full_evaluation`, `full_defect` | Second normalization and (9) |

The direct residue-box enumeration is a separate finite check in [`check.py`](../scripts/check.py). Lean proves (9) through the identity of series and the reciprocal multiplier. The correction concerns Conjecture 7.1. We make no separate priority claim for the coordinate or character formulas, nor any claim for Conjecture 5.5 in [1].

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] B. Braun, R. Davis, J. Doering, A. Harrison, J. Noll and C. Taylor. [Compositions constrained by graph Laplacian minors](https://math.colgate.edu/~integers/n41/n41.pdf#page=20). INTEGERS 13 (2013), A41. See pp. 12–14 and 20.

[2] S. Brauner, F. Glebe and D. Perkinson. [Enumerating linear systems on graphs](https://arxiv.org/abs/1906.04768). arXiv:1906.04768.

[3] D. Han, X. Wang, H. Zhang and S. Zhang. [On zero-sum polytopes](https://arxiv.org/abs/2606.11005). arXiv:2606.11005, Proposition 2.6.
