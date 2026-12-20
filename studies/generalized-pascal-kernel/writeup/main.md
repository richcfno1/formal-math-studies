# Determinant and rank of Barry’s generalized Pascal kernel

> Technical note for the Lean formalization. The main statement is [`Barry.conjecture31`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 31 of Barry for every size and all parameters in a commutative ring. The key step separates the difference quotient into two polynomial bases in the nonsingular case. The same factorization remains valid at singular parameters, where we determine the exact rank over every field. A product formula allows a different shift at every recurrence step. The formal proof begins with the Riordan columns and uses no division by a parameter.

## 1   Statement and conventions

For $a,b$ in a commutative ring with identity, put $g=(1-az)^{-1}$ and $f=z(1+bz)g^2$. This is the specialization $m=2$ of Barry’s array [1]. Write $P_n(x)$ for the row polynomial whose coefficient of $x^k$ is $[z^n]gf^k$. Let $D_n$ have entry $[x^iy^j]K_n$ in row $i$, column $j$, indexed from zero to $n$, where

$$(x-y)K_n=P_{n+1}(x)P_n(y)-P_n(x)P_{n+1}(y). \qquad (1)$$

**Theorem 1.** For every $n\geq 0$, the polynomial in (1) exists uniquely, has degree at most $n$ in each variable, and gives the determinant

$$\det D_n=a^{\binom{n+1}{2}}(a+b)^n(a+2b)^{\binom{n}{2}}. \qquad (2)$$

**Theorem 2.** Over a field, apply the first applicable line, in order.

| Condition | Rank | Condition | Rank |
| --- | --- | --- | --- |
| $a+b=0$ | $1$ | $a=0$ | $\lfloor n/2\rfloor+1$ |
| $a+2b=0$ | $\lceil n/2\rceil+1$ | otherwise | $n+1$ |

The order runs from left to right across each row. Thus the origin has rank one. In characteristic two the second condition takes precedence over the third. Empty products have value one. In particular $D_0=(1)$ even at the origin.

## 2   Separating the variables

Summing the Riordan columns gives the generating series of the rows. In the formal series ring with polynomial coefficients we obtain

$$\sum_{n\geq 0}P_n(x)z^n=\frac{1-az}{(1-az)^2-xz(1+bz)}. \qquad (3)$$

Here each coefficient uses finitely many columns since $f$ has zero constant term. Multiply through by the denominator. Then $P_0=1$, $P_1=x+a$, and the recurrence is the following one with $A=a^2$, $B=b$, $c_0=a$ and $c_i=2a$ for $i>0$.

**General setting.** Take arbitrary $A,B$ and shifts $c_i$ in the ring. Set $L(x)=A-Bx$, start from $P_0=1$, $P_1=x+c_0$, and for $j\geq 1$ put

$$P_{j+1}=(x+c_j)P_j-LP_{j-1}. \qquad (4)$$

Define $Q_0=1$ and $Q_j=P_j+BP_{j-1}$ for $j>0$. Each of $P_j,Q_j$ has coefficient one at index $j$ and zero above it, by induction on (4). Write $T_{n,j}=L^{n-j}P_j$ for $0\leq j\leq n$.

**Lemma 3.** The solution of (1) for the general recurrence is

$$K_n(x,y)=\sum_{j=0}^{n} Q_j(x)T_{n,j}(y). \qquad (5)$$

Indeed $K_0=1$. Substitution of (4) into the numerator at step $n$ gives $(x-y)Q_n(x)P_n(y)$ plus $L(y)$ times the preceding numerator, because $L(y)-L(x)=B(x-y)$. This proves (5) and the two degree bounds. Since $y-x$ is monic in $y$, multiplication by it is injective even over a ring with zero divisors. This proves uniqueness.

With $U,V$ the coefficient matrices of the rows $Q_j,T_{n,j}$ respectively, (5) says $D_n=U^{T}V$. The lower triangular matrix $U$ has determinant one. We need only analyze $V$.

## 3   A determinant without division

Write $V_n$ for the matrix $V$ at level $n$. Let $E_s(p)$ be the determinant with rows the coefficient vectors through degree $s$ of

$$L,\ xL,\ \ldots,\ x^{s-1}L,\ p.$$

At $s=0$ only $p$ occurs. In all degrees the last row makes $E_s$ linear in $p$. Expansion down the first column gives $E_{s+1}(xp)=A E_s(p)$. When $\deg p\leq s$, expansion down the last column gives

$$E_{s+1}(p)=B E_s(p). \qquad (6)$$

Indeed the only possible nonzero entry is $-B$ in the penultimate row and its cofactor sign is negative. It follows that $E_{s+1}(Lp)=0$ and $E_{s+1}((x+c)p)=(A+Bc)E_s(p)$ for $\deg p\leq s$. Applying these identities to (4) gives

$$E_s(P_s)=\prod_{i=0}^{s-1}(A+Bc_i). \qquad (7)$$

The initial case uses $E_0(1)=1$. For $s\geq 1$, multiply the matrix defining $E_s(P_s)$ on the left by the block diagonal matrix with blocks $V_{s-1}$ and $1$. Its first $s$ rows become the preceding rows multiplied as polynomials by $L$. The last row is unchanged. This is exactly $V_s$. Hence starting with $V_0=(1)$ we obtain

$$\det D_n=\prod_{s=1}^n\prod_{i=0}^{s-1}(A+Bc_i). \qquad (8)$$

For (3) the inner product is $a^s(a+b)(a+2b)^{s-1}$. Multiplying over $s$ proves Theorem 1. All identities were made in the original ring, so annihilation of one or more factors causes no exception.

## 4   Rank at the singular parameters

Translation of the argument by a field element acts on coefficient rows by a triangular matrix with diagonal one. If $a+b=0$, (4) gives $P_j=(x+a)^j$ and $L=a(x+a)$. Every row of $V_n$ is then a multiple of $(x+a)^n$, with last row equal to this polynomial. This proves the first case.

Suppose $a+b\neq 0$ and $a(a+2b)=0$. Now $b\neq 0$. Translate by $-2a$ and put $W_j(x)=P_j(x-2a)$. The translated $L$ is $-bx$. Thus

$$W_0=1,\quad W_1=x-a,\quad W_{j+2}=x(W_{j+1}+bW_j).$$

Write $W_{2k}=x^k p_k$ and $W_{2k+1}=x^k q_k$. Starting with $p_0=1$ and $q_0=x-a$, the identities follow inductively from

$$p_{k+1}=q_k+bp_k,\qquad q_{k+1}=xp_{k+1}+bq_k.$$

Consequently $q_k(0)=-ab^k$, and $p_k(0)=b^k$ when $a=0$. Row $j$ now represents $(-bx)^{n-j}W_j$.

If $a=0$, all rows vanish below degree $n-\lfloor n/2\rfloor$, since each odd row gains one more power of $x$ from $q_k$. Row $2t$ has first nonzero coefficient exactly at $n-t$ for $0\leq t\leq\lfloor n/2\rfloor$. These columns in reverse order yield a triangular minor with nonzero diagonal.

If $a\neq 0$, the lower degree bound becomes $n-\lceil n/2\rceil$. Use row zero and the rows $2t-1$ for $1\leq t\leq\lceil n/2\rceil$. Their first nonzero indices are $n,n-1,\ldots,n-\lceil n/2\rceil$. Again the minor attains the upper bound from the zero columns. In all remaining cases (2) is nonzero. This proves Theorem 2.

## 5   Verification and related results

Barry’s neighboring Conjecture 32 concerns the sum of products of matching row polynomials. Its recorded formal solution [2] explicitly excludes Conjecture 31. The two kernels can be distinguished already at $n=1$ and $a=b=1$, where (2) gives two and the Gram determinant is one.

This determinant belongs to the theory of Bézout matrices. There is a related route through resultants of consecutive polynomials. For $B\neq 0$ over a field, translating the argument by $A/B$ turns $L$ into a scalar multiple of the variable, as in the recurrences studied by Ulas [3]. Our proof gives the coefficient factorization and ranks directly. A search by title, conjecture number and kernel did not locate a prior explicit resolution of [1, Conjecture 31]. This does not establish priority.

The Lean development checks the column identity `riordan` by coefficient comparison and identifies the finite row sum by `journalRow_eq`. The statements `uniqueSource` and `sourceEq` characterize the matrix by (1). The declarations `universal`, `conjecture31` and `rank31` verify (8) and both theorems. The rank proof uses actual matrix rank and explicit submatrices.

An independent test expands the binomial coefficients of $gf^k$, divides the numerator by $x-y$ and checks the product back. Fraction-free elimination verifies 2,197 determinants for $-6\leq a,b\leq6$ and $0\leq n\leq12$. Elimination modulo six primes from 2 through 13 checks 13,182 ranks.

### References

[1] P. Barry. [A Note on a Family of Generalized Pascal Matrices Defined by Riordan Arrays](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry2/barry231.pdf#page=19). Journal of Integer Sequences 16 (2013), 13.5.4, §6, p. 19.

[2] Trureturing. [Barry’s generalized Pascal matrices](https://the-omega-institute.github.io/trureturing-mdbook/Library/Recurrence/barry2013riordanpascal.html). Record for Conjecture 32.

[3] M. Ulas. [On a generalization of Schur theorem concerning resultants](https://doi.org/10.1007/s10998-020-00369-4). Periodica Mathematica Hungarica 83 (2021), 1–11.
