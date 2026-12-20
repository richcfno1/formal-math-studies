# Hankel determinants of the Chebyshev–Boubaker inverse diagonals

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove the two-parameter conjecture of Barry and Hennessy on the diagonal sums of the inverse Chebyshev–Boubaker array over every commutative ring with identity. A change of polynomial basis produces a matrix with five diagonals. Two recurrence solutions reduce each determinant to a two by two minor. Over the integers we classify all bounded sequences and prove the exact period in the nonconstant cases.

## 1   The array and the conjecture

Fix $r,s$ in a commutative ring $R$. Number rows and columns from zero and define the Riordan array of [1] by

$$B_{ij}=[x^i]g(x)f(x)^j,\qquad g(x)=\frac{1+rx+sx^2}{1+x^2},\qquad f(x)=\frac{x}{1+x^2}.$$

Every leading square is unit lower triangular. Let $D_m$ sum entries of the inverse along the diagonal with row plus column equal to $m$. Define

$$D_m=\sum_{k=0}^{\lfloor m/2\rfloor}(B^{-1})_{m-k,k},\qquad H_n=\det(D_{i+j})_{0\leq i,j\leq n}.\qquad (1)$$

**Theorem 1.** For all parameters and all $n\geq0$, the conjecture on page 31 of [1] holds.

$$\sum_{n\geq0}H_n z^n=\frac{1+(2-s)z-sz^2-z^3}{1+(r^2-2)z^2+z^4}.\qquad (2)$$

**Theorem 2.** For integer parameters, the sequence is bounded exactly when $r^2=1$ or $(r,s)=(0,1)$. In the first case the least positive period is 12. In the second case every term is 1.

We work with formal series. Every denominator inverted in the proof has constant term one. The proof uses no division by a leading minor.

## 2   A moment identity from the inverse

A Riordan array $(g,f)$ sends a column with generating function $A$ to $g(x)A(f(x))$. Indeed, at degree $i$ only powers through $f^i$ can contribute. Thus multiplication composes these operations on every finite leading square.

Let $q$ have zero constant term and satisfy $q=x(1+q^2)$. Its coefficients are determined successively. Put

$$p=\frac{1+q^2}{1+rq+sq^2}.$$

Then $f(q)=x$ and $p g(q)=1$, so $(p,q)$ is a left inverse. On each finite square it is also a right inverse. Applying the latter identity to the first two columns gives $g p(f)=1$ and $q(f)=x$.

Write $D(x)=\sum_{m\geq0}D_m x^m$. The factor $x^k$ shifts column $k$ to the required diagonal index. Summing gives

$$D(x)=\sum_{k\geq0}p(x)(xq(x))^k=\frac{p(x)}{1-xq(x)}.$$

Substituting $f$ and using the two inverse identities yields

$$g(x)D(f(x))=\frac{1}{1-x f(x)}=1+x^2.\qquad (3)$$

Define $P_i(t)=\sum_{k=0}^i B_{ik}t^k$ and the linear functional $\mu$ by $\mu(t^m)=D_m$. Thus (3) says exactly that

$$\mu(P_i)=[i=0]+[i=2],\qquad (4)$$

where the brackets denote truth indicators. The polynomial $P_i$ is monic of degree $i$ over nonzero rings. In any ring the triangular coefficient matrix has diagonal entries one.

## 3   A matrix with five diagonals

The polynomial generating function $\sum_{i\geq0}P_i(t)x^i$ equals $(1+rx+sx^2)/(1-tx+x^2)$. We get $P_0=1$ and

$$tP_0=P_1-rP_0,\qquad tP_1=P_2+(1-s)P_0,$$

$$tP_i=P_{i+1}+P_{i-1}\qquad(i\geq2).\qquad (5)$$

Let $G_{ij}=\mu(P_iP_j)$. For each size the new matrix is the original Hankel matrix multiplied by the leading square of $B$ on the left and by its transpose on the right. Thus the determinants agree.

**Lemma 3.** The nonzero candidates in $G$ are the following consecutive row segments. Each segment starts at the column indicated.

| Row | First column | Entries | Length |
| --- | --- | --- | --- |
| $0$ | $0$ | $1,0,1$ | $3$ |
| $1$ | $1$ | $2-s,r,1$ | $3$ |
| $i\geq2$ | $i-2$ | $1,r,2,r,1$ | $5$ |

To verify the table, let $J$ act on a sequence by the right sides of (5), replacing $P$ by that sequence. Equation (4) gives row zero. Multiplication by $t$ may be placed on either argument of $\mu(P_iP_j)$, hence $JG=GJ^{\mathrm{T}}$. This determines each next row from earlier rows.

For the displayed array the same identity follows by shifting its row segments. Away from the first rows and columns each side adds opposite shifts of the same five entries. At the boundary one uses the first two lines of (5). For example, the new row one is row zero acted on by $J$ plus $r$ times row zero. The formal proof checks both indices in the ranges $0,1,2,3,\geq4$.

## 4   Reduction to two boundary values

Take row vectors $v_0=(1,0)$ and $v_1=(0,1)$. Define $v_{i+2}$ successively so that $\sum_j G_{ij}v_j=0$. Each equation has final coefficient one. Let $d_n$ denote the determinant of the first $n$ rows and columns of $G$, with $d_0=1$.

**Lemma 4.** If $[u,v]$ denotes the determinant with rows $u,v$, then

$$d_n=[v_n,v_{n+1}].\qquad (6)$$

Take a square of size $n+2$ whose first $n$ rows are the corresponding full rows of $G$ padded with zeros as necessary. Complete it with the last two rows of the identity matrix. Its determinant is $d_n$ by block triangularity.

Now replace the first two columns of the identity matrix by the two columns of the array of rows $v_0,\ldots,v_{n+1}$. This new matrix is unit lower triangular. Multiply the completed square by it on the right. The top $n$ entries of each of the first two columns vanish.

Move those two columns to the end in order. Two cyclic shifts preserve the determinant. The resulting upper left block has entries $G_{i,j+2}$ for $0\leq i,j<n$, so is unit lower triangular by Lemma 3. The upper right block is zero and the lower right block consists precisely of $v_n,v_{n+1}$. This proves (6).

The argument is valid at $n=0$ and $n=1$ as well. In particular, applying (1) requires the shift $H_n=d_{n+1}$, which will affect every initial coefficient in (2).

## 5   The determinant recurrence

Set $w=(r,s-1)$ and $p_0=0$, $p_1=1$, $p_{i+2}=-rp_{i+1}-p_i$. The boundary equations have a useful form

$$v_{i+2}=p_i w-v_i.\qquad (7)$$

Indeed the first two rows give $v_2=-v_0$ and $v_3=rv_0+(s-2)v_1$. For the remaining rows the equations state that $v_{i+2}+v_i$ satisfies the same second-order recurrence as $p_i$. This proves (7) by induction.

Let $a_i=[v_i,w]$. Then $a_{i+2}=-a_i$. Lemma 4 and bilinearity now give

$$d_{i+1}-d_i=p_i a_{i+1}.\qquad (8)$$

The scalar recurrence implies $p_{i+4}=(r^2-2)p_{i+2}-p_i$. Multiplying by $a_{i+5}=a_{i+1}=-a_{i+3}$ shows that the first differences in (8) satisfy the recurrence with step two and coefficient $2-r^2$. Thus the expression on the left below is constant in $i$.

$$d_{i+4}-(2-r^2)d_{i+2}+d_i=0.\qquad (9)$$

To see that its value is zero, put $c=2-r^2$. Directly from (7) one gets

$$(d_0,d_1,d_2,d_3,d_4)=(1,1,2-s,c-s,c(2-s)-1).$$

After shifting to $H_i=d_{i+1}$, multiply the series by $1-cz^2+z^4$. The surviving coefficients are $1,2-s,-s,-1$, proving Theorem 1.

## 6   The bounded integer cases

Write $c=2-r^2$ as before. When $r^2=1$, two applications of (9) give $H_{n+6}=-H_n$. Thus 12 is a period, and 6 cannot be a period since $H_0=1$. Period 4 would force both $H_4=H_0$ and $H_5=H_1$. By (9) the first equality requires $s=-1$ while the second requires $s=3$.

The difference of two periods is a period when positive, so their greatest common divisor is a period by the Euclidean algorithm. Every proper divisor of 12 divides 4 or 6. This proves minimality.

When $c^2=4$, elimination in (9) gives $H_{n+8}+H_n=2H_{n+4}$. Each progression with step four has constant first difference. Boundedness forces all these differences to vanish, so

$$H_4=H_0,\qquad H_5=H_1.$$

For $c=2$, the first equality gives $s=1$. The initial values and recurrence then give the constant sequence 1. For $c=-2$, the first requires $s=-1$ and the second requires $s=3$, again impossible.

Finally let $r^2>4$. If the absolute values on some tail are bounded by a positive integer $m$, (9) gives

$$3|H_{j+2}|\leq |cH_{j+2}|\leq |H_j|+|H_{j+4}|\leq2m.$$

The tail starting two steps later is bounded by $m-1$. Iteration gives an identically zero tail. Recurrence (9) propagates zeros backward, contradicting $H_0=1$. This proves Theorem 2.

## 7   Checks and scope

**Formal statements.** In Lean 4, Boubaker.D takes the actual inverse of the leading square of size $m+1$ when computing $D_m$. The definition hankel takes the determinant of size $n+1$. The theorem conjecture proves coefficient equality in (2) for every commutative ring with identity. It uses the inverse of a series with unit constant term, so specializations need no exceptional set.

The theorem MT verifies the full table of Lemma 3. The generic result transfer proves Lemma 4 for matrices whose entries beyond the second upper diagonal vanish and whose second upper diagonal consists of ones, given the two solution columns with normalized initial entries. Theorems classification, twelve and smallest prove the integer results, including divisibility of every period by 12 when $r^2=1$.

**Independent computation.** We formed the entries of $B$ from the expansion of $(1+x^2)^{-j-1}$ and solved the lower triangular inverse row by row. Fraction-free elimination with row swaps checked 7,125 determinants, including 50 singular matrices, for $-7\leq r\leq7$, $-9\leq s\leq9$, $0\leq n\leq24$. For example, $(r,s)=(1,2)$ gives

$$1,\,0,\,-1,\,-1,\,-2,\,-1,\,-1,\,0,\,1,\,1,\,2,\,1,\ldots$$

The vanishing second term illustrates why a quotient of consecutive leading minors could obstruct a proof by direct elimination. The proof uses none of the finite checks.

### Reference

[1] P. Barry and A. Hennessy. [Meixner-Type Results for Riordan Arrays and Associated Integer Sequences](https://cs.uwaterloo.ca/journals/JIS/VOL13/Barry5/barry96s.pdf#page=31). Journal of Integer Sequences 13 (2010), Article 10.9.4, p. 31.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
