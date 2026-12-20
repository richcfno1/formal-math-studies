# A five-row reduction for the Jacobsthal Hankel determinants

> Technical note for the Lean formalization. The main statement is [`Jacob.threeSections`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** We determine the Hankel transform of the third lower diagonal of Barry’s Jacobsthal array. A change of polynomial basis leaves a determinant of order five, giving three explicit formulas. They prove the conjecture in its three-section form. The merged expression printed in the same paper fails first at index 11 and thereafter at every third index. Both statements are checked in Lean from the bivariate generating function.

## 1   The two predictions

Let $M_{i,j}=[x^iy^j]\,(1-x^3-3xy-y^3)^{-1}$, put $s_j=M_{j+3,j}$ and set $h_n=\det(s_{i+j})_{0\leq i,j\leq n}$. In §7 of [1], Barry first proposes a sum of three series supported on separate residue classes. The subsequent single quotient has denominator $(1+z^3)^4$ and numerator

$$N_+(z)=1-9z-9z^2-5z^3+54z^4-11z^5-5z^6-9z^7-3z^8+z^9+z^{11}.$$

**Theorem 1.** For every integer $t\geq0$ we have

$$h_{3t}=(-1)^t(2t+1)^2,\qquad h_{3t+2}=(-1)^{t+1}(2t+3)^2,$$

$$h_{3t+1}=9(-1)^{t+1}\binom{2t+3}{3}. \qquad (1)$$

Consequently the correct generating function is

$$\sum_{n\geq0} h_n z^n=\frac{N_+(z)-2z^{11}}{(1+z^3)^4}. \qquad (2)$$

The sign of the last term in the numerator matters. For example the matrix of order twelve has determinant 81, while the printed single fraction predicts 83. We prove (1) directly, then compare both versions in the ring of formal power series over the rationals.

## 2   From the array to two functionals

Write $D=1-x^3-3xy-y^3$. In the bivariate series for $(1-x-y)^{-1}$ retain only terms whose exponents differ by a multiple of three. This operation commutes with multiplication by $D$. Indeed all four monomials of $D$ preserve the residue class of the difference. The identity

$$D=(1-x-y)(1+x+y+x^2-xy+y^2)$$

therefore shows that the retained series equals $(1-xy)/D$. Along our diagonal we obtain

$$s_j-s_{j-1}=\binom{2j+3}{j},\qquad s_{-1}=0. \qquad (3)$$

Work now in the polynomial ring $\mathbb{Q}[T]$. Write $b_k=\binom{2k}{k}$ and introduce two linear functionals determined by

$$\lambda(T^j)=b_j,\qquad \nu(T^j)=\sum_{k=0}^{j-1} b_k.$$

Then $\nu(Tp)=\nu(p)+\lambda(p)$. A useful polynomial is $W=T^4-3T^3$. It connects these functionals with the required moments.

**Lemma 2.** For all $j\geq0$,

$$\lambda(T^jW)=2(s_{j+1}-s_j),\qquad \nu(T^jW)=2s_j. \qquad (4)$$

To see the first identity set $m=j+3$. Pascal’s rule twice gives $b_{m+1}=2b_m+2\binom{2m}{m+1}$. Subtracting $3b_m$ and using symmetry gives $2\binom{2m-1}{m+1}$, as required by (3). For the second identity the initial value is $\nu(W)=2$. Each increment is the first expression in (4), which proves the assertion by summation.

## 3   A polynomial family with a triangular pairing

Set $P_0=2$, $P_1=T-2$ and take the shifted Chebyshev recurrence

$$P_{j+2}=(T-2)P_{j+1}-P_j. \qquad (5)$$

Then $P_j$ is monic of degree $j$ for every positive $j$. The exceptional constant simplifies all the boundary formulas.

**Lemma 3.** For $i,j\geq0$,

$$\lambda(T^i P_j)=2\binom{2i}{i+j}. \qquad (6)$$

The cases $j=0,1$ follow from the definition and the central coefficient identity used in Lemma 2. To pass to $j+2$, apply (5) and use

$$\binom{2i+2}{i+j+2}=\binom{2i}{i+j}+2\binom{2i}{i+j+1}+\binom{2i}{i+j+2}.$$

We set binomial coefficients beyond the upper index to zero. Thus the pairing in (6) vanishes for $j>i$ and is two on the diagonal.

For a fixed $n\geq0$ consider the following $n+5$ linear functionals on polynomials of degree at most $n+4$, in the indicated order.

$$[T^0],\quad [T^1],\quad [T^2],\quad p\mapsto p(3),\quad \nu,\quad p\mapsto\lambda(T^i p)\quad(0\leq i<n).$$

Let $R$ be their evaluation matrix on the columns $1,T,\ldots,T^{n+4}$. Let $K_n$ be the matrix of just the first five functionals evaluated on $P_n,\ldots,P_{n+4}$. The first four functionals vanish on multiples of $W$. This observation and (6) give two different triangular forms for the same determinant.

## 4   Reduction to five rows

**Proposition 4.** For every $n\geq0$,

$$\det K_n=108(-1)^n h_n. \qquad (7)$$

**First evaluation.** Replace the columns of $R$ by evaluations on

$$1,\ T,\ T^2,\ T^3,\ W,\ TW,\ldots,T^nW.$$

All polynomials are monic in successive degrees, so the determinant is unchanged. The top right block vanishes. The leading block of order four is lower triangular with diagonal $1,1,1,27$. By (4), after extracting two from each of the last $n+1$ rows in the trailing block, we obtain its first row $(s_j)_{j=0}^n$ and successive rows

$$(s_{i+1+j}-s_{i+j})_{j=0}^n,\qquad 0\leq i<n.$$

These are consecutive differences of the original Hankel rows. The row transformation is lower triangular with unit diagonal. Hence $\det R=27\cdot 2^{n+1}h_n$.

**Second evaluation.** Instead use $P_0,\ldots,P_{n+4}$ as columns. This multiplies the determinant of $R$ by two, due solely to $P_0$. Move the first five rows past the last $n$ rows. The sign is $(-1)^{5n}=(-1)^n$. By (6) the new leading block of order $n$ is lower triangular with diagonal two and the top right block vanishes. The remaining block is $K_n$. Consequently

$$2^n\det K_n=(-1)^n\,2\det R.$$

Combining the two evaluations proves (7), including the case $n=0$ with the empty block of determinant one. No nonvanishing assumption on any preceding Hankel determinant was needed.

## 5   Entries and evaluation of the small block

Let $v_k$ and $u_k$ be periodic of period three with values $(2,-1,-1)$ and $(0,1,-1)$ respectively, starting at zero. Write $e_k=(-1)^k$. Column $P_k$ in the block of (7) is

$$\left(2e_k,\ -e_k k^2,\ e_k k^2(k^2-1)/12,\ e_k v_k,\ u_k\right)^T. \qquad (8)$$

For the first three entries insert the proposed coefficients into (5). Multiplication by $T$ shifts the coefficient index by one, and the initial values follow from $2,T-2$. At $T=3$ the recurrence becomes $P_{k+2}(3)=P_{k+1}(3)-P_k(3)$. Finally $\lambda(P_{k+1})=0$ by (6). Applying $\nu$ to (5) thus gives the recurrence with both preceding terms negated, starting at zero and one. This proves (8).

Write $n=3t+r$, $0\leq r<3$, and put $k=n+j$ in (8) for $0\leq j\leq4$. Extract $(-1)^n$ from each of the first four rows. Their total factor is one. Each remaining entry is now a polynomial in $t$ for fixed $r$. Expanding along the first row and then along the first row of each minor gives

$$\det K_{3t}=108(2t+1)^2,$$

$$\det K_{3t+1}=162(2t+1)(2t+2)(2t+3),$$

$$\det K_{3t+2}=-108(2t+3)^2.$$

These three polynomial identities are verified symbolically in [`Residues.lean`](../lean/Residues.lean), with the cofactor expansions in [`Laplace.lean`](../lean/Laplace.lean). Substitution in (7) proves (1).

## 6   Recovering the generating function

For each residue class the signs in (1) alternate and the remaining factor has degree at most three in $t$. Fourth differences therefore give

$$h_{n+12}+4h_{n+9}+6h_{n+6}+4h_{n+3}+h_n=0.$$

Multiplying the series by $(1+z^3)^4$ leaves a polynomial of degree at most eleven. Substituting the first twelve values from (1) gives (2). In particular its last coefficient is $81-4\cdot49+6\cdot25-4\cdot9=-1$.

For comparison put $y=z^3$ and define

$$f_1=\frac{1-6y+y^2}{(1+y)^3},\qquad f_2=\frac{-9 f_1}{1+y},\qquad yf_3=f_1-1.$$

Clearing denominators shows that $f_1+zf_2+z^2f_3$ equals (2). Thus the first proposal of [1] holds exactly. The printed single fraction exceeds the true series by $2z^{11}/(1+z^3)^4$ as a formal difference. Its coefficient error at $3t+2$ is $2(-1)^{t+1}\binom{t}{3}$ and is zero on the other two classes.

## 7   Verification and scope

The Lean theorems `uniqueSeries`, `allOrders` and `threeSections` start with the bivariate generating function. The statements `test11`, `refutation` and `errors` cover the printed fraction and the exact error set. Independent integer elimination checked all orders from 1 to 61. Title, sequence and citation searches located no prior resolution. The related work [2] deals with central transforms. These searches cannot establish priority.

### References

[1] P. Barry. [Jacobsthal Decompositions of Pascal’s Triangle, Ternary Trees, and Alternating Sign Matrices](https://cs.uwaterloo.ca/journals/JIS/VOL19/Barry/barry321.pdf#page=34). Journal of Integer Sequences 19 (2016), 16.3.5, pp. 34–35.

[2] F. Liu, Y. Wang and Z. Zhang. [Proof of Barry’s Four Hankel Determinant Conjectures](https://arxiv.org/abs/2607.18644). arXiv:2607.18644 (2026).
