# Diagonal Hankel transforms of inverse Pascal-like arrays

> Technical note for the Lean formalization. The main statement is [`InvPascal.companionConjecture`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** We resolve Barry’s second prediction on binomial conjugation and rederive the known first formula [2] over arbitrary commutative rings. The continued fraction in that assertion yields the predicted determinant, while the stated matrix conjugation shifts the parameter by one. An exact reduction of reciprocal series gives two tridiagonal matrices whose determinants differ by a simple factor. All finite matrix identities and both generating functions are verified in Lean.

## 1   Results

Write $[g,f]$ for the Riordan array with entry $[x^i]gf^j$ in position $(i,j)$, starting at zero. For a lower triangular array $L$ put

$$s_m(L)=\sum_{k=0}^{\lfloor m/2\rfloor}L_{m-k,k},\qquad H_n(L)=\det(s_{i+j}(L))_{0\leq i,j\leq n}.$$

Define $B=T_0$, $S_r=T_r^{-1}$ and $Y_r=B^{-1}S_r B$, where

$$T_r=\left[\frac{1}{1-x},\frac{x(1+rx)}{1-x}\right].$$

Let $e_n$ depend on $r$ by

$$e_n=[z^n]\frac{1+z-(r+2)z^2-rz^3}{1-2(r+2)z^2+r^2z^4}. \qquad (1)$$

**Theorem 1.** For all $n\geq0$ and every element $r$ of a commutative ring with identity,

$$H_n(S_r)=r^{\binom{n}{2}}(r+1)^{\lceil n^2/2\rceil} e_n, \qquad (2)$$

$$H_n(Y_r)=r^{\binom{n}{2}}(r+1)^{2\lfloor(n-1)^2/4\rfloor} e_n. \qquad (3)$$

Formula (2) is the conjecture on page 16 of [1]. The companion formula on page 18 of [1] uses the parameter $p=r+1$ for the sequence in (3). We explain this distinction precisely below. All zeroth powers are one.

## 2   The parameter in the conjugation

Products of Riordan arrays obey $[g,f][u,v]=[g\,u(f),v(f)]$. Indeed the $j$th column on the right has series $g\,u(f)v(f)^j$. Expanding the substituted series through degree $N-1$ proves the product rule on the leading $N$ rows and columns, since $f(0)=0$. The array called the inverse conjugate in [1, p. 17] is associated with

$$A_p=\left[\frac{1+x}{1-px^2},\frac{x(1+px)}{1-px^2}\right].$$

**Lemma 2.** We have $T_r B=B A_{r+1}$, hence $Y_r=A_{r+1}^{-1}$.

Put $g=(1-x)^{-1}$, $t=xg$ and $f=x(1+rx)g$. Then $1+t=g$ and direct multiplication gives

$$1-(r+1)t^2=(1-f)g,\qquad t(1+(r+1)t)=fg.$$

The product rule now gives the same two series $g/(1-f), f/(1-f)$ on both sides. This proves the lemma on every finite section.

**Corollary 3.** For the inverse of the displayed array $A_p$, the proposed formula in [1, p. 18] holds in full. It is (3) with $r=p-1$, so (1) has numerator $1+z-(p+1)z^2-(p-1)z^3$ in this notation. If instead one uses that proposal with $p=r$ for $Y_r$, the actual determinant minus the prediction at index two is

$$r(r+2)-(r-1)(r+1)=2r+1. \qquad (4)$$

For instance over the integers at $r=1$ the values are 3 and 0. This comparison uses two arrays explicitly specified by their matrix entries. The proof of (3) will also identify the array selected by the continued fraction.

## 3   Two formal series for diagonal sums

For ring elements $c,b$ write $V(c,b)$ for the unique series $V=1+cxV+bx^2V^2$. Recursion on coefficients constructs it. Put $b=r(r+1)$ and

$$V=V(-2r-1,b),\qquad Z=V(-2(r+1),b),$$

$$U=1-rxV,\qquad J=1-rxZ.$$

For any series $F$ let $[F]_k$ denote its $k$th coefficient. The diagonal-sum series for $[g,f]$ is $g/(1-xf)$ by geometric summation. We claim that the respective series $F,G$ for $S_r,Y_r$ are

$$F=\frac{1}{1+(x-x^2)U},\qquad G=\frac{1}{1+x-x^2+rx^3Z}. \qquad (5)$$

For $S_r$, let $k=xU$ and $h=k/(1+k)$. The equation for $V$ gives $k+(r+1)k^2=x(1+k)$, hence $h(1+rh)=x(1-h)$. The product rule yields $[1-h,h]T_r=I$. The corresponding diagonal sum gives $F$.

For $Y_r$, the equation for $Z$ gives $J+(r+1)xJ^2=1+x$. Put $K=xJ/(1+x)$. Then

$$K+(r+1)(1+x)K^2=x.$$

Consequently $[1/(1+x),K] A_{r+1}=I$. Summing its diagonals gives $G$. These one-sided inverses are two-sided on every finite section.

The equation $U(1+(r+1)xU+rx)=1+(r+1)xU$ is precisely the two-level periodic tail on page 16 of [1]. With $p=r+1$, the equation $Z(1+2px-p(p-1)x^2 Z)=1$ is the tail on page 17. In each case subtracting the equations for two solutions gives their difference times a series with constant term one. Thus both descriptions determine the series uniquely.

## 4   Removing a reciprocal

Write $D_m(F)$ for the determinant of the Hankel matrix with $m$ rows formed from the coefficients $F_j=[F]_j$. Set $D_0=1$.

**Lemma 4.** If $FD=1$, $[D]_0=1$ and $Q_j=-[D]_{j+2}$, then $D_{n+1}(F)=D_n(Q)$.

Indeed write $d_j=[D]_j$. Multiply the matrix on the left by the lower triangular matrix with entry $d_{i-j}$ for $j\leq i$, and on the right by its transpose. Each has determinant one. After the first operation the entries are

$$L_{ij}=\sum_{k=0}^i d_{i-k}F_{k+j}.$$

Then $L_{i0}$ equals the Kronecker delta $\delta_{i0}$ and $L_{i+1,j}=L_{i,j+1}+d_{i+1}F_j$. After the second operation the entries $M_{ij}$ are obtained by convolution in $j$ with $d$. Their first row and column vanish off the common initial entry one. The recurrence gives

$$M_{i+1,j+1}=M_{i+2,j}-d_{i+2}\delta_{j0}.$$

Induction in $j$ yields $M_{i+1,j+1}=-d_{i+j+2}$. Deleting row and column zero proves the lemma.

Apply the lemma to (5). If $L_W$ is the linear functional with $L_W(t^j)=[W]_j$, the output moment functionals for $F,G$ respectively are

$$p\longmapsto L_U((1-t)p),\qquad L'(1)=1,\quad L'(tp)=-rL_Z(p). \qquad (6)$$

These relations explain the different first rows in the two reductions. The next step gives a polynomial basis in which all the other rows only have entries on three diagonals.

## 5   Orthogonality over a ring

Fix $a,c,b$ and put $V=V(c,b)$. Let $W$ satisfy $W=1+axW+bx^2WV$. Define the monic polynomials

$$P_0=1,\quad P_1=t-a,\quad P_{j+2}=(t-c)P_{j+1}-bP_j.$$

**Lemma 5.** For $i,j\geq0$,

$$L_W(t^iP_j)=[x^i]W(bxV)^j,\qquad L_W(P_iP_j)=\delta_{ij}b^i.$$

For the first identity let $C_j=W(bxV)^j$. We have $C_0=1+x(aC_0+C_1)$, and the equation for $V$ gives

$$C_{j+1}=x(b C_j+c C_{j+1}+C_{j+2}).$$

Comparison of coefficients proves the first identity by induction in $j$. Vanishing below degree $j$ and the coefficient $b^j$ in degree $j$ give the second identity using monicity and symmetry. The proof allows zero norms.

Let $T(A,C,v,u,w)$ now denote the tridiagonal matrix of the required size with diagonal $A,C,C,\ldots$, lower diagonal $v,v,\ldots$ and upper diagonal $u,w,w,\ldots$. Monic changes of polynomial basis preserve Gram determinants.

In the first case of (6) take $W=U$, $a=-r$, $c=-2r-1$. The equation for $V$ verifies the required identity for $U$. Expressing $tP_j$ by its recurrence and using Lemma 5, the Gram matrix is obtained by multiplying row $i$ of

$$T(r+1,2(r+1),-1,-b,-b)$$

by $b^i$. In the second case take $W=V=Z$, $a=c=-2(r+1)$, and the basis $1,tP_0,tP_1,\ldots$. The matrix is $T(1,c,1,-r,b)$ with the first row unchanged and row $i+1$ multiplied by $-rb^i$.

## 6   The two continuants

Denote the determinant of the first unscaled matrix of order $n$ by $A_n$. Denote that of the second unscaled matrix of order $n+1$, multiplied by $(-1)^n$, by $B_n$. In this section $b=r(r+1)$ as before. Extracting the row factors and applying Lemma 4 gives

$$H_n(S_r)=b^{\binom{n}{2}} A_n,\qquad H_{n+1}(Y_r)=r^n b^{\binom{n}{2}} B_n.$$

Expansion of the tridiagonal determinants gives $B_0=1$, $B_1=r+2$ and

$$B_{n+2}=2(r+1)B_{n+1}-bB_n.$$

The sequence $A_{n+1}$ satisfies the same recurrence, starting at $r+1$ and $(r+1)(r+2)$. Thus $A_{n+1}=(r+1)B_n$. Eliminating the intervening terms gives

$$B_{n+4}=2(r+1)(r+2)B_{n+2}-b^2 B_n.$$

Equation (1) gives $e_0,e_1,e_2,e_3=1,1,r+2,r+4$ and $e_{n+4}=2(r+2)e_{n+2}-r^2e_n$. Substituting directly into the preceding recurrence, and checking $n=0,1,2,3$, proves

$$B_n=(r+1)^{\lfloor n/2\rfloor}e_{n+1},\qquad A_n=(r+1)^{\lceil n/2\rceil}e_n.$$

The zeroth value $A_0=1$ uses the empty determinant. To finish, use $\binom{n}{2}+\lceil n/2\rceil=\lceil n^2/2\rceil$ and $\binom{n}{2}+\lfloor n/2\rfloor=2\lfloor n^2/4\rfloor$. Since $H_0(Y_r)=1$, this proves both formulas of Theorem 1 for every index.

## 7   Formal verification and independent checks

The Lean statements in [`Journal.lean`](../lean/Journal.lean) start with actual finite matrix inverses. Each coefficient uses a section large enough to contain all its summands. The theorem `multiply` proves the Riordan multiplication law for every finite size by truncating the series, and `diagEntry` checks the finite summation limit. The theorems `Tleft` and `Tright` establish both matrix identities. In particular the hypotheses do not require $r$, $r+1$ or any Hankel determinant to be invertible.

The theorem `conjecture` proves (2) and `shiftedConjecture` proves (3). The declaration `companionConjecture` concerns the inverse of $A_p$. The discrepancy (4) is `discrepancy`, while `exampleOne` works over the integers. In [`Fractions.lean`](../lean/Fractions.lean), `primarySeries` and `conjugateSeries` show that the continued fractions, interpreted through their periodic tail equations, select the indicated diagonal series.

**Independent calculation.** We formed $T_r$ by expanding its two rational series, with entries

$$\sum_{j=0}^k\binom{k}{j}r^j\binom{i-j}{k},\qquad i\geq k.$$

Integer triangular inversion and multiplication check the conjugation on sections of order 29 for $-6\leq r\leq6$. Fraction-free elimination on all three diagonal sequences through index 14 checks 585 determinants. These checks include both degenerate values $r=0,-1$.

**Literature scope.** LuminaBench [2] proved (2), the prediction on p. 16. Our focus is the separate conjecture on p. 18 and its parameter shift. We found no previous resolution of the latter.

### References

[1] P. Barry. [On the Inverses of a Family of Pascal-Like Matrices Defined by Riordan Arrays](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry3/barry252.pdf#page=16). Journal of Integer Sequences 16 (2013), Article 13.5.6, pp. 16–18.

[2] LuminaBench. [Inverse Pascal-like Hankel determinants](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/inverse-pascal-hankel). Lean proof, 4 December 2026.
