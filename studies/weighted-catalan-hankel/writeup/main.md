# Hankel determinants of weighted Catalan transforms

> Technical note for the Lean formalization. The main statement is [`CatalanHankel.literal_conjecture`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 3 of Deveci and Shannon. The determinant of their complex Catalan transform is independent of the Fibonacci parameter, even though that parameter occurs in every sufficiently large entry. We explain the cancellation by a unit triangular change of basis. For every normalized second-order recurrence, this change gives a tridiagonal matrix over an arbitrary commutative ring. We also give a diagonal reduction with determinant-one multipliers and classify the ranks over fields of characteristic zero. The proofs are formalized in Lean 4.

## 1   The conjecture

Let $F_0=0$, $F_1=1$ and $F_{j+2}=kF_{j+1}+F_j$, with $k$ a positive integer. Put $i^2=-1$. In the notation of [1, pp. 6–7, 9–10], define

$$c_m=\sum_{j=1}^{m}\frac{j}{2m-j}\binom{2m-j}{m-j}i^j F_j,\quad H_n=(c_{r+s})_{0\leq r,s\leq n}.\qquad (1)$$

**Theorem 1.** For every $n\geq0$, $\det H_n=x_n$, where

$$x_0=0,\qquad x_1=1,\qquad x_{n+2}=i x_{n+1}+x_n.$$

Moreover, $H_n$ has rank $n$ if $3\mid n$ and rank $n+1$ otherwise. The determinant statement is the conjecture. The rank statement determines the precise defect at every zero.

## 2   Conventions

The initial line after (1) in [1, p. 2] prints $F_{k,1}=0=1$. This is inconsistent in the complex field. The first transformed term on p. 7 is $i$, which forces $F_1=1$ because the one-term sum is $iF_1$. The same choice gives Fibonacci and Pell numbers for $k=1,2$ as specified there. We use the empty sum $c_0=0$ and the determinant of size $n+1$ as in the explicit examples on p. 9. There is a further discrepancy on p. 7. The composition $g(x c^{(i)}(x))$ there has linear coefficient one, whereas (1) has coefficient $i$. We follow the explicit sum of p. 6 and the matrices of p. 9. The ordinary unweighted transform in [2] is a related construction.

## 3   The general identity

Work first over a commutative ring $R$ with identity. Set $f_0=0$, $f_1=1$ and $f_{j+2}=A f_{j+1}+B f_j$. Define the integer array $b$ by $b_{00}=1$, with zeros outside $1\leq j\leq m$ for $m>0$ and zeros elsewhere in row zero. In the indicated range put

$$b_{mj}=\binom{2m-j-1}{m-1}-\binom{2m-j-1}{m}.\qquad (2)$$

Write $a_m=\Sigma_{j=0}^m b_{mj} f_j$, and $G_n=(a_{r+s})_{0\leq r,s\leq n}$. Define $U_0(t)=0$, $U_1(t)=1$ and $U_{j+2}(t)=tU_{j+1}(t)-U_j(t)$.

**Theorem 2.** There are square matrices $V,W$ of determinant one, of size $n+1$ over $R$, satisfying

$$VG_nW=\mathrm{diag}(-U_n(2+B),1,\ldots,1).\qquad (3)$$

In particular, $\det G_n=-U_n(2+B)$. Formula (2) allows the theorem to hold even when the integer denominators in (1) are nonunits.

## 4   The triangular array

For $1\leq j\leq m$, multiplying (2) by $2m-j$ changes the two terms to $m$ and $m-j$ times the same binomial coefficient $\binom{2m-j}{m}$. This proves the coefficient identity in (1). Pascal’s identity, including the end terms, gives

$$b_{m+1,j+1}-b_{m+1,j+2}=b_{mj}\qquad (m,j\geq0).\qquad (4)$$

At $j=0<m$ the two middle coefficients in the odd row $2m-1$ are equal. At $j=m$ equation (4) follows from $b_{mm}=1$.

For a column $g$, write $C_m g=\Sigma_j b_{mj}g(j)$ and $(Pg)(j)=\Sigma_{q=0}^{j}g(q+1)$. Multiplying (4) by $(Pg)(j)$ and summing gives $C_{m+1}g=C_m(Pg)$. The terminal term vanishes since $b_{m+1,m+2}=0$.

Define columns $D_r$ by

$$D_0(j)=f_{j+1}-f_j,\quad D_1(j)=f_j,\quad D_{r+2}(j)=\sum_{q<j}D_{r+1}(q).$$

Each $D_r$ vanishes before $r$ and takes the value one there. Induction uses the last summation formula for $r+2$. Hence $L_{mr}=C_m D_r$ gives a unit lower triangular array, and its column of index one is the moment sequence $a_m$.

## 5   The exceptional boundary

Put $\alpha=A-1$, $\beta=2A+B-2$, $\gamma=A+B-1$. The columns obey

$$PD_0=\alpha D_0+\beta D_1+\gamma D_2,\qquad PD_j=D_{j-1}+2D_j+D_{j+1}\quad(j\geq1).$$

Indeed, $D_0(q+1)=\alpha D_0(q)+\gamma D_1(q)$. Summing, the two unscaled sums telescope or accumulate to $D_0+D_1$ and $D_1+D_2$. For $j=1$ the sum of $f_1,\ldots,f_{q+1}$ is $D_2(q)+f_q+f_{q+1}$. For $j\geq2$ use $D_j(q+1)=D_j(q)+D_{j-1}(q)$ before summing.

Thus each row $u=L_{m,*}$ produces the next row $u'$ by

$$u'_0=\alpha u_0+\beta u_1+\gamma u_2,\quad u'_j=u_{j-1}+2u_j+u_{j+1}\quad(j\geq1).\qquad (5)$$

Take the symmetric tridiagonal array $T$ with both off-diagonals equal to one and diagonal

$$0,\quad 3-A,\quad 2+B,\quad 2+B,\quad\ldots\ .$$

Write $v=L_{s,*}T$ and let $v'$ denote the analogous row for $s+1$. Each entry is a sum of at most three terms. We next verify that this choice of $T$ transfers the shift in (5) between the two row indices.

## 6   A finite telescoping calculation

By (5), substituting the three terms defining each entry of $v$ gives

$$v'_0=\alpha v_0+v_1,\qquad v'_1=\beta v_0+2v_1+v_2,$$

$$v'_2=\gamma v_0+v_1+2v_2+v_3,\qquad v'_j=v_{j-1}+2v_j+v_{j+1}\quad(j\geq3).$$

For example $v_0=L_{s,1}$ and $v_1=L_{s,0}+(3-A)L_{s,1}+L_{s,2}$. Their combination $\alpha v_0+v_1$ gives exactly $L_{s+1,1}$. For any cutoff $N\geq3$ one has

$$\sum_{j<N}(u'_jv_j-u_jv'_j)=u_Nv_{N-1}-u_{N-1}v_N.\qquad (6)$$

The first three terms leave $u_3v_2-u_2v_3$. Every new term cancels the previous boundary and replaces it by the next. If $N\geq m+3$, the right side vanishes.

Iterate (6) to transfer $m$ shifts from the first row to the second. The resulting first row is $(1,0,\ldots)$, which picks out $L_{s+m,1}=a_{m+s}$. All pairings have finite support. Restricting to $0\leq m,s\leq n$ loses no terms because both original rows of $L$ vanish beyond $n$. For the leading blocks of size $n+1$ this proves

$$G_n=L T L^{\top}.\qquad (7)$$

## 7   Determinants and diagonal reduction

In (7) the determinant of $L$ is one. Write $t=2+B$. A tridiagonal block of size $r$ with constant diagonal $t$ and unit off-diagonals has determinant $U_{r+1}(t)$. Indeed its first two values are $1,t$ for sizes zero and one. Expansion in the first row and then down the first column of the second minor gives the defining recurrence.

For $n=0$ the matrix $T$ is zero. For $n\geq1$ its first diagonal entry is zero, so only the second minor contributes. The first column of that minor has a single one at its top. The remaining constant block has size $n-1$. This proves $\det T=-U_n(t)$ and explains why $3-A$ disappears.

To obtain (3), let $Y$ agree with $T$ except that column zero is $(-1)^n e_n$, where $e_j$ is the unit vector at index $j$. The minor deleting row $n$ and column zero is unit lower triangular. Expansion down column zero gives $\det Y=1$. Put $M=\mathrm{adj}(Y)T$. Its columns of positive index are $e_j$.

Let $D=\mathrm{diag}(M_{00},1,\ldots,1)$ and $E=M-D$. Only column zero of $E$ can be nonzero, and its top entry vanishes. Thus $ME=E$ and $M(1-E)=D$. The matrix $1-E$ is unit lower triangular, so $M_{00}=\det T$. Multiplying by the adjugates of $L$ and its transpose in (7) completes the proof over $R$. No pivot needs to be divided out.

## 8   From arbitrary weights to the conjecture

Let $K$ be a field of characteristic zero. For $f$ with parameters $a,b$ as in Section 3 and weight $w\in K$, replace $i^j F_j$ in (1) by $w^j f_j$. Denote the resulting matrix by $H_n(a,b,w)$. If $g$ has parameters $A=wa$, $B=w^2 b$, then $w^j f_j=w g_j$. The equality holds at zero and one and propagates by the recurrence, including $w=0$.

The coefficient calculation and (3) give, for determinant-one matrices $V,W$,

$$VH_n(a,b,w)W=w\,\mathrm{diag}(-U_n(2+w^2 b),1,\ldots,1),$$

$$\det H_n(a,b,w)=-w^{n+1}U_n(2+w^2 b).\qquad (8)$$

Taking $a=k,b=1,w=i$ gives $t=1$. Put $y_n=-i^{n+1}U_n(1)$. Direct substitution gives

$$y_0=0,\qquad y_1=1,\qquad y_{n+2}=i y_{n+1}+y_n.$$

This proves the conjecture. In particular, the first five determinants are $0,1,i,0,i$, exactly as on p. 9 of [1]. Since $U_{n+3}(1)=-U_n(1)$ and the initial triple is $0,1,1$, the only zero indices are multiples of three. The diagonal reduction proves the stated ranks, including the size-one case.

## 9   The complete pattern of rank loss

Fix $b,w\in K$ with $w\ne0$. There is an integer $d\geq0$, independent of $a$, such that

$$\mathrm{rank}\,H_n(a,b,w)=n\quad\Longleftrightarrow\quad d\mid n.\qquad (9)$$

All other ranks are $n+1$. Here $0$ divides exactly zero. For $w=0$ every entry vanishes, which explains the nonzero assumption.

**Proof.** By (8) and the diagonal form it remains to locate the zeros of $U_n(t)$ at $t=2+w^2b$. If no positive zero exists, take $d=0$. Otherwise let $d$ be the least positive zero. The recurrence run backwards shows that two consecutive values cannot both vanish, since $U_1=1$. Hence $U_{d+1}\ne0$. The identity

$$U_{d+j}=U_{d+1}U_j\quad(j\geq0)$$

holds at $j=0,1$ and then by the same second-order recurrence. Subtracting $d$ repeatedly preserves vanishing, and minimality leaves precisely remainder zero. This proves (9).

As examples, $t=2$ gives $U_n=n$ and $d=0$, while $t=0$ gives $d=2$. For $t=1$ we recover $d=3$. The proof works without an algebraic closure or a choice of roots of a characteristic polynomial. The ring statement (3) also retains the full equivalence by determinant-one operations when the exceptional factor is a zero divisor.

## 10   Formal verification and scope

The Lean development starts from the integer coefficient difference (2). `Ballot` proves the finite summation identity. `Production`, `Dual` and `MatrixForm` establish (5)–(7) for bounded matrices. `Continuant` expands both minors. `Pivot` and `Normal` implement the adjugate argument, with the transpose of $T$ arising from the order of multiplication. Symmetry makes the two descriptions agree.

`Weights` proves (8) with the binomial fractions from (1). In `Journal`, `identify` derives the initial value from the first transformed term. `literal_conjecture` displays the double-indexed entries and the finite sum without appealing to the name of a transform. `Ranks` proves `rank_journal` and `rank_pattern`.

As an independent arithmetic test, pivoted fraction-free elimination over Gaussian integers evaluated 807 determinants from the defining sums. These tests include $k=0$ and zero weights. The general results rest on the formal proofs.

### References and source text

[1] Ö. Deveci and A. G. Shannon. [On the Complex-Type Catalan Transform of the k-Fibonacci Numbers](https://cs.uwaterloo.ca/journals/JIS/VOL25/Deveci/deveci5.pdf), J. Integer Sequences 25 (2022), Article 22.4.6. [Journal source file](https://cs.uwaterloo.ca/journals/JIS/VOL25/Deveci/deveci5.tex), equations (1), (3) and Conjecture 3.

[2] S. Falcón. [Catalan transform of the k-Fibonacci sequence](https://doi.org/10.4134/CKMS.2013.28.4.827), Commun. Korean Math. Soc. 28 (2013), 827–832.
