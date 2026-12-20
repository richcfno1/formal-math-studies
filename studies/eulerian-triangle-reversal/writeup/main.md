# Reversal and positivity for generalized Eulerian triangles

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove the prediction in Barry’s Example 18 for a reversal followed by an inverse binomial transform. We find a three-term recurrence giving the gamma expansion of every transformed row. For a real parameter $r$, nonnegative gamma coefficients, positive entries and strict increase up to the middle of every row all have the same sharp range $r\geq -1$. Below it the second column is eventually negative. We also characterize the parameters giving natural numbers throughout.

## 1   The question at the level of entries

Use the exponential generating function in Theorem 14 of [1] with parameters $(r,1,1)$. Write $p_{n,i}=[t^i]P_n(t;r,1,1)$ and extend each row by zero to column $n$ when necessary. The input series is

$$\sum_{n\geq 0} P_n(t;r,1,1)\frac{x^n}{n!}=e^{rx(t-1)}\left(\frac{t-1}{t-e^{x(t-1)}}\right)^{r+1}. \qquad (1)$$

Reverse row $k$ in its full width $k+1$. Apply the inverse binomial transform of order $r-1$ down each resulting column. Thus the object in question is

$$b_{n,i}=\sum_{k=i}^{n}\binom{n}{k}(1-r)^{n-k}p_{k,k-i}. \qquad (2)$$

**Theorem 1.** For every real $r$ the rows in (2) are symmetric with both ends equal to one. Their bivariate generating function is

$$\sum_{n\geq 0}\sum_{i=0}^{n} b_{n,i}t^i\frac{x^n}{n!}=e^{(1-rt)x}\left(\frac{1-t}{1-te^{(1-t)x}}\right)^{r+1}. \qquad (3)$$

We use the normalized formal powers defined below. This convention gives a value even when the displayed quotient is indeterminate.

## 2   Normalization before specialization

All series are in $x$ with real coefficients. Write $E(c)=e^{cx}$ and $[F]_n=n![x^n]F$. For $D(0)=1$, define $F=D^{-a}$ by the two conditions

$$F(0)=1,\qquad DF'=-aD'F. \qquad (4)$$

The coefficient of degree $n$ determines the next coefficient of $F$, since its multiplier is $n+1$. This proves existence and uniqueness successively. The formal binomial expansion in $D-1$ satisfies (4) by differentiation. For $a$ a natural number, differentiating $D^a F$ also gives $D^a F=1$. This last equality is proved directly in Lean.

To remove a possible zero denominator, put

$$A(c)=\sum_{m\geq 1}c^{m-1}\frac{x^m}{m!},\qquad D(u,v)=1-v A(u-v). \qquad (5)$$

In particular $A(0)=x$. The elementary identity $(u-v)D(u,v)=u-vE(u-v)$ permits cancellation before taking powers. We use the following two series with $r$ held fixed.

$$P(u,v)=E(r(v-u))D(v,u)^{-(r+1)}, \qquad (6)$$

$$B(u,v)=E(u-rv)D(u,v)^{-(r+1)}. \qquad (7)$$

At $(u,v)=(1,t)$ these are the right sides of (1) and (3). For $t=1$, (7) reads $E(1-r)(1-x)^{-(r+1)}$. The normalization takes a single power of a unit series. In particular it requires no choice of a real power for a negative scalar.

The relation $B(u,v)=E((1-r)u)P(v,u)$ follows at once by adding exponents. Its interpretation as (2) requires control of the degree of each row. We establish this next.

## 3   A differential system

Write $D=D(u,v)$, $A=A(u-v)$, $B=B(u,v)$, and $R=A/D$. Then $R(0)=0$. We have $1+vR=1/D$ and $(1+uR)D=E(u-v)$ by (5). Differentiating the quotient and using $D'=-v E(u-v)$ gives

$$R'=\frac{E(u-v)}{D^2}=(1+uR)(1+vR). \qquad (8)$$

Equation (4) applied to (7) gives the companion identity

$$B'=(u-rv+(r+1)v(1+uR))B=(u+v+(r+1)uvR)B. \qquad (9)$$

Set $J_k=BR^k$ for integers $k\geq 0$ and $M_{n,k}=[J_k]_n$. The initial column values are $M_{0,0}=1$ and $M_{0,k}=0$ for $k>0$. Equations (8) and (9) give

$$J_k'=k J_{k-1}+(k+1)(u+v)J_k+(k+1+r)uv J_{k+1}. \qquad (10)$$

At $k=0$ omit the first term. Differentiation shifts the exponential coefficients by one place, so the same right hand side with $M_{n,j}$ in place of $J_j$ equals $M_{n+1,k}$.

This recurrence has a grading. Give $u+v$ weight one and $uv$ weight two. At level $n$ every monomial in column $k$ has weight $n-k$. Indeed the three source columns have weights $n-k+1$, $n-k$ and $n-k-1$, and the three multipliers supply zero, one and two additional units. Columns $k>n$ vanish. Keeping track of the number of factors $uv$ now yields a recurrence free of both variables.

## 4   The gamma coefficients

Start with $G_{0,0,0}=1$ and all other entries at level zero equal to zero. Interpret all negative indices as zero. Define the next level by

$$G_{n+1,k,j}=kG_{n,k-1,j}+(k+1)G_{n,k,j}+(k+1+r)G_{n,k+1,j-1}. \qquad (11)$$

**Lemma 2.** The support satisfies $k+2j\leq n$, and

$$M_{n,k}=\sum_{k+2j\leq n}G_{n,k,j}(uv)^j(u+v)^{n-k-2j}. \qquad (12)$$

**Proof.** At level zero the claimed expansion gives the initial values. If $k+2j>n+1$, each allowed predecessor in (11) lies outside the preceding support. In the induction step insert (12) into (10) at the coefficient level. In the third sum increase the index $j$ by one, absorbing the extra factor $uv$. All three exponents of $u+v$ then equal $n+1-k-2j$. The resulting coefficients are exactly (11). This argument also covers a zero exponent and the boundary $j=0$.

Taking $k=0$ gives a symmetric homogeneous form of degree $n$ for $[B]_n$. Denote its gamma coefficients by $\gamma_{n,j}=G_{n,0,j}$. Setting $u=1$ yields the basis $t^j(1+t)^{n-2j}$. Each member has lowest degree $j$ with coefficient one, so this expansion is unique.

For $j=0$, (11) gives $\gamma_{n,0}=1$ by induction. Consequently the two extreme coefficients of the form are one, including the single entry at $n=0$. For $r=-1$, the last multiplier at $k=0$ vanishes. All $\gamma_{n,j}$ with $j>0$ vanish and the rows reduce to the binomial triangle.

## 5   Identifying the array

For any list $c_0,\ldots,c_n$ write $H_n(c;u,v)=\sum_i c_i u^{n-i}v^i$. The preceding lemma provides such a representation for $[B(u,v)]_n$. To see that the input also admits one, use the inverse translation

$$P(u,v)=B(v,u)E((r-1)v). \qquad (13)$$

In its coefficient of order $n$, each form of degree $k$ from $B(v,u)$ is multiplied by $\binom{n}{k}(r-1)^{n-k}v^{n-k}$. Thus (13) gives a homogeneous form of degree $n$. Its coordinates are unique, since setting $u=1$ gives equality of polynomials on the infinite field of real numbers. By (1) they must be $p_{n,i}$.

Exchanging the variables of $H_k$ reverses its $k+1$ coordinates. In the forward translation of Section 2 the factor $u^{n-k}$ preserves the column. We obtain

$$[B(u,v)]_n=\sum_{k=0}^{n}\binom{n}{k}(1-r)^{n-k}u^{n-k}H_k(p_k;v,u). \qquad (14)$$

Reading the coefficient of $u^{n-i}v^i$ proves (2). Reading the same coefficient from (12) instead gives

$$b_{n,i}=\sum_{0\leq j\leq\min(i,n-i)}\gamma_{n,j}\binom{n-2j}{i-j}. \qquad (15)$$

This completes Theorem 1. The proof includes $t=0$, which would require care in a derivation involving $1/t$. For instance at $r=3$ the transformed fourth row is $(1,48,150,48,1)$. In (15) the three gamma coefficients are $1,44,56$.

## 6   Sharp parameter ranges

**Theorem 3.** Each of the following properties for all rows is equivalent to $r\geq -1$.

**(i)** Every gamma coefficient is nonnegative.

**(ii)** All entries within the triangle are strictly positive.

**(iii)** Every row satisfies $b_{n,i}<b_{n,i+1}$ whenever $i<\lfloor n/2\rfloor$.

Moreover all entries are natural numbers exactly when $r+1$ is a natural number, with zero admitted among the natural numbers.

**Proof.** For $r\geq -1$, all three multipliers in (11) are nonnegative. Equation (15) gives $b_{n,i}\geq\binom{n}{i}$ from its first summand alone. As $i$ moves one step toward the middle, this first summand increases strictly. Each other binomial term increases weakly, extending it by zero outside its support. This follows from the ratio of successive coefficients in a binomial row, whose center after the shift is again $n/2$.

To prove necessity, the recurrence at $(k,j)=(1,0)$ gives $G_{n,1,0}=2^n-1$. Summing (11) at $(0,1)$ now yields

$$\gamma_{n,1}=(1+r)(2^n-1-n),\qquad b_{n,1}=n+\gamma_{n,1}\quad(n\geq 1). \qquad (16)$$

For $r<-1$ we have $\gamma_{2,1}<0$. Since $2^n-1-n\geq n(n-1)/2$, the second column is negative as soon as $(n-1)(-1-r)>2$. This also precludes strict increase from the left edge.

Finally, if $r+1$ is natural, (11) and (15) preserve natural numbers. Conversely eventual negativity rules out $r<-1$, and $b_{2,1}=r+3$ then gives integrality of $r+1$.

## 7   Formal verification and independent checks

The Lean development works in the formal power series ring over the reals. The statement `barry` in `Journal.lean` combines the endpoint and reflection identities with the generating function of the actual transformed entries. The statement `triangular` treats indices beyond the row. For natural exponents, `originalGF` and `finalGF` give the cleared versions of the printed fractions. The separate theorem `atOne` resolves their common singular specialization.

The key link is `transformedEntry`. It identifies the sum over the reversed input coordinates with the coefficients of (12). The proof constructs homogeneous forms for both series and proves coordinate uniqueness. The equivalences in Section 6 are checked in `gamma_iff`, `positive_iff`, `rising_iff` and `allNatural`. These apply to the array identified by that link.

Only propositional extensionality, classical choice and quotient soundness are allowed.

A separate rational computation expands both normalized powers by the generalized binomial formula through degree twelve. For each input parameter it interpolates each row independently, checks three extra evaluation points, and compares (2) with the output series. The eleven parameter choices give 143 rows and 1,001 checked entries. These finite checks can reveal transcription errors. The formal identities hold for unbounded row indices.

### Reference

[1] Paul Barry. [General Eulerian Polynomials as Moments Using Exponential Riordan Arrays](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry4/barry271.pdf#page=11). Journal of Integer Sequences 16 (2013), Article 13.9.6. Theorem 14 and Example 18, pp. 8 and 11.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
