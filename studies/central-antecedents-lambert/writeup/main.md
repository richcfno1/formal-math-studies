# Lambert W and the classification of central antecedents

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

The question in [Barry, Conjecture 14, p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL23/Barry/barry444.pdf#page=12) concerns the central entries of a family of Riordan arrays. The [ProbXiv solution record](https://probxiv.com/problems/on-the-central-antecedents-of-integer-and-other-sequences) already gives a Lagrange-inversion argument. This formalization develops the power-series substitution behind the proof, separates a singular entry from the printed ratio and describes all antecedents.

## 1. The identity

Work over $\mathbb Q[[x]]$. Define $D(A)$ by $[x^n]D(A)=[x^n]A^n$ for $n\ge0$. An antecedent of $G$ is a series $A$ with $D(A)=G$. Let $c=1+xc^2$ be the Catalan series. In the Riordan array with columns $c(x)(xc(x)^{m-2})^j$, the entry in row $2n$, column $n$ equals

$$[x^n]g_m=[x^n]c^{1-2n+mn}.$$

This defines $g_m$ for every nonnegative integer $m$. The negative exponents use the unit $c$ with $c(0)=1$. Let $W$ be the unique zero-constant series satisfying $W(x)e^{W(x)}=x$. The assertion proved in `Barry.conjecture14` is

$$[x^n]g_m=[x^n]A_m^n,\qquad A_m=\frac{-x(1-W(-x))^m}{W(-x)}.$$

The denominator here has zero constant term. To justify the quotient, put $T=-W(-x)$. Then $T e^{-T}=x$ and $A_m=e^{-T}(1+T)^m$. Multiplication by $W(-x)$ gives exactly the original numerator, and $W(-x)\ne0$, so this series is unique. See [Lambert.lean](../lean/Lambert.lean) for `W_unique` and `quotient_witness`.

## 2. Diagonal extraction by two substitutions

For a series $U$ with nonzero constant, let $T_U$ be the compositional inverse of $tU(t)$. Put

$$J_U(t)=\frac{(tU(t))'}{U(t)}=1+t\frac{U'(t)}{U(t)}.$$

For arbitrary $F$ and $n\ge0$ the useful form of the substitution is

$$[x^n]U(T_U(x))^n F(T_U(x))=[t^n]J_U(t)F(t).$$

Indeed, write the coefficient on the left as a formal residue with factor $x^{-n-1}\,dx$. Substituting $x=tU(t)$ cancels the $n$ powers of $U$ and leaves exactly the factor $J_U$. The residue change of variable and the diagonal identity are established in [Residue.lean](../lean/Residue.lean) and [Lagrange.lean](../lean/Lagrange.lean).

First take $U(t)=e^{-t}$. Its inverse parameter is $T$, and $J_U=1-t$. With $F=(1+t)^{mn}$ we get

$$[x^n]A_m^n=[t^n]\,(1-t)(1+t)^{mn}.$$

For the Catalan expression use $U(t)=(1+t)^{-2}$. Its inverse parameter is $c-1$ since $(c-1)c^{-2}=x$, and $J_U=(1-t)/(1+t)$. Taking $F=(1+t)^{mn+1}$ gives

$$[x^n]c^{1-2n+mn}=[t^n]\,(1-t)(1+t)^{mn}.$$

More generally `Barry.transfer` in [BarryResult.lean](../lean/BarryResult.lean) uses $F$ on the first side and $(1+t)F$ on the second. In `Barry.shifted_transfer` the power $mn$ is replaced by any nonnegative $k$, independent of $n$.

## 3. The exceptional coefficient

Taking the difference of successive binomial coefficients yields

$$[x^n]g_m=\binom{mn}{n}-\binom{mn}{n-1},$$

where the second term is zero at $n=0$. Away from $(m,n)=(0,1)$ this simplifies to

$$\frac{(m-2)n+1}{(m-1)n+1}\binom{mn}{n}.$$

At that pair the denominator vanishes. Direct extraction gives $-1$ and hence $g_0=1-x$. [Coefficients.lean](../lean/Coefficients.lean) checks the cross-multiplied formula without exclusions and the ratio only when its denominator is nonzero.

## 4. Inverting the central map

Fix $a\in\mathbb Q$ with $a\ne0$. For any $A$ with $A(0)=a$, invert $x/A(x)$ under composition and write its inverse as $tU(t)$. Then $U(0)=a$ and $A(x)=U(T_U(x))$. Thus the extraction rule with $F=1$ gives $D(A)=J_U$. Conversely, each such $U$ gives an $A$ by this formula.

Necessarily $G=D(A)$ has constant one. When $G(0)=1$, define

$$H(t)=\sum_{j\ge1}\frac{[x^j]G}{j}t^j,\qquad U(t)=a\exp H(t).$$

We have $1+tH'=G$, so $J_U=G$. Two choices of $U$ with equal logarithmic derivatives have constant ratio in characteristic zero. Their constant terms force that ratio to be one. This proves the existence and uniqueness claimed in `Barry.unit_classification`.

If $A(0)=0$, write $A=xB$. Then $[x^n]A^n=B(0)^n$ at every index, so the targets are exactly geometric series with initial coefficient one. For $g_m$, the coefficients of degrees one and two are $m-1$ and $2m^2-3m$. The second equals the square of the first only if $m^2-m=1$, impossible for integer $m$. In particular there is no zero-constant antecedent of $g_m$. The classification in [Classification.lean](../lean/Classification.lean) and `Barry.barry_classification` gives a single antecedent of each prescribed nonzero constant, with $A_m$ the one normalized to constant one.

