# Switched binary observations of a stationary Markov chain

## 1. Question and conventions

Let $S$ be finite. Fix a stochastic matrix $P$, a strictly positive stationary law $\mu$, and an onto map $g:S\to\{0,1\}$. Write $P^*$ for reversal with respect to this law. Strong lumpability means that $P(i,g^{-1}(b))$ is constant on each starting fibre of $g$, for both target bits $b$. It suffices to test $b=1$ by row stochasticity. This is the classical block criterion of [Kemeny and Snell, *Finite Markov Chains*, Chapter VI, Theorem 6.3.2](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf). Their Theorem 6.4.8 uses variance in the reversible regular case.

We allow $P$ to be nonreversible and reducible. A control $s\in[-1,1]$ selects
$$
P_s=\tfrac12((1+s)P+(1-s)P^*).
$$
For related mixtures in mixing and hitting-time questions see [Aldous and Fill, Chapter 9, Section 9.4](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch9.S4.html). Detailed balance between $P$ and $P^*$ gives $P_s^*=P_{-s}$ and $\mu P_s=\mu$. In Lean, `Chain` carries both kernels, the balance relation and row normalizations. Positivity of $\mu$ forces the reverse kernel to be nonnegative.

Let $R$ be an arbitrary relation, possibly infinite. A protocol is legal when all settings lie in the interval and each consecutive pair belongs to $R$. A single transition may use any setting in the interval. For a legal protocol $s_1,\dots,s_n$ we observe the law of the bit string $g(X_0),\dots,g(X_n)$ from $X_0\sim\mu$, using $P_{s_j}$ from step $j-1$ to $j$. The recursive definition `predict` gives the conditional probability of each suffix by summing over the next state. `word` applies the initial mask and averages. Compared with the statistical discrimination question of [Kiefer and Sistla (2016)](https://arxiv.org/abs/1507.02314v2), our quantifiers range over unknown chains and exact controlled distributions.

Write $f=1_{\{g=1\}}$, and let $Q$ replace a function by its stationary conditional mean given the bit. Define
$$
E(P)=\sum_i \mu_i\big((I-Q)Pf\big)_i^2 .
$$
It vanishes exactly at strong lumpability, since each weight is positive. This is `energy_zero`.

**Conjecture formulated here.** The following are equivalent for every $R$.

1. Any two such chains agreeing on every legal observed word agree about forward strong lumpability. Their state sets may differ.
2. On the three-dimensional space of polynomials $F(s,t)=A+B(t-s)-Cst$, evaluation at $(-1,1)$ belongs to the linear span of at most three legal pair evaluations.
3. There is a finite uniform Lipschitz constant for recovery of $E$ from observable two-step defects, with the defect discrepancy defined below.

Moreover, failure of the first condition always has a strictly positive five-state witness. The constant in the third condition is exactly the corresponding extrapolation constant on the polynomial space. We determine it explicitly for three families of interval designs. All these assertions hold.

## 2. From observations to a three-dimensional space

Let $W(b;s,c;t,d)$ denote a three-letter probability, with analogous shorter forms. Define
$$
K(s,t)=\sum_{b=0,1}\left[
 W(1;s,b;t,1)-\frac{W(1;s,b)W(b;t,1)}{W(b)}
\right].
$$
Both denominators are positive by surjectivity and full support. Thus word agreement gives equality of $K$ on legal pairs. In the first term, reversing the first transition changes the conditional past factor into $P_{-s}f$. Within each middle bit, the quotient subtracts the product of the conditional means, multiplied by the mass of that bit. With $z_s=(I-Q)P_s f$ we obtain
$$
K(s,t)=\langle z_{-s},z_t\rangle_\mu.
$$
`backward`, `covariance` and `observable` prove this from finite sums.

Write $a=\langle z_1,z_1\rangle_\mu$, $b=\langle z_1,z_{-1}\rangle_\mu$, $c=\langle z_{-1},z_{-1}\rangle_\mu$. Affinity of $z_s$ gives
$$
K(s,t)=T_{abc}(s,t)
=\tfrac14((1-s)(1+t)a+2(1+st)b+(1+s)(1-t)c).
$$
In particular $K(-1,1)=a=E(P)$. The triple need not be observable, but this one linear functional may be. The polynomial coordinates in the conjecture correspond to $(a,b,c)=(A+2B+C,A-C,A-2B+C)$.

`Separates` means every $T_{abc}$ vanishing at all legal pairs has $a=0$. `Bound` at $L\ge0$ means $|a|\le Le$ whenever $e\ge0$ and $|T_{abc}|\le e$ on those pairs. `Stable` means the same inequality with $a$ replaced by the difference of two chain energies and $T$ replaced by the difference of their two-step defects. Taking differences proves sufficiency of both algebraic conditions. For necessity, a linear span argument alone would miss both positivity constraints and the potential information in long words.

## 3. A positive family whose entire observed law factors through adjacent pairs

Use five states $0,\ldots,4$ with uniform mass and bit one only at state $4$. For $x=(x_1,x_2)$ write $\widehat x=(x_1,-x_1,x_2,-x_2,0)$ and $h=(1,1,1,1,-4)$. For any two vectors $x,y$ let
$$
P_{ij}=\tfrac15+r(\widehat x_i h_j+h_i\widehat y_j).
$$
All row and column sums equal one. The transpose exchanges $x,y$. For any two choices of these vectors one common $r>0$ gives strictly positive entries for both matrices. For instance, take $1/[5(1+U)]$, with $U$ the sum of absolute perturbations before scaling over all entries of both matrices.

Set $x_s=((1+s)x+(1-s)y)/2$. The switched chain replaces $(x,y)$ by $(x_s,x_{-s})$. Its arrival probability at the singleton is $1/5-4r\widehat{x_s}_i$. Both block averages are $1/5$. Hence
$$
K(s,t)=\frac{32r^2}{5}\, k(s,t),\qquad
k(s,t)=x_{-s}\cdot x_t=T_{x\cdot x,\ x\cdot y,\ y\cdot y}(s,t).
$$

A direct recursion proves that no further information about the vectors survives in longer legal words once $r$ is fixed. Suppose the conditional suffix probability has quartet values $u+w\widehat{x_t}_i$ and singleton value $v$, where $t$ is the first transition of the suffix. For the empty suffix take $(u,v,w)=(1,1,0)$ and a dummy $t=0$. Prepending setting $s$ with arrival bit zero gives a new representation along $x_s$, with coefficients
$$
(4u/5+2rw k(s,t),\ 4u/5-8rw k(s,t),\ 4ru).
$$
Prepending a one gives $(v/5,v/5,-4rv)$. Indeed the hidden components sum to zero and $\widehat{x_{-s}}\cdot\widehat{x_t}=2k(s,t)$. The initial probability after masking is $4u/5$ or $v/5$. The dummy setting drops out because the last coefficient starts at zero. This proves `all_words` by induction, including single transitions unrestricted by $R$.

## 4. Realizing a difference against a lumpable chain

Given any $a>0$ and any $b,c\in\mathbb R$, let
$$
k=b/\sqrt a,\quad d=c-k^2,\quad
x=(\sqrt a,0),\quad y=(k,(d+1)/2),\quad w=(0,(d-1)/2).
$$
The Gram triples of $(x,y)$ and $(0,w)$ differ by exactly $(a,b,c)$, since $((d+1)^2-(d-1)^2)/4=d$. Choose one common positive scale as above. The second model is strongly lumpable. The first has energy $32r^2 a/5>0$. Their defect difference is $32r^2T_{abc}/5$.

If `Separates` fails, change the sign of the triple if necessary to obtain $a>0$. Vanishing on every legal pair now entails agreement on every legal word by Section 3. This proves the claimed sharp obstruction to yes/no identification. In particular $(1,0,-1)$ vanishes on the entire diagonal. Even all time-homogeneous experiments together cannot decide the property in this class.

If `Bound` fails at nonnegative $L$, a violating triple has $|a|>Le\ge0$. Apply the same construction after changing sign when necessary, and multiply $e$ by the common positive scale factor. This violates `Stable`. Thus the extrapolation constant is sharp for actual pairs of chains and remains sharp when one chain is required to be lumpable. The argument concerns the ratio of discrepancies. It does not require arbitrary prescribed absolute amplitudes to be physically realizable.

## 5. Compression and the need for three pairs of settings

At a pair $i=(s,t)$ set $U_i=(1+st)/2$ and $V_i=(1+s)(1-t)/4$. Then $T(i)=a+U_i(b-a)+V_i(c-a)$. Put $D_{ij}=U_iV_j-V_iU_j$.

Under `Separates` a legal pair exists, by testing a nonzero constant. Fix such an $i$. If some $D_{ij}\ne0$, the affine form
$$
D_{ij}+(V_i-V_j)U+(U_j-U_i)V
$$
has nonzero constant, so it is nonzero at some legal $k$. Its value there is $\Delta=D_{ij}+D_{jk}+D_{ki}$. The weights $(D_{jk},D_{ki},D_{ij})/\Delta$ on $i,j,k$ recover the constant of every affine form. If all $D_{ij}=0$ and $(U_i,V_i)$ vanishes then $i$ itself evaluates the constant. Otherwise choose a nonzero coordinate, say $U_i$. Testing $U_i-U$ yields a legal $k$ with $U_i\ne U_k$. The weights $(-U_k,U_i)/(U_i-U_k)$ on $i,k$ recover the constant by collinearity. The other coordinate works identically. This proves `compression`. Repeated pairs and zero weights are permitted. The sum of absolute weights gives a finite bound, and a finite bound implies separation by taking $e=0$.

Consider exactly $(0,0),(0,1/2),(1/2,1/2)$. Solving their three equations determines $a$. Deleting the first, second or third respectively leaves an invisible triple $(1,-3,9)$, $(1,0,-1)$ or $(1,-1,1)$. Thus all three may be essential even with all words generated by the retained pairs. See `irreducible`.

## 6. Sharp constants for asymmetric windows

Assume $0\le p\le q\le1$, $q>0$ and both settings in $[-p,q]$. Put $H=p+q$. The following identities hold for every $F=A+B(t-s)-Cst$, with $F_*=F(-1,1)$. Each right side uses only pairs allowed by the indicated policy.

For both orders,
$$
2qH F_*=(1+q)^2 F(-p,q)+(1-q)^2 F(q,-p)-2(1-pq)F(q,q).
$$
For rising settings $s\le t$,
$$
q^2H F_*=(1-q)^2H F(0,0)+2q^2 F(-p,q)-(H-2pq) F(q,q).
$$
For falling settings $t\le s$,
$$
q^2 F_*=(1+q)^2 F(0,0)-2q F(q,0)- F(q,q).
$$
The sums of absolute weights after normalization give the three upper bounds. Here $H-2pq=p(1-q)+q(1-p)\ge0$.

To see equality for the full square, take $F=q^2-pq-2st$. Its modulus is at most $qH$ because $-pq\le st\le q^2$. At the target the ratio is $(2+q^2-pq)/(qH)$.

In the rising triangle take $F=q^2H-2[Hst+pq(t-s)]$. The bracket lies between zero and $q^2H$. For the lower bound, at fixed $s$ its slope in $t$ is $Hs+pq$. The minimum is either $Hs^2$ at $t=s$ or $q^2(s+p)$ at $t=q$. For the upper bound subtract the bracket from $q^2H$ to get $H(q-t)(q+s)+q^2(t-s)\ge0$. The target ratio is $1+2(H-2pq)/(q^2H)$.

In the falling triangle take $F=q^2-2[st+q(s-t)]$. The bracket is $t^2+(s-t)(q+t)\ge0$ and its complement in $q^2$ equals $(q-s)(q+t)\ge0$. The target ratio is $1+2/q^2+4/q$, independent of $p$. Section 4 transfers all three extremizers to positive chains. `three_rates` combines the bounds as necessary and sufficient conditions for every $L\ge0$.

## 7. Checks and limits

The test script propagates exact rational distributions forward, independently of the backward proof. It checks 2,500 pairs on 100 balanced flows, 720 matching words in indistinguishable examples and 45,200 mesh points for extremizers. Those tests have no role in verification. In the general argument division uses positive block masses. The Gram construction uses $a>0$ and the sharp constants require $q>0$. The relation criterion itself also covers empty and degenerate designs. The model supplies the ability to implement a reversal mixture. It gives no physical protocol for producing the reverse dynamics from a single forward trajectory.
