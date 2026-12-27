# From a Toeplitz moment box to an exact perturbation matrix

## 1. Data and question

Fix $N\ge1$. A data vector $m=(1,m_1,\ldots,m_N)$ is valid when $T_m=(m_{|i-j|})_{0\le i,j\le N}$ is positive definite. For real polynomials define

$$
[p,q]_m=\sum_{i,l}p_i q_l m_{|i-l|}.
$$

The Lean model uses coefficient sequences and explicit truncation degrees. Recovery at size $N$ uses only moments through $N$ and parameters through $N-1$. All concrete error measures below use those same prefixes. The general transfer theorem also permits an input functional on whole lag sequences.

Use the real specialization of the Szegő recurrence in [Kim and Reichel, author PDF p. 1, (1.2)](https://www.math.kent.edu/~reichel/publications/sz.pdf#page=1). Our $a_j$ corresponds to their $\gamma_{j+1}$. The sign is chosen so $a_0=-m_1$. Put $P_0^a=Q_0^a=1$, $D_0^a=1$ and

$$
\begin{aligned}
a_j&=-[zP_j^a,1]_m/D_j^a,\\
P_{j+1}^a&=zP_j^a+a_j Q_j^a,\\
Q_{j+1}^a&=Q_j^a+a_j zP_j^a,\\
D_{j+1}^a&=D_j^a(1-a_j^2).
\end{aligned}
$$

Write $S_N(m)=a$ for this recovery. The superscript denotes the sequence used to build a polynomial. [Jagels and Reichel](https://doi.org/10.1016/0377-0427(93)90299-Q) and [Kim and Reichel](https://doi.org/10.1007/s00211-009-0230-x) study conditioning of maps involved in the construction of Szegő polynomials. We ask an absolute, finite-difference question over an entire class of data. The recurrence and the classical orthogonality mechanism are background. No priority claim is made for the extension.

Assume independent caps $0<R_j<1$. Call $m$ admissible if it is valid and $|S_N(m)_j|\le R_j$ for $0\le j<N$. Given any tolerances $w_k\ge0$ with $w_0=0$, find the smallest constants $C_j$ for which every pair of admissible inputs satisfies

$$
|v_k-m_k|\le\varepsilon w_k\quad(0\le k\le N)
\quad\Longrightarrow\quad
|S_N(v)_j-S_N(m)_j|\le\varepsilon C_j.
$$

The constants must work for every $\varepsilon>0$. A second question asks whether joint criteria can cost less than combining the individual bounds. A third asks when these estimates remain bounded as $N$ increases.

## 2. Feasibility in both directions

In Lean, `Fit` records the normalized moment and the recurrence equations after clearing denominators. These equations can be used without any positivity hypothesis. The support, monic leading coefficient, reversal and constant term relations follow by induction. In particular $P_{j+1}^a(0)=a_j$.

The shift identity $[zp,zq]_m=[p,q]_m$, reversal, and the equation defining $a_j$ give

$$
[P_j^a,z^k]_m=0\quad(0\le k<j),\qquad
[Q_j^a,1]_m=[P_j^a,z^j]_m=D_j^a.
$$

In the induction the equation for $a_j$ deals with the constant test. At the other tests the shifted forward polynomial and the reverse polynomial each vanish by orthogonality. This gives the energy decomposition, for $p$ of degree at most $j$,

$$
[p,p]_m=[p-p_jP_j^a,p-p_jP_j^a]_m+p_j^2 D_j^a.
$$

The residual has degree at most $j-1$. Thus fitting parameters in $(-1,1)$ imply positive definiteness. Conversely positive definiteness makes the monic energy $D_j^a$ positive at every step, so the divisions are legitimate and the recovered parameters lie in $(-1,1)$. `decode_positive` and `inverse_prefix` formalize these conclusions for the recursive solver.

For prescribed parameters there is a unique normalized moment prefix fitting them. Indeed, in $[zP_j^a,1]_m$ the coefficient of the new moment $m_{j+1}$ is one. This triangular construction (`realize`, `unique_moments`) gives an actual admissible input for the positive corner $a=R$.

## 3. An exact two-input calculation

Let $a=S_N(m)$ and $b=S_N(v)$. Then for every $j<N$,

$$
\boxed{(a_j-b_j)D_j^b=[P_{j+1}^a,Q_j^b]_{v-m}.}
$$

To prove `contrast`, the pairing against $m$ vanishes since the second polynomial has degree at most $j$. Against $v$, subtract $P_{j+1}^b$ from the first argument. The monic terms cancel, and $Q_j^b$ annihilates $z,\ldots,z^j$. The remaining constant term is $a_j-b_j$, which pairs to the displayed left side.

The two recurrences give coefficientwise bounds $|P_{j,i}^a|\le P_{j,i}^R$, $|Q_{j,l}^b|\le Q_{j,l}^R$ by induction. Also $D_j^b\ge D_j^R>0$. Thus the following constants work globally, without tracing a segment inside the feasible set,

$$
C_j(w)=\frac{[P_{j+1}^R,Q_j^R]_w}{D_j^R}.
$$

The diagonal terms vanish since $w_0=0$. Dropping that normalization when taking absolute values would overestimate the answer.

## 4. The same admissible perturbation saturates every row

Choose the moment vector $m$ fitting $R$ and put $v(t)=m+tw$. All denominators at $t=0$ are positive. Induction gives a continuous recovered vector $b(t)$ at zero and a valid recurrence for sufficiently small $t$. Since the caps are strictly between zero and one, all entries of $b(t)$ remain in $(0,1)$ near zero. This proves validity by the energy argument. It remains essential to check the caps.

For $t>0$ small the two-input identity gives

$$
\frac{R_j-b_j(t)}{t}
=\frac{[P_{j+1}^R,Q_j^{b(t)}]_w}{D_j^{b(t)}}\ge0.
$$

Every coefficient on the right is nonnegative. This places the perturbed vector inside the original caps, including any orders with zero slope. By continuity the right side tends to $C_j(w)$. A finite intersection of neighborhoods works for all $j<N$. Consequently for every $l_j<C_j(w)$ and any $\delta>0$ there are two admissible inputs with $0<t<\delta$ and simultaneous signed differences greater than $t l_j$. This is `saturate`. The result gives sharp constants in the sense of a supremum over chords. It does not require any nonzero chord to realize the limiting value.

## 5. The exact matrix and a quadratic application

Let $e^{(k)}$ be the tolerance supported only on lag $k+1$, with value one there. Set $K_{jk}=C_j(e^{(k)})$ for $0\le j,k<N$. Expansion by lags gives

$$
C_j(w)=\sum_{k<N}K_{jk}w_{k+1}.
$$

This matrix is nonnegative and lower triangular. The only pair of indices at distance $j+1$ is $(j+1,0)$, so $K_{jj}=1/D_j^R$. For $j=0,1$ the explicit costs in `first_two` are

$$
C_0(w)=w_1,\qquad C_1(w)=\frac{w_2+2R_0(1+R_1)w_1}{1-R_0^2}.
$$

The mixed term in the second row illustrates why the diagonal alone underestimates propagated uncertainty.

There is a general transfer theorem. Let $F$ be a continuous coordinatewise nondecreasing function on nonnegative output vectors, homogeneous of degree $d$ for positive scaling, where $d$ is a natural number. Let $G$ be a function on lag error sequences homogeneous of the same degree. Then

$$
F(|S_N(m)-S_N(v)|)\le B G(|m-v|)
$$

for all admissible pairs if and only if $F(C(w))\le B G(w)$ for every nonnegative lag vector with zero at lag zero. The reverse implication follows by the global bound. For necessity, divide the chord inequalities at the positive corner by $t^d$ and take the right-hand limit. The precise continuity premise of `Output` tests convergence along paths on the first $N$ coordinates. For the uses here the functions extend continuously to all real vectors.

For example fix $p_j\ge0$. The least nonnegative $B$ for

$$
\left(\sum_{j<N}p_j |a_j-b_j|\right)^2
\le B\sum_{k=1}^N |m_k-v_k|^2
$$

is $\sum_{k<N}(\sum_{j<N}p_jK_{jk})^2$. Apply Cauchy–Schwarz to the transferred inequality. Equality in that linear problem uses the nonnegative direction $w_{k+1}=\sum_{j<N}p_jK_{jk}$. If this vector vanishes the best factor is zero. The proof is `exact_energy`.

### Two observed lags

Take $N=2$, $R_0=R_1=1/2$ and unit output weights. The positive corner corresponds to $m=(1,-1/2,-1/8)$ since the second monic polynomial is $z^2+3z/4+1/2$. In this case

$$
K=\begin{pmatrix}1&0\\2&4/3\end{pmatrix},
\qquad K^\top\binom{1}{1}=\binom{3}{4/3}.
$$

The best squared factor for the sum of the two absolute output errors is $9+16/9=97/9$. Perturbing the two nonconstant moments by $t(3,4/3)$ approaches it. To see the interaction directly, the second recovered coefficient is $(m_1^2-m_2)/(1-m_1^2)$. The first lag changes both the numerator and the denominator.

## 6. Uniform conditioning

Now use $w_0=0$, $w_k=1$ for $k\ge1$. Write $M_j=P_j^R(1)=Q_j^R(1)$, and let $G_j=M_jM_{j+1}/D_j^R$. Evaluation at one gives $M_{j+1}=(1+R_j)M_j$, so

$$
G_j=(1+R_j)\prod_{i<j}\frac{1+R_i}{1-R_i}.
$$

To quantify the loss from fixing $m_0$ exactly, expand by the index $l$ of the reverse polynomial,

$$
D_j^R C_j(w)=\sum_{l=0}^j Q_{j,l}^R(M_{j+1}-P_{j+1,l}^R).
$$

For every $j$ and $l$, $(1+R_0)P_{j+1,l}^R\le M_{j+1}$. The first step has coefficients $R_0,1$. At later steps use the previous inequality on the shifted forward and reversed polynomials, then add with multiplier $R_j$. Hence

$$
\frac{R_0}{1+R_0}G_j\le C_j(w)\le G_j.
$$

For $R_i=r$ this traps the best constant between $r((1+r)/(1-r))^j$ and $(1+r)((1+r)/(1-r))^j$. For varying caps there is an exact dichotomy.

* If the constants are bounded, so are $G_j$. The product dominates $1+\sum_{i<j}R_i$, which gives summability.
* If $\sum_i R_i<\infty$, convergence to zero and the strict finite caps give a common upper bound $u<1$. Each product factor is at most $\exp(2R_i/(1-u))$. The product is uniformly bounded.

Thus `all_orders` characterizes a single absolute perturbation constant valid for every finite size and every order within that size. It makes no assumption of an available infinite data vector.

## 7. Checks and scope

Before formalization, 500 deterministic random trials with lengths from one through nine compared the mixed identity and the global inequality on two generated moment prefixes. Additional one-sided perturbations at the positive corner tested the predicted slopes. Separately, the [reproduction script](../scripts/check.py) solves the normal equations by rational Gauss–Jordan elimination, checks the lag bounds on two other inputs and compares the corner formula with the differentiated equations in 224 cases. These are exploratory checks only. The [Lean proof map and replay instructions](../README.md) cover the exact positive-definiteness statements, admissibility of the chords and all sharpness claims. There is no floating-point or numerical oracle in the proofs. The data are normalized and real, both endpoints must obey the parameter caps and no assertion is made about roundoff in an implementation of the recursion.
