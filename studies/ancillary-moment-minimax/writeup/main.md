# What does knowing the sample-size law buy?

## 1. Two distinct minimax experiments

Draw a sample size $N$ from a law $\mu$ on a finite menu of positive integers. The distribution of $N$ is ancillary, meaning that it is independent of the parameter. Given $N=n$, the observed count $K$ has law $\mathrm{Bin}(n,(1+x)/2)$ for $-1\le x\le1$. An estimator $d$ assigns a real number $d_n(k)$ to every observation. Write

$$
r_n(d_n,x)=\mathbb E_x[(d_n(K)-x)^2\mid N=n],\qquad
r_\mu(d,x)=\sum_n\mu_n r_n(d_n,x).
$$

For a known ambiguity set $\mathcal U$ compare

$$
R_{\rm told}=\sup_{\mu\in\mathcal U}\inf_d\sup_x r_\mu(d,x),
\qquad
R_{\rm common}=\inf_d\sup_{\mu\in\mathcal U}\sup_x r_\mu(d,x).
$$

Both analysts see the realized $N$ and $K$. Only the first may choose the rule after learning $\mu$. The second knows the constraints defining $\mathcal U$. The distinction is an exchange of quantifiers. `Disclosed` asks whether each admissible law admits a rule at a given risk bound. `Achieves` asks for a single rule meeting the bound across all laws. `Optimal` combines achievability and a matching lower bound. The signed coordinate $x$ simplifies the proof. For a success probability use $(d_n(K)+1)/2$ and divide every risk by four.

The main case prescribes the first two moments of $N$. Assume that the menu contains $1,2,3$, and that there is a strictly positive probability vector $p=(p_1,p_2,p_3)$ on these three sizes matching the moments. If the known moments are $m_1,m_2$, this vector is uniquely determined by

$$
p_1=(m_2-5m_1+6)/2,\qquad p_2=-m_2+4m_1-3,\qquad
p_3=(m_2-3m_1+2)/2 .
$$

This restricts the moment pair to the interior of a specific triangle. We allow all distributions on the given menu matching these moments, including those assigning mass zero to some sizes.

**The result.** Let $a>0$ be the unique solution of

$$
\sum_{i=1}^3 p_i \frac{a^2-i}{(i+a)^2}=0,\qquad
R=\sum_{i=1}^3 p_i \frac{i}{(i+a)^2}.
\tag{1}
$$

Then $R_{\rm told}=R$. A common minimax estimator exists. Its risk equals $R$ exactly when every extra size is at most five, or the largest size is six and $a\le1+\tau$. Here $\tau$ is the unique root in $[0,1]$ of the polynomial in Section 7. In all other cases the common risk is strictly greater. Gaps in the menu are allowed. `dichotomy` is the bundled Lean statement.

The question builds on the squared-error setting of [He, Section 2](https://doi.org/10.1080/01621459.1990.10474946), whose abstract describes the failure of fixed-size minimax estimation when size is ancillary. [Kempthorne, slide 14](https://ocw.mit.edu/courses/18-655-mathematical-statistics-spring-2016/c5b1856817a8361fc7189c13bc36dbb7_MIT18_655S16_LecNote12.pdf#page=14) gives the fixed-size binomial equalizer. [Amrhein](https://doi.org/10.1080/01621459.1995.10476614) studies hypergeometric estimation with random sample size. [Jokiel-Rokita, Theorem 2](https://geodesic.mathdoc.fr/articles/10.4064/am29-2-1/) studies prediction with an unknown ancillary law, allowing a point mass at size zero. Our questions concern estimation with positive sizes and fixed moments. We treat shrinkage and equalization as prior techniques. The signed extension criterion, pointwise rigidity argument and moment threshold below are the focus of this study. The literature search could not rule out independent prior work.

## 2. Why nonlinear decisions cannot evade a quadratic envelope

Fix $n>0$. Write $S=2K-n$ and

$$
C(P,Q;x)=P(1-x^2)+Qx^2.
$$

The rule $uS$ has risk $C(nu^2,(1-nu)^2;x)$. In particular $d^a_n=S/(n+a)$, for $a>0$, has coefficients

$$
U_n(a)=\frac{n}{(n+a)^2},\qquad V_n(a)=\frac{a^2}{(n+a)^2},
\qquad aU_n(a)+V_n(a)=\frac{a}{n+a}.
\tag{2}
$$

These identities follow by conditioning on one sign at a time. The Lean definition `mean n x k f` recursively averages $f$ after $n$ further trials, starting at success count $k$. This representation makes nonnegativity, strict positivity inside the parameter interval and endpoint observations explicit. Only the values at $0,\ldots,n$ of a rule affect its risk.

**Envelope theorem.** There exists a rule $d$ with $r_n(d,x)\le C(P,Q;x)$ throughout $[-1,1]$ exactly when

$$
P\ge0,\qquad Q\ge0,\qquad \sqrt{nP}+\sqrt Q\ge1.
\tag{3}
$$

When feasible, a rule proportional to $S$ suffices. The difficult direction is necessity for arbitrary rules. It follows from the family of supporting inequalities

$$
aP+Q\ge\frac a{n+a}\quad(a>0).
\tag{4}
$$

One could motivate these lines by symmetric Beta priors. Our proof uses a score identity and a maximum principle, which also give the equality cases for mixtures.

### 2.1. A differential comparison

Put $\mathcal D_a f(x)=(1-x^2)f'(x)-ax f(x)$. For every differentiable $f$ with $\mathcal D_a f\le0$ on $[-1,1]$, there is an interior point at which $\mathcal D_a f=0$.

Indeed, the left endpoint implies $f(-1)\le0$. If $f(0)\ge0$, take a maximum on $[-1,0]$ with a maximizing point $y>-1$. Such a point exists since $f(0)\ge f(-1)$. There $f(y)\ge0$ and $f'(y)\ge0$ by comparison with points to the left. Hence $\mathcal D_a f(y)\ge0$. If $f(0)\le0$, apply this argument to $-f(-x)$. The Lean proof in `principle` includes the one-sided maximum at zero.

For an arbitrary function $h(K)$, differentiating the recursion for expectations yields

$$
(1-x^2)\frac{d}{dx}\mathbb E_x h(K)=\mathbb E_x[(S-nx)h(K)].
$$

This identity also holds at both endpoints, since the recursion extends polynomially beyond the parameter interval. With $h=d-d_n^a$, set $f(x)=2\mathbb E_x h/(n+a)$ and $g(x)=\mathbb E_x h^2$. Expanding the square now gives

$$
r_n(d,x)=C(U_n(a),V_n(a);x)+g(x)+\mathcal D_a f(x).
\tag{5}
$$

If $h$ is nonzero at any attainable count then $g(x)>0$ at every interior parameter.

Suppose more generally that $C(A,B;x)+g(x)+\mathcal D_a f(x)\le C(P,Q;x)$ and $g\ge0$. The difference between the two quadratic terms equals

$$
\frac{aA+B-aP-Q}{1+a}+
\mathcal D_a\left(\frac{A-P-B+Q}{1+a}x\right).
$$

If the constant is nonnegative, the operator applied to the sum of $f$ and the displayed linear function is nonpositive throughout. At the interior point given by the maximum principle, both the constant and $g$ must vanish. Consequently $aA+B\le aP+Q$, and equality forces $g$ to vanish at an interior point. Applying this to (5) proves (4). Applying it to a positive mixture of (5) forces all active decisions to agree with $d_n^a$ at equality.

### 2.2. Sufficiency and construction

Nonnegativity of $P,Q$ follows by testing $x=0,1$. If $Q\ge1$, the zero rule works. For $0<b=\sqrt Q<1$, taking $a=nb/(1-b)$ in (4) gives $(1-b)^2\le nP$. At $b=0$, (4) requires $nP\ge1$. Otherwise the explicit choice $a=(1-nP)/(P+1)>0$ contradicts (4). This proves (3) and supplies the slope $u=(1-\min(1,\sqrt Q))/n$. Alternatively, the full set of valid slopes is cut out by $nu^2\le P$ and $(1-nu)^2\le Q$. The proofs are in `Envelope`.

## 3. Calibrating an anchor law

Take any finite set of anchor labels $i$ with positive integer sizes $n_i$ and a strictly positive law $p$. There is a unique $a>0$ making

$$
\sum_i p_i U_{n_i}(a)=\sum_i p_i V_{n_i}(a)=R.
\tag{6}
$$

Each difference $V_n-U_n$ is strictly increasing for $a\ge0$. Their mixture is negative at zero and positive at $1+\sum_i n_i$. Continuity gives existence, even if some weights vanish. The estimator $d^a$ has risk constantly $R$. If any estimator has risk bounded by $L$, apply the comparison from Section 2 to the mixture, with $A=B=R$ and $P=Q=L$. This gives $R\le L$. At equality every anchor decision is forced, including at counts zero and $n_i$. See `calibration`, `equalizer` and `anchor_comparison`.

## 4. Extending across an unknown law

Introduce extra labels $j$ with sizes $m_j>0$. Each has signed coordinates $A_{ji}$ summing to one across the anchor labels. For every vector $u$ of extra masses, the residual anchor masses are

$$
q_i=p_i-\sum_j u_j A_{ji}.
$$

The ambiguity set consists of all $u\ge0$ such that $q\ge0$. These are probability laws by the row-sum condition. For arbitrary costs $X_i,Y_j$ the expectation is

$$
\sum_i q_i X_i+\sum_j u_jY_j
=\sum_i p_i X_i+\sum_j u_j\left(Y_j-\sum_i A_{ji}X_i\right).
\tag{7}
$$

In particular the expectation never exceeds the anchor value exactly when $Y_j\le\sum_i A_{ji}X_i$ at every extra label. Necessity uses a sufficiently small move along just one coordinate. Strict positivity of every $p_i$ permits that move even for signed rows.

This finite model treats the label as observed. For an ordinary menu of distinct sizes the label is the size. In the two-moment theorem duplicate extra sizes give identical rows, so the same interpolated slope can be used on all copies. No claim about hidden labels is needed.

**Extension theorem.** Define

$$
P_j=\sum_i A_{ji} U_{n_i}(a),\qquad Q_j=\sum_i A_{ji} V_{n_i}(a).
$$

A single rule achieves the anchor risk $R$ over the whole ambiguity set if and only if (3) holds at every $(m_j,P_j,Q_j)$. Every such rule equals $d^a$ on the anchors and satisfies $r_{m_j}(d_j,x)\le C(P_j,Q_j;x)$ pointwise at each extra label. Conversely every rule obeying those conditions works.

Indeed $u=0$ forces the anchor decisions by Section 3. Then for every $x$ the first term on the right in (7) is $R$. The second term gives exactly the pointwise inequalities, and Section 2 decides which envelopes are attainable. See `controls_iff` and `finite_test`. In particular negative interpolation coefficients must be handled before taking the square roots. Checking the signs alone is insufficient.

The common minimax value is attained. Clip each decision to $[-1,1]$, which can only reduce squared error there. The clipped rules and bounds $L\in[0,1]$ form a compact product. The zero estimator at bound one shows feasibility, and each risk inequality defines a closed set because only finitely many evaluations enter. Minimize the first coordinate over their intersection. This is `optimum_exists`. Failure of an envelope therefore implies a strictly positive gap above $R$, even when nonlinear decisions are allowed.

For nonnegative rows satisfying $\sum_i A_{ji}n_i\le m_j$, the criterion always succeeds. The tangent inequality for the convex decreasing function $n\mapsto z/(n+z)$ and (4) give every needed lower bound $zP_j+Q_j\ge z/(m_j+z)$. This includes an ambiguity set specified just by the mean on a bounded size menu, using the smallest and largest sizes as the two anchors and an interior mean. `positive_menu` formalizes the general sufficient condition.

## 5. A disclosed law only requires weaker interpolation

Suppose for every $j$ and $z>0$ that

$$
\frac z{m_j+z}\le\sum_i A_{ji}\frac z{n_i+z}.
\tag{8}
$$

This condition suffices for $R_{\rm told}=R$. For a given law choose its own balanced concentration $z$ and let its equalizer risk be $T$. By (2), averaging $z/(n+z)$ for this law gives $(1+z)T$. Equation (7) and (8) bound this by the anchor average. That average is at most $(1+z)R$ by applying (4) to the anchor estimator $d^a$. Thus $T\le R$. The anchor law itself witnesses the reverse bound. The argument allows zero residual masses.

In the two-moment setting the coordinates for an extra size $m$ are

$$
\ell(m)=\left(\frac{(m-2)(m-3)}2,\ -(m-1)(m-3),\
                      \frac{(m-1)(m-2)}2\right).
$$

They reproduce $1,m,m^2$. Invertibility at the three anchor sizes proves that the residual law condition describes exactly the fixed moments after imposing nonnegativity. This is checked in `moments_iff`. The right side of (8) minus the left side factors as

$$
\frac{z(m-1)(m-2)(m-3)}{(1+z)(2+z)(3+z)(m+z)}.
$$

It is positive for every $m\ge4$. Disclosure therefore always achieves the three-anchor risk. The common estimator problem is more restrictive.

## 6. A forced departure from the calibrated estimator

Write $t=a-1$, which lies in $(0,1)$ by testing the balance equation at one and two. Let $P_m,Q_m$ be the interpolated envelope at size $m$, and put

$$
D=((t+2)(t+3)(t+4))^2,\qquad U=DP_m,\qquad V=DQ_m.
$$

These scaled coefficients are the polynomials `first m t` and `second m t`. The deficit in the center coefficient has the factorization

$$
mD-U(m+t+1)^2=(m-1)(m-2)(m-3)
\left[(2+18t+12t^2+2t^3)m+(26+18t+3t^2)(1+t)^2\right].
$$

Thus for every $m\ge4$, $P_m<U_m(a)$. Any rule attaining the undisclosed lower bound has to improve *strictly* on the calibrated shrinkage at $x=0$ at every extra size. A single concentration used at all sample sizes cannot do this, since on the anchors the prescribed decisions already fix the concentration. See `forced_improvement`.

## 7. Deciding the last feasible size

When $V>0$ and $B=D-mU-V>0$, the supporting inequality (4), after clearing denominators, reads

$$
Uz^2-Bz+mV\ge0\quad\text{for every }z>0 .
$$

Under these signs, feasibility is equivalent to $\Delta_m=4mUV-B^2\ge0$. Necessity follows by taking $z=2mV/B$, even without assuming $U>0$. Sufficiency follows by completing the square, since the discriminant condition then forces $U>0$.

For $m=4,5,6$ the signs of $V,B$ follow from polynomial expansions with positive coefficients. At four and five the same holds for $\Delta_m$. At six we obtain

$$
\Delta_6=1440 F(t),\qquad
F(t)=86-268t-1438t^2-1484t^3-502t^4
      +38t^5+63t^6+14t^7+t^8 .
$$

For $0\le x<y\le1$ and $k\ge2$ the elementary bound $y^k-x^k\le k(y^2-x^2)$ follows by induction. The four positive high-degree terms together increase by at most $674(y^2-x^2)$. The negative quadratic alone dominates this, so $F$ decreases strictly. Its endpoint values have opposite signs. Exact rational evaluation isolates the root $\tau$ between $1598/10000$ and $1599/10000$. Hence size six succeeds precisely when $a\le1+\tau$. One can test this even without solving (1) by evaluating its left side at $1+\tau$ and checking for a nonnegative value. Since the weights depend linearly on the supplied moments, the size-six boundary is a line in moment coordinates. See `test_tuning`.

At $m=7+y$ with $y\ge0$, the numerator $U$ is

$$
\begin{aligned}
&-12-228t-101t^2+14t^3+7t^4\\
&\quad +y(-38-174t-101t^2-12t^3+t^4)\\
&\quad -y^2(2+18t+12t^2+2t^3).
\end{aligned}
$$

This is negative throughout $0\le t\le1$. A nonnegative risk cannot fit its center cap. Together the polynomial identities in `Cutoff` and the root argument in `Phase` establish the full classification, with no assumption that the sample-size menu is consecutive.

## 8. Exact witnesses and independent tests

Both examples use all sizes from one through six.

* For $p=(9225,484,5887)/15596$, the concentration is $8/7$ and both risks are $3136/15596$. Here $1/7<\tau$.
* For $p=(648,1183,289)/2120$, the concentration is $5/4$. Disclosure achieves $10/53$ and a common rule has strictly larger minimax risk. The size-six caps are both positive, with $P_6=7712/1318707$ and $Q_6=656675/1318707$. The particular supporting line $12P_6+Q_6\ge12/18$ fails. Thus the strict gap is a decision-theoretic obstruction even though the interpolated envelope itself is everywhere nonnegative.

The [Python checks](../scripts/crosscheck.py) use rational arithmetic and the binomial probability formula. With the second moment pair and the size menu truncated at five, they check a common rule against 243 extreme-law and parameter combinations. They separately test the positive-cap obstruction at six and 4,144 successive-size comparisons. These finite tests have no role in the proof.

The development establishes equality versus strict inequality, without computing the larger minimax value in the gap region. It excludes zero sample sizes and parameter-dependent stopping rules. The two-moment classification uses the positive three-anchor hypothesis throughout. The general signed extension criterion also applies to other choices of anchors, provided their law has full support and the residual-mass description of the ambiguity set is valid.
