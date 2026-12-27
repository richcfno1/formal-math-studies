# Hidden dissipation with a prescribed stationary response

## 1. The inverse experiment

A continuous-time Markov network has two terminals $L,H$, an edge between them, and paths $L-i-H$ with distinct internal vertices indexed by a nonempty finite set $I$. No other edges are present. The experiment scales both rates on the terminal edge by $t\ge0$ and records the stationary probabilities at **all** vertices. At zero the edge disappears. The problem is to characterize all stationary dissipation curves compatible with the same recorded occupations and known driven rates.

The single-edge parameter in [Owen, Gingrich and Horowitz (2020), §IV, (10), p. 3](https://jaowen.github.io/papers/universal_thermo_bounds_2020.pdf#page=3) scales both directions together. Their (16) bounds the sensitivity of a stationary probability. Our inverse question prescribes the whole curve in the class below. We do not attribute that question to the source.

Fix $0<l<h$, $k>0$, positive masses $p_L,p_H,p_i$ and fractions $0<f_i<1$. The masses need not sum to one. Write

$$
 a=1+tl,\qquad b=1+th,\qquad m_i=(1-f_i)a+f_i b,\qquad
 Z(t)=p_La+p_Hb+\sum_i p_i m_i .
$$

We require the stationary law to be $(p_La,p_Hb,(p_i m_i)_i)/Z(t)$. Its density relative to $p$ is `density`. The prescribed rates on the terminal edge are $tkh/p_L$ from low to high and $tkl/p_H$ from high to low. The drive current multiplied by $Z$ is

$$
 J(t)=tk(ah-bl)=k(b-a).
$$

For each path the rate variables are in bijection with a positive quadruple. In the notation of `Channel`, use

| Direction | Rate | Stationary flux multiplied by $Z$ |
| --- | --- | --- |
| $L\to i$ | $A_i/p_L$ | $aA_i$ |
| $H\to i$ | $B_i/p_H$ | $bB_i$ |
| $i\to L$ | $C_i/p_i$ | $m_i C_i$ |
| $i\to H$ | $D_i/p_i$ | $m_i D_i$ |

All four numbers in each quadruple are independent of $t$. The positive denominators in this table make the change of variables invertible. Lean works directly with the quadruples. Conservation at internal vertices and at $L$ requires

$$
 j_i=m_i C_i-aA_i=bB_i-m_i D_i,\qquad
 \sum_i j_i=J(t). \tag{1}
$$

Conservation at $H$ then follows by summing. The predicate `Balanced` is exactly (1). `Fits` includes positivity and checks (1) on the entire nonnegative ray. `Conserved` allows a generic density in place of $(a,b,m)$.

## 2. Two observations identify the feasible rate family

Substituting $t=0,1$ in the internal equations gives

$$
 A_i=(1-f_i)(C_i+D_i),\qquad B_i=f_i(C_i+D_i).
$$

Put $P_i=f_i C_i/k$ and $Q_i=(1-f_i)D_i/k$. Substitution into the terminal balance gives

$$
 j_i=k(b P_i-a Q_i),\quad b\sum_i P_i-a\sum_i Q_i=b-a .
$$

The two values of $t$ give $\sum P_i=\sum Q_i=1$, since $l\ne h$. Conversely any positive probability vectors $P,Q$ give all four flux parameters by these formulas and

$$
 C_i=\frac{kP_i}{f_i},\qquad D_i=\frac{kQ_i}{1-f_i}.
$$

The resulting currents satisfy (1) for every $t$. This proves the bijection and the two-test principle (`parametrization`, `build_injective` and `two_tests`). In particular, the free parameters affect branch currents even though the measured occupations and the total driven current cannot change.

For uniqueness, let a competing density have terminal components $a',b'$ and interior components $m'_i$. Substituting the parametrization into the conservation equations gives $m'_i=(1-f_i)a'+f_i b'$ and $b'a=a'b$. Positivity of $a$ makes this density proportional to the prescribed profile. Normalization by the positive total mass fixes the scalar. This argument is checked by `elimination` and `stationary_unique`.

## 3. Entropy production separates into two divergences

Use natural logarithms. An undirected edge with opposite fluxes $x,y>0$ contributes $(x-y)\log(x/y)$ in units with the entropy constant set to one. A missing edge contributes zero. In the code `ep` evaluates to zero on $(0,0)$, and `drive_account` deals separately with the absent driven edge at $t=0$. No other flux can vanish. Scaling both arguments by $1/Z$ scales the cost by $1/Z$ (`ep_scale`). Accordingly `cost` denotes $Z(t)\sigma(t)$, and `production` is the physical stationary entropy production $\sigma(t)$.

The two edges of path $i$ have the same signed current toward $L$. Their log ratios add to

$$
 \log\frac{m_iC_i}{aA_i}+\log\frac{bB_i}{m_iD_i}
 =\log\frac ba+\log\frac{B_i C_i}{A_i D_i}
 =\log\frac ba+\log\frac{P_i}{Q_i}.
$$

The driven edge contributes $J(t)[\log(h/l)-\log(b/a)]$. Summing and using (1) cancels the $\log(b/a)$ terms. Thus `production_identity` gives

$$
 Z(t)\sigma(t)=J(t)\log(h/l)
      + k[bD(P\Vert Q)+aD(Q\Vert P)],\quad
 D(P\Vert Q)=\sum_i P_i\log(P_i/Q_i). \tag{2}
$$

The force $\log(h/l)$ is the effective affinity computed from the stationary law with the driven edge removed, as in [Polettini and Esposito (2017), preprint (11)](https://arxiv.org/pdf/1703.05715#page=3). The additional terms in (2) specify what can vary at fixed response in this topology.

Both divergences vanish exactly when $P=Q$. This is equivalent to $A_i=C_i$ and $B_i=D_i$ for every path, so equality at any drive means detailed balance of the background at zero. It does not require detailed balance of the driven system at a positive drive.

There is also a quantitative test. Write $d(x,y)=x\log(x/y)-x+y$. The inequality $\log r\le r-1$ gives $d\ge0$ with equality just at $x=y$. The exact identity

$$
 d(x,y)=(\sqrt x-\sqrt y)^2+2\sqrt x\,d(\sqrt x,\sqrt y)
$$

shows that the excess in (2) is at least $k(a+b)\sum_i(\sqrt{P_i}-\sqrt{Q_i})^2$. This version uses no factor $1/2$ in the sum of squared root differences. See `root_remainder` and `reversible_stability`.

## 4. Exact synthesis on two paths

The unrestricted range of the two ordered information divergences is classical. [Harremoës and Vajda, §IV.D, p. 6](https://arxiv.org/pdf/1007.0097#page=6) derive the positive quadrant together with the origin by convexity and unbounded separation. For network synthesis the number of paths is fixed in advance. The following direct positive binary realization avoids enlarging the alphabet.

Prescribe $A,B>0$, put $T=A+B$ and $H(z)=T/(\exp z-1)$ on $z>0$. Seek $0<p<q<1$ with first log ratio $x=\log(q/p)$ and second log ratio $y=\log((1-p)/(1-q))$. The target equations reduce to

$$
 p=\frac{y-A}{x+y},\qquad q=\frac{y+B}{x+y},\qquad
 y=A+H(x),\qquad x=B+H(y).
$$

The map $x\mapsto B+H(A+H(x))$ is continuous and maps $[B,B+H(A)]$ into itself because $H$ is positive and decreasing. The intermediate value theorem supplies a fixed point. Then $y>A$ and $x>B$, so both probabilities are strictly interior and $q-p=T/(x+y)>0$. Substitution checks the log ratios and gives the binary divergences $A,B$ in the desired order. The proof in `BinaryShift` and `Binary` is existential, without any numerical root approximation.

For any fixed number of paths $n\ge2$, place $p,q$ at one coordinate and split the complementary probabilities uniformly over the other $n-1$ coordinates of each vector. This preserves both divergences. Identical vectors realize the origin. A single path forces both vectors to be the same.

## 5. The attainable cone and data test

After subtracting the first term in (2), the remaining numerator is $U+tV$ with

$$
 U=k(A+B),\qquad V=k(hA+lB),\qquad
 A=D(P\Vert Q),\quad B=D(Q\Vert P).
$$

For nonidentical vectors both divergences are positive. Conversely, for $U>0$ and $lU<V<hU$ set

$$
 A=\frac{V-lU}{k(h-l)},\qquad B=\frac{hU-V}{k(h-l)}.
$$

The binary construction realizes these two numbers with the prescribed masses, fractions, capacity and terminal ratios unchanged. Hence the **entire curve** is attainable exactly for the open cone above and its vertex $(0,0)$. Neither nonzero boundary ray is attainable. At any one drive the minimum is achieved, and there is no finite upper bound without an additional restriction. The case $n=1$ is distinguished in `one_path`.

For two proposed measurements $r_0,r_1$ at $0,1$, set

$$
 U=r_0 Z(0),\qquad V=r_1 Z(1)-J(1)\log(h/l)-U .
$$

Checking membership in this cone with its vertex is necessary and sufficient for a common network when $n\ge2$ (`two_readings`). Any two networks agreeing at these two drives agree at every drive (`observational_equivalence`). This identifies the dissipation curve even when the underlying rates are not identified.

As a concrete four-state instance, take all reference masses $1/4$, both fractions $1/2$, $l=1/2$, $h=3/2$, $k=1$. Then $Z=1+t$ and $J=t$. The statement `four_states` constructs a realization for every

$$
 \sigma(t)=\frac{t\log 3+U+tV}{1+t},\qquad U>0,\quad U/2<V<3U/2 .
$$

## 6. A sharp upper envelope under bounded contrast

Impose $R>1$ and the pathwise constraint

$$
 R^{-1}\le\frac{B_i C_i}{A_i D_i}=\frac{P_i}{Q_i}\le R .
$$

The divergence bound used here is the KL specialization of the sharp range under likelihood-ratio bounds in [Binette, Corollary 2](https://arxiv.org/pdf/1805.05135#page=1). To track equality at each path, `chord_gap` proves a local remainder formula. For $x=P_i,y=Q_i$, set

$$
 C_R(x,y)=\frac{(R^2+1)x-2Ry}{R^2-1}\log R.
$$

Direct expansion gives

$$
 C_R(x,y)-x\log(x/y)=
 \frac{(Rx-y)d(Ry,x)+R(Ry-x)d(y/R,x)}{y(R^2-1)}.
$$

Each term is nonnegative, and the sum vanishes exactly when $x=Ry$ or $y=Rx$. Summing over $i$ yields $D(P\Vert Q)\le c_R=(R-1)\log R/(R+1)$. Swapping the vectors gives the same equality condition. Since both weights in (2) are positive, the simultaneous bound is

$$
 Z(t)\sigma(t)\le J(t)\log(h/l)+k(a+b)c_R.
$$

Equality at any one drive is equivalent to every path ratio being an endpoint. For sharpness assign $P_1=R/(R+1)$ and $Q_1=1/(R+1)$, splitting each remaining total uniformly over the other paths. This one network works at every drive. The reversible choice $P=Q$ attains the opposite envelope and also obeys the constraint. See `capped_envelope` and `simultaneous_extrema`.

## 7. Audit scope

The algebraic starting point is the finite conservation law with the stated flux parametrization. The continuous-time interpretation uses the standard stationary balance and edge dissipation formulas. No trajectory measure is constructed. The Lean statements include all positive-rate conditions, the normalization argument, the exact realization theorem and both extremal constructions. Finite exploratory checks compared individual currents and the direct entropy sum with (2) in 5,000 examples with one through ten branches. Those calculations are outside the trust chain.

The [module guide](../README.md) and [audit output](../verification/audit.txt) expose the formal scope. The reference search recorded in [metadata](../metadata.json) does not establish priority for the fixed-response classification.
