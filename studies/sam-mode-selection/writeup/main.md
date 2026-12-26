# How a smoothed SAM orbit chooses an eigenspace

## Question and answer

For the loss $\langle Hx,x\rangle/2$, take the perturbed gradient at $x+(c/h)Hx/R(x)$ where $R(x)=\sqrt{\mu^2+\|Hx\|^2}$. We ask for a classification of **every** initial pair under the following update, together with a way to predict the selected mode even if the leading eigenspace has dimension greater than one.

$$
(1+r_n)x_{n+2}=x_{n+1}-F(x_{n+1})+r_nx_n,\qquad
F(v)=hHv+\frac c{R(v)}H^2v.
$$

The parameters $h,c,\mu$ are strictly positive. The real self-adjoint $H$ satisfies $\langle Hv,v\rangle\ge m\|v\|^2$ and $\|Hv\|\le L\|v\|$ with $m,L>0$. All convergence statements below assume finite dimension. The sign and energy arguments work without that assumption. Take $r_n\ge0$ nonincreasing, allowing jumps, a zero tail or a positive limit. Expanding the right side shows that the effective step and momentum are tied to one another. In particular, one cannot change the momentum while keeping the effective step fixed and apply this theorem unchanged.

Define $g(s,\lambda)=h\lambda+c\lambda^2/s$. For $hL<2$ the phase-corrected sequence $y_n=(-1)^n x_n$ has a limit $u$. Either $u=0$ or $Hu=\lambda u$ for a single eigenvalue satisfying

$$
h\lambda<2<g(\mu,\lambda),\qquad
R(u)=S_\lambda=\frac{c\lambda^2}{2-h\lambda},\qquad
\|u\|^2=\frac{S_\lambda^2-\mu^2}{\lambda^2}.
$$

Every such eigenvalue and direction yields an exact orbit. When $L$ is attained, all initial pairs converge to zero if and only if $g(\mu,L)\le2$. For an attained $L$, the condition $hL<2$ itself is necessary and sufficient for all initial pairs to be bounded. These are different transitions.

Suppose $hL<2<g(\mu,L)$. We prove three selection rules.

1. If $r_n>0$ for every $n$ and the projections of $x_0,x_1$ onto the leading eigenspace are independent, the limit is a nonzero leading mode. The formal input is a nonzero two-by-two minor of inner products with two leading eigenvectors.
2. If $hL\ge1$, the limit is a nonzero leading mode exactly when at some time two consecutive **phase-corrected** projections onto a common leading vector are positive. This can certify selection after finitely many steps. The criterion provides no a priori deadline for finding a witness.
3. If the leading mode is missed in this window, each leading scalar component contracts every two steps by at least the factor bound $r_n/(1+r_n)$ in the sense of `suppressed` below. No lower bound on the schedule is needed here.

The two sufficient mechanisms are useful in different regimes. The first works all the way down to $hL>0$, including the range where a sign can be reversed by a small gain. The second applies to a simple eigenvalue, where every two-by-two minor vanishes.

## Why the whole sequence converges

### 1. A two-point energy

The new recursion is $(1+r_n)y_{n+2}=F(y_{n+1})-y_{n+1}+r_n y_n$. Write

$$
A(v)=\frac h2\langle Hv,v\rangle+cR(v),\quad
V(v)=\|v\|^2-A(v),\quad
E_t(u,v)=V(v)+\frac t2\|v-u\|^2 .
$$

For three consecutive phase points $u,v,w$ and $t=r_n$ the exact loss in energy at the same parameter is

$$
E_t(u,v)-E_t(v,w)=
 A(w)-A(v)-\langle F(v),w-v\rangle+\frac t2\|w-u\|^2.
$$

Cauchy–Schwarz on the augmented pair $(\mu,Hv),(\mu,Hw)$ gives the supporting-plane inequality for $R$. The proof in `Energy.lean` squares nonnegative scalars and uses the ordinary inner-product bound. Thus the first three terms on the right sum to at least $hm\|w-v\|^2/2$. Decreasing the parameter can only reduce the next energy. Suppose $\gamma=2-hL>0$. The estimate

$$
E_t(u,v)\ge \frac{\gamma}{4}\|v\|^2-c\mu-\frac{c^2L^2}{\gamma}
$$

follows by bounding $R(v)$ by $\mu+L\|v\|$ and completing the square. It gives bounded trajectories and uniformly bounded partial sums of squared increments, so the increments vanish.

### 2. What a limiting energy determines

Along any convergent subsequence, the two adjacent phase points approach the same limit. The schedule has a finite limit. Passing to the limit in the recursion and the energy gives $F(u)=2u$ and $V(u)=\inf_n E_{r_n}(y_n,y_{n+1})$.

To see why a nonzero $u$ is a pure mode, put $\lambda=\langle Hu,u\rangle/\|u\|^2$ and $d=Hu-\lambda u$. Then $d\perp u$, and testing the stationary equation against $d$ gives

$$
0=h\|d\|^2+\frac c{R(u)}\left(\langle Hd,d\rangle+\lambda\|d\|^2\right).
$$

All terms are nonnegative, so $d=0$. The remaining scalar equation is $g(R(u),\lambda)=2$. Testing against $u$ also yields

$$
2R(u)V(u)=-c\left(R(u)^2+\mu^2\right).
$$

This identity holds even at zero. The implied value of $V$ is strictly decreasing on $[\mu,\infty)$ as a function of $R$, including comparisons with the endpoint. Consequently all cluster points have the same scale, and compactness gives convergence of the scale sequence itself. If this scale exceeds $\mu$, strict increase of $g$ in the nonnegative eigenvalue forces the same eigenvalue and norm at every cluster point.

### 3. Excluding drift inside a sphere

Equal radii alone leave an entire sphere of possible limits. For any eigenvector $p$ of eigenvalue $\lambda$ set $d_n=\langle y_n,p\rangle$. The recurrence is

$$
(1+r_n)d_{n+2}=(b_n-1)d_{n+1}+r_nd_n,\qquad b_n=g(R(y_{n+1}),\lambda).
$$

For the eigenvalue of a nonzero limit point, $b_n\to2$. From any sufficiently late pair of nonnegative projections all later projections remain nonnegative. If $u,v$ were two distinct cluster points of equal norm, use $p=u-v$. The inner products with $u$ and $v$ have strictly opposite signs. Near $u$, vanishing increments supply a consecutive positive pair, which excludes further visits near $v$. This gives `unique_limit`, then `converge` and `asymptote`. The argument requires neither a spectral gap between distinct leading directions nor a convergence rate for the schedule.

## Selection, suppression and escape

### A barrier and a transported determinant

Suppose that $g(R(u),\lambda)>2$ for an eigenvalue $\lambda$. Then $\langle u,p\rangle=0$ for every eigenvector $p$ at $\lambda$. Eventually $b_n\ge2$, so the minimum of any two positive consecutive projections is a positive lower bound for all subsequent projections. This contradicts convergence to zero in that component.

For two probes $p,q$ of the same eigenvalue let $D_n$ be the determinant whose rows are the scalar projections of $y_n,y_{n+1}$ on the probes. The recurrence gives
$(1+r_n)D_{n+1}=-r_n D_n$.
With positive schedule a nonzero initial determinant survives at every finite time even if it tends to zero. At any late $n$, write the rows $(a,b),(e,f)$. The single eigenvector $D_n((f-b)p+(a-e)q)$ has projection $D_n^2$ on **both** phase points. Applying the barrier gives $g(R(u),\lambda)\le2$ (`rank_test`). At $\lambda=L$ in the oscillatory regime, zero and any lower eigenmode would have strictly greater gain. This proves `top`.

### Exact sign test

More generally `visible` asks for a strictly positive pair from which all subsequent gains stay above one. If the limiting gain exceeded two, strict positivity would persist until the barrier applied. Conversely a nonzero leading limit supplies the pair by taking the probe to be the limit itself. This proves `visible_iff`. When $hL\ge1$, positivity of $c/R$ guarantees the tail condition automatically, giving `certificate`.

If there is no witness, then $d_{n+1}d_{n+2}\le0$ once the gain is persistently above one. Otherwise one of the two orientations of $p$ gives a witness. Multiply the recurrence by $d_{n+2}$ and use this sign to obtain

$$
|d_{n+2}|\le\frac{r_n}{1+r_n}|d_n|.
$$

This is `suppressed`. The proof treats an exact zero separately. Since $r_n\le r_0$, both parities obey a geometric bound. Here failure to excite the top space includes trajectories supported on a smaller invariant subspace.

### What happens at the two boundaries

If $g(\mu,L)=2$, a nonzero stationary mode would require strictly larger gain at $\mu$ than at its own scale. This excludes even the equality case. Above this threshold, for each admissible eigenvalue and unit direction $p$, set $u=\sqrt{S_\lambda^2-\mu^2}\,p/\lambda$. Then $F(u)=2u$ and $x_n=(-1)^n u$ solves the raw equation for every schedule (`make_mode`, `exact_cycle`).

If $hL\ge2$, take $x_0=p,x_1=-p$ for a unit leading eigenvector. The phase stays on its ray. At amplitude $a\ge1$, $R(ap)\le(\mu+L)a$, so the nonlinear contribution to the scalar numerator is at least $cL^2/(\mu+L)$. Set

$$
\delta=\frac{cL^2}{(\mu+L)(1+2r_0)}.
$$

The next numerator is at least the current amplitude plus $r_n$ times the preceding amplitude plus $(1+2r_n)\delta$. Induction gives $\|x_{n+1}\|\ge1+n\delta$. The argument covers exact equality, where the linear part alone does not give exponential growth. The equivalence `bounded_iff` holds even without finite dimension given an attained $L$.

## Checks, scope and related work

* `raw_formula` checks the perturbed-gradient convention. The orbit constructor supplies a run for every initial pair. For $H=I,h=\mu=1,c=2$, `example_unit` starts with a unit vector and its negative, proving a limit with squared norm three for every allowed schedule. The zero initial pair also stays zero.
* The independent script checks 72 trajectories with random initial pairs under three schedules and three additional boundary trajectories. The spectra include a repeated top mode. Numerical tests use tolerances and are outside the proof chain.
* Divisions in the amplitude formula use $2-h\lambda>0$. Every scale denominator is strictly positive. The coercivity offset is used only for $\gamma>0$. The lower barrier for escape uses a real subtraction after conversion of the natural index.
* [Bartlett, Long and Bousquet, JMLR 24(316), 2023, Theorems 1–3 and Section 4.3](https://jmlr.org/papers/volume24/23-043/23-043.pdf#page=3) study ordinary quadratic SAM, including leading-direction oscillations, a potential and quantitative behavior under initialization conditions. Their conclusions motivate this question. Here $\mu>0$ is essential. The proofs do not establish their rates or take a singular limit at $\mu=0$.
* [Ochs, Chen, Brox and Pock, iPiano, Theorems 3.7 and 4.9](https://arxiv.org/pdf/1404.4805#page=16) and [Ochs on variable metric iPiano](https://arxiv.org/abs/1602.07283) supply related principles for inertial convergence. The problem here also asks for exact stability boundaries, exclusion of lower modes by initial rank, and a signed basin criterion. The direct proof makes no claim that general descent theory cannot yield convergence.
* Priority of this combination of results is unverified. The work neither establishes a probability-one claim for random starts nor treats stochastic gradients, positive momentum, nonquadratic objectives or semidefinite Hessians.
