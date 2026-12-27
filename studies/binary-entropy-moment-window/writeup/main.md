# Posterior moment windows and the cost of a third signal

## Statistical model and scope

Let $X$ be a finite random variable on $[-a,b]$, with $a,b>0$, $E X=0$ and $E X^2=v$ strictly between $0$ and $ab$. Write $D=ab-v$. For fixed $m,r$ with $r\ne0$ and $0\le m+rx\le1$ throughout the window, put

$$
f(x)=h(m+rx),\qquad h(p)=-p\log p-(1-p)\log(1-p),\qquad \kappa=4r^4/3.
$$

Logs are natural, with $0\log 0=0$. We study $E f(X)$ and the number of labels needed to realize each value.

When $a+b=1$, the posterior of a bit can be $P=a+X$. To see this, let signal $i$ have weight $w_i$ and value $x_i$. Give the pairs $(i,1)$ and $(i,0)$ probabilities $w_i(a+x_i)$ and $w_i(b-x_i)$. The bit has the required prior. Conditioning on $i$ gives the specified posterior whenever $w_i>0$. The converse follows by averaging the posterior. Independent flipping with probability $e$ gives $m=e+(1-2e)a$ and $r=1-2e$. Conditional entropy is exactly our expectation, and the original bit has mean square estimation error $ab-v$. This interpretation is separate from the Lean model, which starts with finite weighted laws.

## Three moments specified

Use the coordinate $z=E X^3/v$. It ranges over exactly

$$
[L,R]=[v/a-a,\ b-v/b].
$$

For necessity, expand the expectations of $(X+a)(X-v/a)^2$ and $(b-X)(X+v/b)^2$. For sufficiency let $p<0<q$ solve $x^2-zx-v=0$. Both belong to the window exactly on this band. The law $G_z$ with weights $q/(q-p),-p/(q-p)$ on $p,q$ has the desired three moments.

A second law $B_z$ uses $-a,t,b$ where

$$
t=(b-a-z)v/D,\qquad -v/b\le t\le v/a.
$$

Its weights in order are

$$
\frac{v+bt}{(a+t)(a+b)},\qquad
\frac{D}{(a+t)(b-t)},\qquad
\frac{v-at}{(a+b)(b-t)}.
$$

The denominators are positive even at the band edges. Write $U(z)=E_{G_z} f$, $V(z)=E_{B_z} f$. Every law at this skew satisfies

$$
\begin{aligned}
U(z)-E f(X)&\ge \kappa E(X^2-zX-v)^2,\\
E f(X)-V(z)&\ge \kappa E[(X+a)(b-X)(X-t)^2].
\end{aligned}
$$

In particular equality with either **endpoint value** is equivalent to support on its indicated nodes, ignoring zero weights. The interval has positive width at every interior skew and collapses at the edges. These support configurations are consistent with the classical theory of principal representations, for example [Dette and Schorning, Lemma 2.1](https://arxiv.org/pdf/1306.4872). The Lean proof obtains the quantitative forms directly.

**Every value in $[V(z),U(z)]$ needs at most three labels.** Mixing the endpoint laws would use up to five labels. Instead, replace $b$ by $s\in[q,b]$ in $B_z$ while keeping $a,v,z$ fixed. For $z>L$ the new slack stays positive and $z$ remains feasible. At $s=q$ the new middle node is $p$ and the left weight vanishes. Continuity gives the entire interval. At $z=L$ the two laws already coincide in value. Any two-label law with positive variance has opposite signs at its two values. The two moment equations fix their product at $-v$ and the third fixes their sum at $z$. Thus only $U(z)$ can use two labels.

## The interpolation certificates

In the open probability range,

$$
f^{(4)}(x)=-2r^4\big[(m+rx)^{-3}+(1-m-rx)^{-3}\big]\le-24\kappa .
$$

Use a cubic matching values and first derivatives at $p,q$ for the upper estimate. For the lower estimate match values at $-a,t,b$ and the first derivative at $t$. At a further point subtract a multiple of the monic fourth-degree nodal product to obtain another zero. Four applications of Rolle's theorem, counting the double contacts, bound that multiple by $-\kappa$. The products have opposite signs. Averaging each cubic only uses the specified moments. The contact values give precisely $U,V$.

For reports hitting zero or one use $(1-\rho)/2+\rho(m+rx)$ for $0<\rho<1$ and pass to $\rho=1$ in finite sums. The coefficient tends to $\kappa$. This step is also important for the reflection argument below. It needs no derivative of entropy at a deterministic outcome.

## Free third moment

The upper graph is strongly concave and the lower graph strongly convex. With $w=(1-\lambda)y+\lambda z$ and $0\le\lambda\le1$, their chord gaps satisfy

$$
\begin{aligned}
U(w)-(1-\lambda)U(y)-\lambda U(z)&\ge\kappa v\lambda(1-\lambda)(y-z)^2,\\
(1-\lambda)V(y)+\lambda V(z)-V(w)&\ge\kappa(v^2/D)\lambda(1-\lambda)(y-z)^2.
\end{aligned}
$$

To prove this, mix the corresponding extremizers and apply the fixed-skew certificates at $w$. In a law of skew $y$, replacing $y$ by $w$ inside the upper support defect increases its expectation by $v(w-y)^2$. The lower increase is $(v^2/D)(w-y)^2$. Expansion uses only the first three moments since the fourth powers cancel.

Continuity and compactness give a unique maximizer $u$ of $U$ and a unique minimizer $l$ of $V$. Taking chords from an optimum and letting the mixing weight tend to zero gives quadratic growth away from it. The same two support-defect bounds therefore hold **globally** with $z$ replaced by $u$ in the upper bound and by $l$ in the lower one. This argument also handles skew optima at a band edge.

The full ranges for two and three labels are respectively

$$
[\min(U(L),U(R)),U(u)]\qquad\text{and}\qquad [V(l),U(u)].
$$

For two labels this follows by continuity of $U$ and its concavity. For three, the values of $V$ connect its minimum to the lower of the two collapsed edges. This joins the two-label interval without gaps. The global minimum uses two labels exactly when $l$ is an edge, by uniqueness of the minimum of $V$.

## Reflection and the clipping transition

Assume $2m+r(b-a)=1$. Put $s=b-a$ and $\sigma(x)=s-x$, so $f(\sigma x)=f(x)$. Then

$$
u=s,\qquad l=\max\{L,\min\{R,s-sD/(2v)\}\}.
$$

For the upper formula, $s$ belongs to the band and $\sigma$ exchanges the two roots at $s$. Average the cubic majorant with its reflection. The cubic terms cancel, the two contacts persist and the resulting quadratic has the same expectation under every admissible law.

For the lower formula, the proposed skew places $t$ at the point of $[-v/b,v/a]$ nearest $s/2$. When $2t=s$, reflect and average the minorant to obtain a quadratic with all contacts intact. In the clipped cases let the minorant be $P(x)=A+Bx+Cx^2+Jx^3$. Since $P(-a)=P(b)$, subtraction gives

$$
P(\sigma t)-P(t)=J(2t-s)(t+a)(b-t)\le0.
$$

The inequality follows from contact at $t$ and symmetry of $f$. If $2t<s$, the skew is $L$ and $J\ge0$. Thus $E P=A+Cv+Jvz$ is least at $L$. When $2t>s$ the skew is $R$ and $J\le0$, with the same conclusion at $R$. These arguments apply first to the smoothed family above, whose reflection symmetry is preserved. The contact laws are independent of $\rho$, so the optimality inequalities pass to the limit.

The clipped skew is an edge exactly when $2v\le a(b-a)$ or $2v\le b(a-b)$. On a full posterior window this gives the alphabet transition in the [overview](../README.md). With a feasible middle posterior $1/2$ the lower configuration is the equality law of [Ordentlich and Shayevitz, Lemma 1](https://arxiv.org/pdf/1506.00253#page=2), with the change of log base understood. Otherwise the prior forces a different law and the reflected cubic gives the new endpoint. The comparison concerns a single posterior experiment. It does not assert a multivariate extension of their information bounds.

## Proof guide

All names lie in `Moment`. Start with [Main](../lean/Main.lean) for the quantified statements.

| Modules | Where to look |
| --- | --- |
| Rolle4, Hermite | `double_contacts`, `edge_contacts`, `majorant`, `minorant` |
| Laws, Gauss, Lobatto | `feasible_band`, `gauss_slice`, `lobatto_slice` |
| Envelopes, Entropy | `analytic_control`, `top_eq`, `bottom_eq`, `entropy_control` |
| Curvature, Extremes | `upper_shape`, `lower_shape`, `bowl_gap`, `apex_unique`, `floor_unique` |
| Edges, Path, Budget | `path_limits`, `slice_range`, `strict_width`, `two_range`, `three_range` |
| Reflection, Symmetry, SymmetricChannel | `reflect_same`, `clip_cases`, `smooth_low`, `optimal_symmetric` |
| Capacity, Main | `global_defects`, `floor_two`, `clip_edge`, `channel_frontier`, `posterior_channel` |

The [independent test](../scripts/check.py) covers 13,886 interior configurations and 3,036 full-window configurations, including reversed channels. The formal proofs use no test data. The coefficients are explicit lower bounds on losses. No claim of optimality of the coefficients or of priority for the full result is made.
