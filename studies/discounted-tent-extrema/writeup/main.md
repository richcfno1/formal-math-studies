# When a tent-series peak is stable

## 1. The two questions

Let $T(x)=\min(2x,2-2x)$ on $[0,1]$. For $p,x$ in that interval write $p_i=T^i p$, $x_i=T^i x$. Let $\sigma(p)=-1$ for $p\le1/2$ and $+1$ for $p>1/2$. Take $0<r<1$ and positive weights with

$$
\ell r^i\le b_i\le u r^i,\qquad \ell,u>0 .
$$

Set $b_{-1}=0$. Consider

$$
F(x)=\sum_{i\ge0} a_i x_i,\qquad
a_i=2\sigma(p_i)b_i+b_{i-1}.
\tag{1}
$$

The peak of (1) is prescribed by $p$. We ask which peak orbits have uniform two-sided power growth of $F(p)-F(x)$, and how much independent uncertainty the coefficients $a_i$ can tolerate before some competitor beats $p$.

This is the folded convention for Takagi series. For the distance $\phi$ to the nearest integer, $T(t)=2\phi(t)$ on $[0,1]$. The identity $T(2\phi(t))=2\phi(2t)$ gives $F(T(t))=2\sum_i a_i\phi(2^i t)$. Consequently a unique peak in our folded variable can have two preimages in the usual variable. Lean uses the tent map directly.

Xiyue Han and Alexander Schied, [*Step roots of Littlewood polynomials and the extrema of functions in the Takagi class*](https://doi.org/10.1017/S0305004122000020), Math. Proc. Cambridge Philos. Soc. 173 (2022), 591–618, [preprint Definition 2.2 and Theorem 2.3, p. 4](https://arxiv.org/pdf/2001.01348#page=4), characterize maximizers by inequalities on signed coefficient prefixes. Those inequalities are important prior art for the sensitivity question. Here the starting data are the branch itinerary and the positive sequence $b$. The proof compares actual objective values at two arbitrary points, with particular attention to recurrence near the turning point.

## 2. Local loss and the signed series

For a single step define

$$
D(p,x)=2\sigma(p)(p-x)+T(p)-T(x).
$$

This is $2x-T(x)$ for $p\le1/2$ and $2-2x-T(x)$ otherwise. It lies in $[0,2]$, vanishes on the selected branch, and charges four times the distance of $x$ from the turning point on the other branch. A tie at $p=1/2$ selects the left branch. Put $D_i=D(p_i,x_i)$ and $s_i=|p_i-x_i|$. Then

$$
s_{i+1}\le2s_i,\qquad 2s_i\le D_i+s_{i+1}.
\tag{2}
$$

The second estimate follows by taking absolute values in $2\sigma(p_i)(p_i-x_i)=D_i-(p_{i+1}-x_{i+1})$. Hence $D_i=0$ implies exact doubling of separation.

All series converge absolutely by geometric comparison. Shifting the lagged term in (1) gives the central identity

$$
F(p)-F(x)=\sum_i b_i D_i,\qquad
\ell E_r(p,x)\le F(p)-F(x)\le u E_r(p,x),\qquad
E_r(p,x)=\sum_i r^iD_i .
\tag{3}
$$

In particular equality of values would force all losses to vanish. Exact doubling and $s_i\le1$ then imply $x=p$. See [`calibration`, `comparison`](../lean/Series.lean) and [`maximizer`](../lean/Scales.lean). This argument does not require a regular target.

## 3. Dyadic growth and the critical estimate

Use shells $2^{-n}/8<s_0\le2^{-n}/4$ for $n\ge0$. These partition the punctured range $0<s_0\le1/4$. On shell $n$, $r^n$ is comparable to $s_0^\alpha$ with $\alpha=-\log_2 r$. The formal results are in the dyadic normalization.

**Universal lower bound for $r\le1/2$.** Fix $0<q\le\min(r,1/2)$. From (2) one obtains

$$
2(2q)^m s_0\le E_r(p,x)+2q^m.
$$

For example, multiply the iterated bound $2s_0\le\sum_{i<m}2^{-i}D_i+2^{1-m}s_m$ by $(2q)^m$. Each resulting coefficient of $D_i$ is at most $r^i$. On shell $n$ choose $m=n+4$. The resulting lower bound for $E_r$ is $2q^4 q^n$, so $q=r$ suffices throughout this range.

**Universal upper bound for $r\ge1/2$.** The direct Lipschitz estimate on each iterate can introduce a spurious factor $n$ at the endpoint. Instead define the potential

$$
g(p,x)=\min(|p-x|,p,1-p).
$$

For $|p-x|\le1/4$,

$$
D(p,x)+2g(Tp,Tx)\le4g(p,x).
\tag{4}
$$

Indeed, $g$ at most doubles in one step. This proves (4) if the loss vanishes. Otherwise the points straddle $1/2$, so $g(p,x)=|p-x|$ and $g(Tp,Tx)\le1-Tp=2|p-1/2|$. Add the loss $4|x-1/2|$ to obtain (4). See [`charge`](../lean/Fold.lean).

For the first $n$ steps of shell $n$, (4) applies by (2). Multiplying by $2^{-i}$ and summing cancels the intermediate potentials. Since $2r\ge1$, the first $n$ terms of $E_r$ sum to at most $4(2r)^n g(p,x)\le r^n$. The tail is at most $2r^n/(1-r)$. This proves

$$
E_r(p,x)\le (1+2/(1-r))r^n.
$$

[Endpoint](../lean/Endpoint.lean) proves these estimates by induction using the one-step energy recurrence.

**Separated orbits.** Write $z_i=|1-2p_i|$ for the clearance. Suppose $z_i\ge2^{-k}$ for all $i$. For $n\le k$, the preceding estimates with $q=\min(r,1/2)$ and the elementary bound $E_r\le2/(1-r)$ give

$$
2q^4 q^k r^n\le E_r(p,x)\le\frac{2r^n}{(1-r)r^k}.
$$

For $n>k$, $2s_0\le z_0$ forces $D_0=0$. The next pair belongs to shell $n-1$, its reference orbit has the same clearance bound, and its energy is multiplied by $r$ in the current step. Induction gives both bounds for every $n$ ([`separated_shell`](../lean/Scales.lean)).

## 4. Why recurrence forces failure

Assume now that $p$ is regular, meaning $z_i>0$ for every $i$. Reflect the orbit at time $i$ to $1-p_i$ and pull this point back through the original branches. The inverse at a step with reference point $y$ is $v/2$ when $y\le1/2$ and $1-v/2$ otherwise. The resulting probe $w$ has no loss before time $i$ and rejoins the reference orbit one step later. Its exact data are

$$
|p-w|=2^{-i}z_i,\qquad F(p)-F(w)=2b_i z_i .
\tag{5}
$$

These statements are [`probe_props` and `probe_read`](../lean/Probes.lean). In particular the value deficit on this countable family determines every $b_i$ for a regular target.

If the orbit is not separated, choose $i$ with $2^{-m}/8<z_i\le2^{-m}/4$ for arbitrarily large $m$. The probe belongs to shell $i+m$. Dividing (5) by its shell scale gives a ratio between $\ell(2r)^{-m}/4$ and $u(2r)^{-m}/2$. Thus for $r>1/2$ the lower bound fails, and for $r<1/2$ the upper bound fails. Combined with §3, [`growth` and `two_sided`](../lean/Main.lean) give both equivalences in the [summary table](../README.md).

This obstruction is frequent. For each $N$, consider the set of real numbers outside $[0,1]$ together with points having $z_i<2^{-N}$ at some $i\ge N$. It is open. It is dense since pulling $1/2$ back through $i$ branches at any reference point gives a point within $2^{-i}$. By Baire category these open sets have dense intersection. A point in the interval in this intersection cannot hit $1/2$ exactly, since its orbit would then visit $1$ and stay at zero. Such points give regular nonseparated examples in every open subinterval ([`local_obstruction`](../lean/Recurrence.lean)). In contrast $p=2/3$ is fixed and separated.

## 5. Exact sensitivity to errors in the coefficients

Specialize to $b_i=r^i$. Perturb the coefficients $a_i$ of (1) by $e_i$ with $|e_i|\le d r^i$. The errors are independent across time. Against one competitor $x$, the largest relative gain available from a perturbation is

$$
d W_r(p,x),\qquad W_r(p,x)=\sum_i r^i s_i .
$$

Indeed choose signs according to $x_i-p_i$. Universal stability is therefore equivalent to $dW_r\le E_r$ for every competitor. The quantifier over errors permits a separate adversarial choice when disproving stability with any one competitor ([`box_duality`](../lean/Noise.lean)).

Multiply (2) by $r^{i+1}$ and sum. The result is

$$
(2r-1)W_r+s_0\le r E_r .
$$

If $dr\le2r-1$, even the perturbed peak deficit is at least $s_0/r$ by [`sharp_margin`](../lean/Amplifier.lean). Thus uniqueness survives at the positive boundary itself.

For necessity let $w$ be the probe at $n$. Its distances are $2^{i-n}z_n$ up to $n$ and zero thereafter. Hence

$$
W_r(p,w)=r^n z_n G_n,\qquad
G_n=\sum_{j=0}^n (2r)^{-j}.
$$

For regular $p$ the positive factor cancels in the stability inequality, leaving $dG_n\le2$ for every $n$. If $d>0$, then $M=\sup_n G_n$ is finite. From $G_{n+1}=1+G_n/(2r)$ we have $2r\le(2r-1)M$, forcing $2r>1$ and then $dr\le2r-1$. This is [`gain_forces`](../lean/Amplifier.lean).

At zero error the unperturbed maximum always holds. Consequently the largest allowed radius is $\max(0,2-1/r)$. At the critical discount the unperturbed deficit is comparable to distance for every regular target, yet arbitrarily small positive error radii permit loss of maximality. See [`stability`, `instability` and `critical_contrast`](../lean/Main.lean).

## 6. Scope and checks

The sharp radius concerns errors in the signed coefficients of (1). Changing the positive weights themselves is a different model, since (3) continues to hold under arbitrary positive comparable weights. No global coefficient classification for other bases or other maps is claimed. The dyadic growth equivalences assume regularity. The one-sided estimates and strict unperturbed maximality have weaker hypotheses as stated in Lean.

The [exploration script](../scripts/explore.py) checks (2), (4) and (5) using rational arithmetic on grids and sample orbits. The [audit](../lean/Audit.lean) covers the named definitions and theorems. No numerical experiment enters the proofs. Literature checks through 2026-12-27 covered signed Takagi series, extremal locations, regularity and perturbations. Coverage is incomplete and priority remains unverified.
