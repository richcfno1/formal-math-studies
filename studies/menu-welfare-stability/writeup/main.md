# Price dispersion, mixed objectives and the geometry of near-optimal lotteries

These technical notes accompany the open-source [Lean formalization](../lean/Main.lean). They are AI-assisted and have not been peer-reviewed.

## 1. Question and normalization

Consider a seller with one indivisible item at zero cost. The seller knows that the buyer's value is in a positive interval. The seller commits to a distribution on at most $n$ posted prices, $n\ge1$, before learning the value. The buyer accepts exactly when the price is at most the value.

[Shixin Wang, *The Power of Simple Menus in Robust Selling Mechanisms*, arXiv:2310.17392v3, Proposition 2, p. 14](https://arxiv.org/pdf/2310.17392#page=14) solves the robust revenue problem for an interval of values. The optimal prices are geometrically spaced. In particular, after normalizing the interval to $[1,V]$ the revenue guarantee relative to full extraction is $1/[1+n(V^{1/n}-1)]$. In a support-only model, any pointwise guarantee against full extraction implies the corresponding guarantee against a best fixed price under every supported distribution. Conversely, point masses test every value.

Here we ask how this design and its rigidity change under a mixed objective. Write $0<b<1$ and $a=1-b$. The expected score is

$$
G(v)=\mathbb E[(a p+bv)\mathbf 1_{p\le v}].
$$

Thus the seller receives credit for revenue and for gross welfare. The full-information score is $v$. We seek the largest $R$ for which $G(v)\ge Rv$ for every $v\in[1,V]$, $V>1$. We further ask how changes in the support and masses affect the guarantee, down to sharp local bounds on sale probabilities. These additional questions are formulated here. Geometric spacing in the original revenue setting is established prior art. The literature search did not establish priority for the mixed model or results.

Scaling prices and values by the lower endpoint justifies the normalization. The reduction to the following representation is elementary.

* Raising any price below $1$ to $1$ retains every sale. Moving prices at or above $V$ to $1$ improves the score on $[1,V)$. The new score at $V$ is the limit of the new score from below, so it satisfies the old guarantee as well.
* A positive guarantee requires at least one offered price at or below $1$. Such a guarantee exists by posting $1$. After the replacements, combine repeated prices and insert zero-probability cuts in unused positions of $(1,V)$ until there are $n$ slots.

The Lean statements start with this representation. In particular, uniqueness is stated for normalized menus. Put

$$
p_0=1,\qquad r_i=p_{i+1}/p_i>1,\qquad p_n=V .
$$

Only $p_0,\dots,p_{n-1}$ are offers. The next cut $p_n$ is a sentinel for analysis. Let $w_i\ge0$ sum to one over the offers. [Offers](../lean/Offers.lean) represents $r,w$ by natural-number sequences. `Ladder` requires every ratio, including the unused tail, to exceed one. Extend any finite sequence by twos. `Feasible` tests $p_n$ and the first $n$ masses. `Guarantees` includes both endpoints and purchase ties. This is a single unknown value with fixed seller cost. In a bilateral lottery, an unknown seller reservation value would also constrain acceptance from below and the set of sold prices could start anywhere.

## 2. Reduction to finitely many cuts

Write $W_k=\sum_{i<k}w_i$ and $C_k=\sum_{i<k} w_i p_i$. Define the left score $S_k=bW_k+aC_k/p_k$ with $S_0=0$. The following equivalence is `guarantee_iff` in [Limits](../lean/Limits.lean),

$$
(\forall v\in[1,V],\ G(v)\ge Rv)
\quad\Longleftrightarrow\quad S_k\ge R\quad(1\le k\le n).
$$

On $[p_{k-1},p_k)$ the score is $aC_k+bW_kv$. Its fraction of $v$ decreases weakly to $S_k$. The last interval includes $V$ because $V$ is not posted. The Lean proof uses continuity from below of the affine expression on each interval. It never assumes the actual posted-price score is continuous at a tie.

The local equations that drive the proof are particularly simple with $d(x)=a+bx$, $d_i=d(r_i)$, and $P_k=\prod_{i<k} d_i$. Throughout $P_0=1$. A substitution gives `side_step`,

$$
r_i S_{i+1}=S_i+b(r_i-1)W_i+d_i w_i. \tag{1}
$$

## 3. The exact fixed-support problem

Let $s_i=S_i-R$ so that $s_0=-R$. Set $c_i=abP_i(r_i-1)$ and define the accumulated quantity

$$
L_k=bP_k s_k+\sum_{i<k} c_i s_{i+1}.
$$

For a feasible guarantee, $L_k$ is nonnegative for $k\ge1$. The identity that retains all the slack is

$$
bP_k W_k=(P_k-a)R+L_k. \tag{2}
$$

Indeed, by (1) the difference between the two sides has zero increment at each step, and at zero both sides vanish. The proof uses `ledger` in [Ledger](../lean/Ledger.lean) and `prefix_defect` in [Profiles](../lean/Profiles.lean). No assumption on the signs of the masses is needed in this identity.

Write $P=P_n$ and $F(P)=bP/(P-a)$. Since $W_n=1$,

$$
(P-a)(F(P)-R)=L_n. \tag{3}
$$

All denominators are positive since $P_k\ge1$ and $0<a<1$. Equation (3) gives $R\le F(P)$, and equality requires every $s_i$, $i=1,\dots,n$, to vanish. Conversely, put $R=F(P)$ and choose

$$
w_0=\frac{Rr_0}{d_0},\qquad
w_i=\frac{aR(r_i-1)}{P_{i+1}}\quad(1\le i<n).
$$

All these masses are strictly positive. Inductively $P_k(R-bW_k)=aR$ for $k\ge1$. Equation (1) then gives $S_k=R$ for every $k\ge1$, and the formula for $R$ gives $W_n=1$. Equation (1) has nonzero diagonal, so prescribing all left scores determines the masses successively. Thus this is the unique fixed-support optimum. See [Equalizer](../lean/Equalizer.lean) and `fixed_optimum`, `fixed_rigidity` in [Fixed](../lean/Fixed.lean).

## 4. Price optimization and a global remainder

Put $g=V^{1/n}$, $D=a+bg$, $Q=D^n$ and $E=\sum_{i<n}(r_i-g)^2$. Note that $d_i\le r_i\le V$ and $D\le g\le V$. The finite product has the bound

$$
Qab^2 E\ \le\ 4V^2D(P-Q). \tag{4}
$$

Here is a proof with explicit constants. Put $H(z)=z-1-\log z$ for $z>0$. Applying $\log u\le u-1$ at $\sqrt z$ gives $H(z)\ge(\sqrt z-1)^2$. For $0<x,y\le V$, $x(1+\sqrt{y/x})\le 2V$, hence

$$
(x-y)^2\le4V^2 H(y/x).
$$

The following identity is `split_gap` in [Divergence](../lean/Divergence.lean),

$$
D\log(d_i/D)-bg\log(r_i/g)
=a H(D/d_i)+bg H\!\left(\frac{r_i D}{g d_i}\right).
$$

Expand the two terms on the right. The linear terms cancel since $(a+br_i)D/d_i=D$. The first term controls $ab^2(r_i-g)^2/(4V^2)$ and the second is nonnegative. Summation eliminates the log ratios of the prices because $\prod r_i=g^n$. Now $Q\log(P/Q)\le P-Q$ proves (4), formalized as `scale_energy` in [ProductBound](../lean/ProductBound.lean).

Since $F$ is strictly decreasing, $R_*=F(Q)$ is optimal. Equality forces $r_i=g$ for each $i$, hence determines all weights. The full deficit is

$$
(P-a)(Q-a)(R_*-R)=ab(P-Q)+(Q-a)L_n. \tag{5}
$$

Using (4) and $P\le V$ gives

$$
Qa^2b^3 E +4V^2D(Q-a)L_n
\le4V^2D(V-a)(Q-a)(R_*-R).
$$

These are `exact_deficit` and `stability` in [Optimum](../lean/Optimum.lean). The estimates apply also when some probabilities are zero. The two weights must be strictly positive. The formula as written becomes singular at $b=0$, and at $b=1$ the welfare objective can be optimized by posting the lowest price alone.

The optimum increases strictly with $n$. Split one ratio $g$ into factors $x,y>1$ with $xy=g$. The product decreases since $d(xy)-d(x)d(y)=ab(x-1)(y-1)>0$. Apply the optimal fixed-support weights to the new list. The proof in [Main](../lean/Main.lean) uses two equal factors and defines the positive root via the real exponential and logarithm.

## 5. Prescriptions and sharpness of the order

Suppose the ratios on a subset $I$ of the $n$ positions are prescribed. If any positions are free, the problem is feasible for a strictly increasing ladder exactly when the product of prescribed ratios is below $V$, assuming each prescribed ratio exceeds one. Take $g>1$ so the candidate $z$ equal to the prescription on $I$ and $g$ elsewhere has product $V$. If every ratio is prescribed, take any $g>1$ and use the ceiling determined by the prescription.

For any competing $r$, set $r'$ to $g$ on $I$ and $r$ elsewhere. Swapping entries at the prescribed positions in two arrays preserves the product of their products, even after applying an arbitrary scalar function entrywise. Applied first to the identity and then to $d$, this gives

$$
\prod r'_i=g^n,\qquad P(z)P(r')=P(r)d(g)^n,
$$

where $P(u)=\prod_{i<n}d(u_i)$. By (4), $P(r')\ge d(g)^n$. Thus $P(r)\ge P(z)$ with equality only if $r=z$ on the first $n$ entries. The optimum is $F(P(z))$, with unique weights as above. The Lean theorems `pinned_optimum` and `pinned_unique` in [Prescribed](../lean/Prescribed.lean) take the constructed ceiling as input. The feasibility observation and the choice of $g$ by taking the positive root explain this parameterization.

To test the exponent of the unconstrained stability bound, take $n\ge2$ and choose $0<t<g^2-g$. Replace the first two equal ratios by $g+t$ and $g^2/(g+t)$. Keep all others equal to $g$. This preserves the ceiling, and

$$
(g+t)(P-Q)=abD^{n-2}t^2.
$$

Choose the optimal weights for this new support, so $R=F(P)$. Equation (5) yields the exact loss

$$
(g+t)(P-a)(Q-a)(R_*-R)=a^2b^2D^{n-2}t^2 .
$$

Since $P-a,Q-a\ge b$, the loss is at most $a^2D^{n-2}t^2/g$. The first ratio moved by $t$. This proves quadratic order is sharp, without asserting sharpness of the constant in (4). [Perturb](../lean/Perturb.lean) proves the identity in `bend_deficit` and refutes every uniform linear estimate in `linear_failure`.

## 6. The local geometry of probabilities

Return to an arbitrary fixed ladder. Set $R=F(P)-\delta$. Which nonnegative vectors $y=(y_1,\ldots,y_n)$ occur as slack directions, meaning $S_j=R+\delta y_j$? For $\delta>0$ the following condition is necessary by (3),

$$
bP y_n+\sum_{i<n}c_i y_{i+1}=P-a. \tag{6}
$$

For each fixed $y\ge0$ satisfying (6), all sufficiently small positive $\delta$ work. To see this, set $T_0=0$ and $T_j=y_j-1$ for $j\ge1$. Invert (1) with signed masses $z_i$,

$$
Z_0=0,\qquad z_i=\frac{r_i T_{i+1}-T_i-b(r_i-1)Z_i}{d_i},\qquad
Z_{i+1}=Z_i+z_i .
$$

The scores of $z$ are $T$. Equation (2) applied at $R=-1$ to these signed masses gives $Z_n=0$ by (6). If $w^*$ denotes the fixed-support optimum, then $w^*+\delta z$ has total mass one. Its first $n$ entries remain positive near zero and its scores are the prescribed ones. See `response_side` in [Profiles](../lean/Profiles.lean) and `profile_necessary`, `profile_realization` in [Local](../lean/Local.lean). The theorem takes the direction before the neighborhood of zero.

This description gives sharp bounds for a natural observable. For $1\le j<n$ the sale probability throughout $[p_{j-1},p_j)$ is $W_j$. Equations (2) and (3) and the positivity of all charges imply

$$
0\le bP_j W_j-(P_j-a)R
\le \left(1+\frac{bP_j}{c_{j-1}}\right)(P-a)\delta. \tag{7}
$$

Indeed the middle term is $L_j$. Its sum of charges is at most $L_n$, and $c_{j-1}s_j\le L_n$ bounds the extra term $bP_j s_j$.

For the lower endpoint in (7), concentrate the budget (6) at coordinate $j+1$. For the upper endpoint concentrate it at $j$. Both choices define genuine directions because their coefficients in (6) are positive. The construction just proved realizes both with the same guarantee for all sufficiently small positive $\delta$. Thus the slope constants in (7) are exact for every interior cut, including those adjacent to either end. The attaining distributions may depend on the chosen cut and side. See `prefix_range`, `lower_exact` and `upper_exact` in [Prefix](../lean/Prefix.lean).

## 7. A check by hand and independent verification

At $b=1/2$, $V=4$, $n=2$, the optimal posts are $1,2$, $D=3/2$, $Q=9/4$, $R_*=9/14$. The masses $6/7,1/7$ give left scores $(6/7)(1/2+1/4)=9/14$ and $1/2+(8/7)/8=9/14$. This is `two_prices` in [Main](../lean/Main.lean). At this optimum $c_0=1/4$, so the upper multiplier in (7) is $4$. If the first mass is perturbed by $u$ and the second by $-u$, the first left score changes by $3u/4$, the second by $-u/8$. Thus the admissible change for a small loss $\delta$ runs from $-4\delta/3$ to $8\delta$, exactly as (7) predicts.

An [independent script](../scripts/check.py) works in rational arithmetic and calculates the left scores from the trade rule. It checks the equalizers, (3), geometric optimality on the tested instances and the two-ratio perturbation formula. Cases include a one-slot menu, zero masses, up to twenty slots and mixture weights close to both endpoints. None of the computed values enter Lean.

[Audit.lean](../lean/Audit.lean) exposes the definitions, main statements and theorem dependencies. The [README](../README.md#verification) gives the reproduction commands. The model makes no distributional assumption beyond the interval and uses no strategic bidding or repeated sales. All uniqueness statements concern the represented finite data, leaving the unused sequence tails free.
