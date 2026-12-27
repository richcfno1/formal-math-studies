# Identification in a dynamic commons game

The observer sees the fraction of every stock harvested by each player. The elasticities governing stock renewal and the players' patience are hidden. For which panels does a specified subset of known discounts suffice to recover the whole model?

The answer depends on how many **distinct** harvest rows are present, how many are calibrated, and two ranks computed from the observed shares. In the singular case there can be infinitely many different technologies even after one player's patience is known and arbitrarily many other types have been observed. A suitably chosen weighted output observed across input growth shocks or a second preference regime removes that ambiguity.

These notes explain the [Lean development](../lean/Main.lean). They describe a mathematical model and have not undergone peer review.

## 1. Origin and scope

[Levhari and Mirman (1980)](https://ideas.repec.org/a/rje/bellje/v11y1980ispringp322-334.html) introduced the Great Fish War as a dynamic Cournot–Nash problem. [Breton and Keoula, GERAD G–2010–73](https://www.feem-web.it/ess/ess11/files/selected_papers/keoula.pdf#page=10) treat heterogeneous discounting. The [journal version](https://doi.org/10.1016/j.ecolecon.2013.11.002) appeared in 2014. The GERAD version's Proposition 1 and Section 3.1, especially equation (3), give the scalar logarithmic benchmark. If $A=(\alpha)$ and the utility weight is one, the marginal value here is $q_i=1/(1-\alpha\delta_i)$, so our condition $(q_i-1)X_i=r$ recovers the same noncooperative shares with strictly positive discounts and $0<\alpha<1$.

[Breton, Dahmouni and Zaccour (2019)](https://doi.org/10.1016/j.mbs.2019.01.004) investigate two interacting species with specialized fleets. Here every player harvests every stock. We use only positive elasticities. The assumptions allow singularity of the interaction matrix and exclude both negative effects and exact zero entries.

The equations inferred below have the form of a known input matrix, unknown linear transformation and unknown row gains after transposition. This connects them to [Li, Lee and Bresler, Theorem 3.3](https://arxiv.org/pdf/1501.06120#page=13) on blind gain calibration. Its sufficient conditions include a full-row-rank unknown factor and a known factor with full column rank and nondecomposable row space. After transposition the unknown linear factor here is $A^\top$, so the singular regime goes beyond that sufficient condition. Invertible maps determined up to scale by a projective frame are classical. In the game the input columns are generated endogenously at unknown discounts. The question posed here includes the singular case, realizability of competing models, repeated types, partial discount observations and additional growth or preference information. The literature search recorded in [metadata](../metadata.json) found no complete match. The review was incomplete and gives no priority guarantee.

## 2. Dynamic specification

Let $J$ be a finite nonempty set of stocks, $n=|J|$, and $I$ a finite set of players. Work over the reals. Technology is a linear endomorphism $A$ of $\mathbb R^J$ satisfying

$$
A_{jk}>0,\qquad \sum_k A_{jk}<1 \quad (j\in J).
$$

Rows index **input** stocks. [Technology](../lean/Technology.lean) defines `entry` by the action on a coordinate unit vector, proves the row formula, and verifies $\langle q,A^\top v\rangle=\langle Aq,v\rangle$. Thus it is $A^\top$ that propagates log stocks. With arbitrary additive productivity $g$, current log stock $u$ and residual proportions $r$, next period starts at

$$
u'=g+A^\top(u+\log r).
$$

Equivalently, physical stock $k$ next period equals $\exp(g_k)\prod_j(\exp(u_j)r_j)^{A_{jk}}$. This physical interpretation explains the model. Lean works directly with the log equation, so every finite log state is admissible. Logs, products and quotients on vectors in the formulas are coordinatewise unless a linear map or pairing is shown.

Each player $i$ has a discount $0<\delta_i<1$. All have the same known positive weights $c_j$. Harvesting a positive vector of shares $x$ gives stage payoff $\langle c,u+\log x\rangle$. A candidate proportional profile $X$ consists of constant share vectors $X_i>0$ with $r=1-\sum_i X_i>0$. Opponents' shares stay constant as stocks change. Consequently player $i$ faces the fixed opportunity $b=r+X_i$, and can choose any sequence $0<y_t<b$. Her own residual is $b-y_t$.

For fixed $A,g,b,c,d$ and initial state $u_0$, let $V_N(y)$ denote discounted payoff over dates $0,\ldots,N-1$ with no terminal reward. A path $x$ beats $y$ if some $\epsilon>0$ satisfies $V_N(y)+\epsilon\le V_N(x)$ for all sufficiently large $N$. [Paths](../lean/Paths.lean) defines `Beats` and `Optimal` with this quantifier order. [Nash](../lean/Equilibrium.lean) requires feasibility and absence of any beating unilateral path from any initial state. This covers the realized sequence of any deterministic history-dependent deviation against fixed proportional opponents. No summability, uniform distance from the boundary or terminal condition is imposed on deviations.

Uniqueness will be among **constant proportional profiles**. A player may choose any feasible path when testing a profile. Those two quantifiers play different roles.

## 3. Forward verification with unrestricted feasible paths

### 3.1. The marginal vector

For one player with discount $d$ solve

$$
q=c+dAq,\qquad p=q-c.
$$

[Shadows](../lean/Shadows.lean) uses a minimum argument. If $v_j$ is a nonpositive minimum then $(Av)_j\ge v_j$, by positivity and the row sum bound. Hence $((I-dA)v)_j\le (1-d)v_j$. Applying the estimate to both signs of a kernel vector gives injectivity, hence surjectivity in finite dimension. Applied with strictly positive right hand side, the same estimate gives $q>0$. We then have $p=dAq>0$.

We claim the exact response equation is

$$
p_jx_j=c_j(b_j-x_j) \quad\text{for every }j.
$$

Its feasible solution is $x_j=c_jb_j/q_j$. Establishing sufficiency requires care because a deviation can make the actual terminal log stock extremely negative.

### 3.2. A substitute for the terminal stock

For a candidate satisfying the response equation, put $r=b-x$. Replace the log-residual differences by their upper tangents. Define the comparison process

$$
v_0=0,\qquad
v_{t+1}=A^\top\left(v_t+(b-y_t)/r-1\right).
$$

Since $\log a-\log b\le a/b-1$ for positive $a,b$, positivity gives $u_t^y-u_t^x\le v_t$ by induction (`path_upper`). Write $R_t(y)$ for stage payoff. The same log inequality for harvest gives

$$
R_t(y)-R_t(x)\le \langle c,v_t+y_t/x-1\rangle,
$$

strictly if any component of $y_t$ differs from $x$. The response equation gives exact cancellation of harvest and residual terms,

$$
c_j(y_{tj}/x_j-1)+p_j((b_j-y_{tj})/r_j-1)=0.
$$

It follows from $q=c+dAq$ and transposition that the tangent upper bound equals $\langle q,v_t\rangle-d\langle q,v_{t+1}\rangle$. Define $s_t$ as the difference between this expression and $R_t(y)-R_t(x)$. In [Transversality](../lean/Transversality.lean), `slack_cert` proves $s_t\ge0$ and strictness at any changed harvest. The theorem `regret_formula` proves the finite identity

$$
V_N(x)-V_N(y)= d^N\langle q,v_N\rangle+\sum_{t<N} d^t s_t.
$$

Crucially, only the **negative part of the tangent process** needs control. Let $E(v)=\sum_j\max(-v_j,0)$ and $\sigma=\max_j\sum_k A_{jk}<1$. Because $(b-y_t)/r-1$ is bounded below by $-1$ coordinatewise,

$$
E(v_{t+1})\le \sigma(E(v_t)+n),\qquad
E(v_t)\le n/(1-\sigma).
$$

[Terminal](../lean/Terminal.lean) proves this uniform bound and uses it to show that $-d^N\langle q,v_N\rangle$ eventually lies below any positive tolerance. In particular, a fixed changed coordinate at date $t$ gives the positive eventual margin $d^t s_t/2$. This argument still applies when the actual residual logarithms diverge too quickly for a discounted terminal term to vanish.

### 3.3. Equilibrium and reconstruction

[Optimal](../lean/Optimal.lean) proves `strict_overtaking` and `optimal_iff`. Necessity follows by playing the feasible formula $cb/q$ against the same opponents. If the candidate fails the equation, this constant reply beats it.

Write $q_i=q(\delta_i)$ with $q(d)=(I-dA)^{-1}c$ and $p_i=q_i-c$. At a Nash profile, every response equation has the same residual $r$. Hence

$$
r_j=\frac{1}{1+\sum_i c_j/p_{ij}},
\qquad X_{ij}=r_j\frac{c_j}{p_{ij}},
\qquad q_{ij}=c_j+\frac{c_jr_j}{X_{ij}}.
$$

[Policy](../lean/Policy.lean) proves existence, uniqueness and strict overtaking. [Equilibrium](../lean/Equilibrium.lean) proves `nash_observed`, which also works in reverse. For a feasible table, agreement with the reconstructed resolvent equations is sufficient for equilibrium. These formulas are independent of $g$.

For $e>d$ the difference $q(e)-q(d)$ solves a resolvent equation at $e$ with strictly positive right hand side $(e-d)Aq(d)$. Hence every component increases. [Ordering](../lean/Ordering.lean) proves that the shares on **any** stock order players by decreasing discount, and [Market](../lean/Market.lean) proves equality of rows exactly for equal discounts.

## 4. Turning observational equivalence into a linear problem

Keep $c,g$ fixed. A competitor consists of a technology $B$ satisfying the same strict inequalities and a vector $\eta$ of valid discounts. Some players in a specified set $L$ have calibrated discounts, requiring $\eta_i=\delta_i$ for $i\in L$. Write

$$
S=\{\delta_i:i\in I\},\qquad K=\{\delta_i:i\in L\},\qquad
m=|S|,\quad k=|K|.
$$

These are sets of distinct values. By `nash_observed`, the competitor explains $X$ just when

$$
\eta_i B q_i = q_i-c=\delta_i A q_i.
$$

The technology difference $D=B-A$ must therefore satisfy

$$
D q(d)=a(d) A q(d) \quad(d\in S),\qquad
D q(d)=0 \quad(d\in K)
\tag{1}
$$

for some scalars $a(d)$. They are well defined on types because $Aq(d)$ is strictly positive. In Lean these conditions are `Parallel` and `Fixed`. The predicate `Rigid` says the only such endomorphism is zero.

Conversely, **every** $D$ satisfying (1) works locally. On a neighborhood of $t=0$, take

$$
B_t=A+tD,\qquad \eta_i(t)=\frac{\delta_i}{1+t a(\delta_i)} .
$$

The coefficients at calibrated types vanish. The inequalities $1+t a(\delta_i)>\delta_i$ and the strict technology restrictions hold simultaneously near zero by finiteness. Direct substitution recovers the same observed marginal vectors. This uses openness, including strict positivity of every elasticity. At a boundary with structural zeros, the same direction might leave the model.

[Perturb](../lean/Perturb.lean), [Market](../lean/Market.lean) and [Identification](../lean/Identification.lean) prove both implications. When $D\ne0$, the map $t\mapsto B_t$ is injective. Failure of identification always occurs along a whole local interval. When $B=A$, positivity of $Aq_i$ forces $\eta_i=\delta_i$ for every player.

## 5. The geometry of the shadow vectors

Call $c$ **cyclic for $A$** if the only $A$-invariant subspace containing $c$ is the whole space. This is the invariant-subspace definition of generation by $c,Ac,A^2c,\ldots$. Write $W_T=\operatorname{span}\{q(d):d\in T\}$ for finite sets $T$ of admissible discounts.

### 5.1. Why every $n$ distinct types span in the cyclic case

[Probes](../lean/Probes.lean) and [Cyclicity](../lean/Cyclicity.lean) prove the following facts.

1. Any invariant subspace containing $c$ contains every $q(d)$. Restrict $I-dA$ to the subspace and use finite-dimensional injectivity there.
2. If $c$ is cyclic and $W_T$ is proper, then $c\notin W_T$. Otherwise $Aq(d)=d^{-1}(q(d)-c)$ would make $W_T$ invariant.
3. In the latter case choose a linear functional $f$ with $f(c)=1$ and $f|_{W_T}=0$. Put $P=I-cf$, where $cf$ sends $v$ to $f(v)c$. Then $PA q(d)=d^{-1}q(d)$ for every $d\in T$. The nonzero marginal vectors are eigenvectors with distinct eigenvalues. They are linearly independent.

In particular a proper $W_T$ is impossible for $|T|=n$ and cyclic $c$. For fewer than $n$ types independence follows from the same argument. Thus the full input span is equivalent to cyclicity together with $m\ge n$.

### 5.2. One more type

Here is the key step in [Rigidity](../lean/Rigidity.lean). Choose $n$ distinct types $T$ and an extra type $d\notin T$. For each $s\in T$, the vector $q(s)$ is outside $W_{T\setminus\{s\}}$, and replacing $s$ by $d$ still gives a spanning set.

Suppose $Dq(d)=0$ and some linear postcomposition $U$ has

$$
UDq(s)=b_s q(s),\qquad b_s=0\ \Longrightarrow\ Dq(s)=0
\quad (s\in T).
$$

Using the spanning set obtained by replacing $s$, the range of $UD$ lies in $W_{T\setminus\{s\}}$. In particular $b_s q(s)$ belongs to that space. Thus $b_s=0$. Varying $s$ proves $D=0$ (`extra_zero`).

For an invertible $A$ and a map $D$ parallel as in (1), take $U=A^{-1}$. A single zero at $d$ suffices. In the general case assume a second zero at $e\in T$. The span $W_{T\setminus\{e\}}$ is proper. Project parallel to $c$ as in Section 5.1 using a functional vanishing on that span. For $s\ne e$ in $T$, now $UDq(s)=a(s)s^{-1}q(s)$, and at $e$ there is already a zero. This proves the two-zero theorem even for singular $A$.

### 5.3. The complete family for $m>n$ and cyclic $c$

For invertible $A$, subtract a suitable scalar multiple of $A$ to kill one probe. By the preceding step, every parallel map is a multiple of $A$.

For singular $A$, cyclicity implies $c\notin\operatorname{range} A$, as the range is a proper invariant subspace. Choose $f(c)=1$ with $fA=0$. Put $P=I-cf$ as before, now with this new functional. The resolvent equations imply $f q(d)=1$ and

$$
Pq(d)=q(d)-c=dAq(d).
$$

Thus $aA+bP$ acts by the factor $a+bd$ on each output direction $Aq(d)$. Given any parallel map, fit its factors at two distinct types with an affine function of $d$. The difference vanishes on two probes and must vanish identically. Conversely every such combination is parallel. The maps $A,P$ are independent because $a+bd$ cannot vanish at two distinct points unless $a=b=0$. See [Ambiguity](../lean/Ambiguity.lean) and `pencil_zero` in [Measurements](../lean/Measurements.lean).

For actual alternatives, [Families](../lean/Families.lean) proves the exact formulas under the original admissibility conditions on $B,\eta$,

$$
B=aA+bP,\qquad \delta_i=\eta_i(a+b\delta_i),
\qquad \frac{1}{\eta_i}=a\frac{1}{\delta_i}+b.
\tag{2}
$$

The invertible case uses $B=aA$ and $b=0$. A known discount imposes $a+b\delta_i=1$. The affine formula on reciprocal discounts has **positive** slope by `scale_positive` in [Ordering](../lean/Ordering.lean), since both models must give the same strict ordering. The admissibility qualifications remain essential. Arbitrary affine parameters need not give positive technology or discounts below one.

### 5.4. Short panels

For $m\le n$ and cyclic $c$, the independent marginal vectors admit dual coordinate functionals $f_s$ satisfying $f_s q(d)=1$ at $d=s$ and zero at the other types. [Interpolation](../lean/Interpolation.lean) proves arbitrary assignments of values to those vectors extend to an endomorphism. In [ShortPanels](../lean/ShortPanels.lean), `local_freedom` constructs

$$
B(r)=A+\sum_{s\in S}\left(\frac{s}{r_s}-1\right)(Aq(s)) f_s .
$$

For **every** vector $r$ in an open neighborhood of the original type values, $B(r)$ is admissible and the same table is a Nash profile with discount $r_{\delta_i}$ at player $i$. Each calibrated coordinate can be held fixed. There is no local coupling constraint between the remaining discount changes on distinct types.

## 6. Exact identification and a test using only the table

The necessity arguments in [Obstructions](../lean/Obstructions.lean) show why counts alone can fail.

* If $W_S$ is proper, choose a nonzero linear functional vanishing on it and multiply by the nonzero vector $c$. The resulting rank-one map satisfies (1) even with every discount calibrated.
* If $m\le n$ and a type $s$ is uncalibrated, the other $m-1$ vectors span a proper subspace. Multiply a nonzero annihilating functional by $Aq(s)$ to obtain a direction satisfying (1).
* With no calibration, $D=A$ always works. With singular technology, cyclic $c$, more than one type and just one calibrated type $d$, the direction $D=P-dA$ works and is nonzero on every other type.

Combining these obstructions with the spanning and rigidity lemmas gives [Threshold](../lean/Threshold.lean) and [Identification](../lean/Identification.lean). In every row, cyclicity is required.

| Number of distinct types | Additional necessary and sufficient condition |
| --- | --- |
| $m<n$ | Identification is impossible |
| $m=n$ | All types are calibrated |
| $m>n$, invertible $A$ | At least one type is calibrated |
| $m>n$, singular $A$ | At least two distinct types are calibrated |

The meaning of the counts can be read directly from harvest rows by Section 3.3. The span of observed $q_i$ equals $W_S$. Once this span is full, the span of $p_i=\delta_i A q_i$ equals $\operatorname{range} A$ by positivity of discounts. This yields [the observable rank test](../lean/Observable.lean), `data_only`. Its right side uses only $X,c,L$. It diagnoses identification conditional on equilibrium generation. It does not certify consistency of an arbitrary table with the model.

## 7. How extra information breaks the ambiguity

### 7.1. Linear measurements

Suppose an additional experiment observes $F(A)$ for a known linear map from technologies into a real vector space. By `detects_iff` in [Measurements](../lean/Measurements.lean), identification becomes exactly the absence of a nonzero $D$ satisfying (1) and $F(D)=0$. The local family in Section 4 preserves this equality identically. For $m>n$ and cyclic $c$, this gives the following explicit criteria.

| Technology and calibration | Criterion with measurement |
| --- | --- |
| Invertible, no known discounts | $F(A)\ne0$ |
| Singular, no known discounts | $F(A)$ and $F(P)$ linearly independent |
| Singular, one known discount $d$ | $F(P)\ne d F(A)$ |

The singular criteria use any normalized functional from Section 5.3. The second row is stated as triviality of all two-term relations. The last row follows by imposing the homogeneous anchoring equation on the two-dimensional space of parallel differences.

### 7.2. The one invisible output direction

Fix output weights $z$. If an input log-survival perturbation is $w$, the weighted log-growth change is

$$
\langle z,A^\top w\rangle=\langle Az,w\rangle.
$$

The experiment observes the vector $Az$, equivalently the responses for a full set of input directions. With a singular cyclic technology, $m>n$ and one calibrated player $i$ of discount $d$, the exceptional case is $Pz=dAz$. Rearranging,

$$
(I-dA)z=f(z)c
\quad\Longleftrightarrow\quad z=f(z)q(d).
$$

Conversely every vector on this line satisfies the exceptional equation. Thus the blind line is observable before choosing the sensor. Theorem `sensor_iff` in [Shocks](../lean/Shocks.lean) identifies it as the line through the calibrated player's reconstructed $q_i$. Because every entry of $q_i$ is positive, any single-coordinate output works for $n\ge2$ (`single_output`). The observation includes responses across input directions for that one output.

### 7.3. Changing utility weights

Keep the players and discounts unchanged but change the common weight vector to $w>0$, with $w$ outside the line through $c$. In the second game the shadow for discount $d$ is $v=(I-dA)^{-1}w$. In the singular case $f(v)=f(w)$, hence

$$
Pv=dAv+w-f(w)c.
$$

For a first-panel alternative (2) to preserve this one new shadow at the same player's alternative discount $e$, we require $eBv=dAv$ and $d=e(a+bd)$. Subtraction gives $eb(w-f(w)c)=0$. Since $e>0$ and the weights are nonproportional, $b=0$. Invertible technology already has only the scale parameter.

[Reweight](../lean/Reweight.lean) formalizes this implication for one extra resolvent vector in `two_panels_scale`. One extra vector means the marginal vector is known, which requires residual information in addition to an individual harvest. The theorem `two_panels_identify` assumes a full second equilibrium table for the same players, the same discounts within each candidate model, and a single calibrated discount. That anchor forces $a=1$. The result needs cyclicity and more than $n$ distinct types only in the first game.

## 8. Instances and independent checks

### Lean witnesses

[Examples](../lean/Examples.lean) uses two stocks, weights $c=(1,2)$ in the order true, false, and three discounts $1/4,1/2,3/4$. Let $A$ have every entry $1/4$. It has strictly positive entries and row sums $1/2$, with equal rows. Since $Ac=(3/4,3/4)$ is independent of $c$, the pair is cyclic. The formal instance proves the following assertions simultaneously for the equilibrium table.

* The first discount alone does not identify the model.
* Knowing the first two discounts suffices.
* Knowing the first discount and the first output's complete growth response suffices.

Replacing $A$ by $A+I/4$ gives an invertible cyclic example with a sharp one-calibration threshold. Instead keeping $A$ and changing the weights to $(1,1)$ leaves an invariant line, so identification fails even with all discounts observed.

The type of players may be empty in the formal statements. There is then a unique empty proportional profile, and the input span is proper for $n>0$. With one stock, strict positivity makes singularity impossible. The ratio and logarithm lemmas always receive explicit positivity hypotheses. The selection defining `probe` is used on valid parameters through `probe_resolves`, which establishes existence there. No inference depends on its arbitrary fallback outside that domain.

### Computation outside the proof

Run [the standard-library Python script](../scripts/check.py) as shown in the [README](../README.md). It reconstructs the marginal values with exact rational elimination and forms a homogeneous system directly in matrix entries and reciprocal discount changes. Each type contributes the equations $Dq_i=t_i(q_i-c)$. Calibrations set the relevant $t_i$ to zero.

For 13 seeded panels with one through five stocks, 707 sample-size and anchor-set checks compare the nullity against the proposed counts. In the cyclic short panels the script tests $n(n-m)+m-k$. In rich cyclic panels it tests the nonnegative part of $1+\dim\ker A-k$. The script also finds three cyclic singular panels with identical shares after nontrivial anchored changes of technology and discounts. The exact checks include duplicate types, both sensor outcomes, a second preference vector and a noncyclic obstruction. The short-panel nullity count is a computational check. The Lean theorems state the interpolation, local realizability and exact identification criteria directly.

A separate floating-point simulation compares the actual discounted payoff difference with the tangent identity at 10,240 prefixes. It includes tiny residuals or tiny harvests whose logs decay like $-3^t$, evaluated in log coordinates, a single delayed deviation and seeded random paths. These experiments stress the terminal estimate. They play no role in the proof.

### Verification and limits

The [audit module](../lean/Audit.lean) prints definitions, checks all 152 named theorem statements and reports their axiom dependencies. The repository verifier compiles with warnings as errors and replays all modules in Lean's kernel. [Independent replay](../scripts/nanoda.py) exports the same theorem targets and checks their dependencies in Nanoda. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The conclusions concern exact proportional equilibrium observations, strictly interior elasticities, common known positive utility weights and geometric discounts in $(0,1)$. They do not address noisy inference, uniqueness among general feedback rules, negative cross effects, a varying technology across panels or empirical suitability for an actual fishery.
