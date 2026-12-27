# From partial measurements to a response theorem

## 1. The question

Fix finite-dimensional real spaces $P,Q$ and a set $A$ of modes. The measurements comprise $H:P\to Q$, a map $G_a:P\to Q$ per mode, a column $r\in Q$ and a row $\ell:P\to\mathbb R$. Every map in this study is linear. A fit consists of a finite-dimensional real state space $X$ and maps and ports satisfying

$$
H=KJ,\quad G_a=KT_aJ,\quad r=Kx,\quad \ell=yJ.
$$

Thus $J:P\to X$ supplies probe states, $K:X\to Q$ reads them, $T_a$ acts on the state, and $x\in X$ and $y:X\to\mathbb R$ form the private pair. There are no restrictions on the kernel of $J$, the range of $K$, the norms of these maps or the spectrum of a mode. Write $w$ in chronological order in this text, so for $w=a_1\ldots a_n$ the operator is $T_{a_n}\cdots T_{a_1}$. In Lean, the head of the list is the last applied mode. The empty word acts as the identity.

**Problem.** Among all fits of least dimension, when does the record determine every scalar $yT_w x$ through length $n$? Describe the first possible failure, bound how long the test needs to run, and quantify the effect of changing the data.

The two private ports are essential. Even perfect agreement of the four measured blocks can leave their joint response arbitrary. For instance, append a private one-dimensional summand invisible to both common probes. Its initial state and readout can already change the empty-word answer freely. The order restriction rules out that automatic source of ambiguity.

See [`Record`, `Model`, `observe` and `answer`](../lean/Ports.lean) and [`identified` and `freeWord`](../lean/Transport.lean).

## 2. Least order and equality

Write

$$
N=\ker H\cap\bigcap_a\ker G_a\cap\ker\ell,\qquad
C=\operatorname{im}H+\sum_a\operatorname{im}G_a+\operatorname{span}(r).
$$

Set $R=P/N$, $h=\operatorname{rank}H$, and $d=\dim R+\dim C-h$.

**Theorem 1.** Every record has a fit of dimension $d$. Every fit has dimension at least $d$. Equality holds exactly when

$$
\ker J=N,\qquad \operatorname{im}K=C,\qquad \ker K\subseteq\operatorname{im}J.
$$

For the lower bound put $U=\operatorname{im}J$ and $V=\ker K$. The identity $h+\dim(U\cap V)=\dim U$ is rank-nullity on $U$. Consequently

$$
\dim X+h=\dim\operatorname{im}K+\dim U+\dim V-\dim(U\cap V).
$$

Use $C\subseteq\operatorname{im}K$ and $\ker J\subseteq N$. Equality requires equality in all three comparisons.

To attain the bound, factor the data through $R$ and into $C$, using bars for induced maps. Choose a complement $Y$ of $\operatorname{im}\bar H$ in $C$. On $X=R\oplus Y$ take

$$
Jp=([p],0),\quad K(u,v)=\bar H u+v,\quad y(u,v)=\bar\ell u.
$$

The corestriction $K:X\to C$ is onto. Choose a linear section $\sigma:C\to X$. Then $T_a(u,v)=\sigma\bar G_a u$ and $x=\sigma r$ fit the remaining blocks. Independence of the summands in $C$ forces $\ker K\subseteq U$. This construction handles rank zero, empty mode sets and inconsistent-looking shifts without a separate convention.

See [`dimension_bound` and `tight_iff`](../lean/Ports.lean), [`build_fits`, `build_tight` and `attain`](../lean/Assemble.lean), and [`least_dimension`](../lean/Main.lean).

## 3. Transport and failure

Fix any least-order reference. For $Z\subseteq X$ a subspace, define $\Gamma Z=Z+\sum_a T_a Z$. Use the two filtrations

$$
S_i=\Gamma^i(V+\operatorname{span}(x)),\qquad E_i=\Gamma^i V.
$$

Equivalently $S_i$ is spanned by $T_w(x+v)$ with $v\in V$ and $|w|\le i$, and $E_i$ is spanned by $T_wv$. This follows by induction and subtraction. In particular $E_i\subseteq S_i$.

**Theorem 2.** The private answers through length $n$ are determined precisely when

$$
S_n\subseteq U,\qquad E_n\subseteq\ker y.
$$

If either inclusion fails, some one word of length at most $n$ attains every real answer, keeping $J,K$ and all $T_a$ fixed in the chosen reference.

*Transport.* Compare with a fit denoted by primes. Only $V'\subseteq U'$ is needed of the comparison fit. Suppose $u=Jq$ and $Ku=K'v'$. Then $v'-J'q\in V'$, so write that difference as $J't$. Since $Ht=0$, the probe $p=q+t$ satisfies $J'p=v'$ and $Jp-u\in V$. This is the lifting step.

Use it first for $x$ and $x'$. At each prefix of length $i$ we can choose a common probe $p_i$ for which $J'p_i$ is exactly the primed trajectory, and $Jp_i$ lies in $S_i$ and differs from the reference trajectory by an element of $E_i$. Indeed, the next reference trial state $T_aJp_i$ lies in $S_{i+1}\subseteq U$, and the two new probe outputs agree by $G_ap_i$. Lift again. The old error moves into $T_a E_i$, and the new correction is in $V$. At the final step the error vanishes under $y$. Both fits evaluate the same $\ell p_i$.

*Failure.* If $S_n$ escapes $U$, choose $T_w(x+v)$ outside $U$. Replace $x$ by $x+v$ and add to $y$ a multiple of a functional vanishing on $U$ and taking value one at that state. Both modifications preserve the record. If $E_n$ escapes $\ker y$, some $yT_wv\ne0$. Replacing $x$ by $x+cv$ reaches any target by solving one scalar equation. At the first failing length all shorter words agree, so a free word at that step has exactly that length. This conclusion concerns one word and allows the other answers of its length to vary with the fit.

See [`tower_le` and `possible_le`](../lean/Iterates.lean), [`align`, `transport`, `determined` and `obstruction`](../lean/Transport.lean), [`first_failure`](../lean/Decision.lean), and [`response_dichotomy`](../lean/Main.lean).

## 4. A decision using the data alone

Let $\Phi(W)=W+\sum_a G_a(H^{-1}W)$ for $W\subseteq Q$. Here inverse means preimage. Define

$$
B_i=\Phi^i\operatorname{span}(r),\qquad C_i=\Phi^i(0).
$$

**Theorem 3.** All answers through length $n$ are fixed if and only if

$$
B_n\subseteq\operatorname{im}H,\qquad H^{-1}C_n\subseteq\ker\ell.\tag{1}
$$

When $V\subseteq Z\subseteq U$, one has $J(H^{-1}KZ)=Z$ and $K(\Gamma Z)=\Phi(KZ)$. Also $KZ\subseteq\operatorname{im}H$ implies $Z\subseteq U$, since $V\subseteq U$. Induction identifies $B_n=KS_n$ as soon as either $B_n\subseteq\operatorname{im}H$ or $S_n\subseteq U$ holds. Monotonicity ensures all earlier steps remain inside their respective subspaces. Under this equivalent inclusion $E_n\subseteq U$, so $C_n=KE_n$ and $J(H^{-1}C_n)=E_n$. This gives (1) without constructing any state coordinates.

There is also a direct evaluation rule. Solve $Hp_0=r$, then $Hp_{i+1}=G_{a_{i+1}}p_i$. The first test ensures solvability for every choice so far. Two solutions at a given step differ by an element of $H^{-1}C_i$, by induction. The second test makes $\ell p_n$ independent of every choice. The transport proof supplies at least one such probe sequence tracking the reference exactly.

For finite $A$, a subspace can be represented by a basis. Gaussian elimination suffices for all images, preimages and inclusions. For an infinite mode set, (1) remains an algebraic criterion. Its use as an algorithm requires access to the indicated spans.

See [`data_lift`, `decision` and `identified_iff`](../lean/Decision.lean).

## 5. Optimal horizon and its exceptional case

**Theorem 4.** Success at $h+1$ implies success forever. Success at $h$ followed by failure at $h+1$ occurs exactly when

$$
r=0,\qquad\ell=0,\qquad C_h=\operatorname{im}H,\qquad
\exists a\quad\operatorname{im}G_a\not\subseteq\operatorname{im}H.
$$

In this exceptional case $\dim C_i=i$ for $0\le i\le h$. In particular either nonzero port shortens the universal horizon to $h$.

For the first assertion, both state filtrations start at or above $V$ and stay inside $U$ through $h+1$. Since $\dim U-\dim V=h$, each has a repeated term, and iteration makes every later term equal.

For the second, suppose (1) holds at $h$ and fails at $h+1$. If $B_h$ had stabilized, $C_h$ must grow at the next step. It would then have grown strictly in all $h$ preceding steps, forcing $C_h=\operatorname{im}H=B_h$. This contradicts the different growth behavior. So $B_h$ grows, and the same dimension count forces $\dim B_0=0$ and $B_h=\operatorname{im}H$. Now $r=0$, $B_i=C_i$ throughout, and the second test gives $\ell=0$. Applying $\Phi$ to $\operatorname{im}H$ proves the remaining condition. Conversely the four conditions immediately give success and then failure.

The horizon is attained at every rank. Use $P=Q=\mathbb R^{h+1}$, the left shift $H(v_0,\ldots,v_h)=(v_1,\ldots,v_h,0)$, a single mode $G=I$, and $\ell=0$. With $r=0$ both subspaces at step $n$ consist of vectors supported in indices below $n$. Failure starts at $h+1$. With $r=e_0$ the first subspace leads by one step, so failure starts at $h$, including the empty word when $h=0$.

See [`finite_test`](../lean/Iterates.lean), [`global_decision`](../lean/Decision.lean), [`flag` and `last_step_iff`](../lean/Delay.lean), [`shorter_horizon`](../lean/Main.lean) and [`delay_example`](../lean/SharpDelay.lean).

## 6. Directional transfer

Now compare arbitrary fits $L,R$ with possibly different records. Fix $w=a_1\ldots a_n$. Choose common input vectors $p_i$ and output functionals $q_i$ satisfying

$$
J_Lp_0=x_L,\quad J_Lp_{i+1}=T^L_{a_{i+1}}J_Lp_i,\quad
q_n K_R=y_R,\quad q_i K_R=q_{i+1}K_R T^R_{a_{i+1}}.
$$

Such choices exist when $S_n^L\subseteq U_L$ and $E_n^R\subseteq\ker y_R$. The left condition lifts every prefix. The right condition makes every suffix functional vanish on $\ker K_R$, so one can factor through $\operatorname{im}K_R$ and extend linearly to $Q$. In particular both conditions hold for least fits of records passing (1) through $n$.

**Theorem 5.** Write $\Delta$ for the left value minus the right value of a quantity. The exact difference is

$$
\Delta(yT_wx)=\Delta\ell\,p_n+q_0\Delta r+
\sum_{i=0}^{n-1}q_{i+1}\Delta G_{a_{i+1}}p_i-
\sum_{i=0}^{n}q_i\Delta H p_i.
$$

To check the signs, the left part of each shift term equals $q_{i+1}H_Lp_{i+1}$. The right part equals $q_iH_Rp_i$. The direct terms cancel these except for the two endpoints. The column and row terms finish the identity.

If all $2n+3$ signed terms have absolute value at most $\varepsilon$, then $|\Delta(yT_wx)|\le(2n+3)\varepsilon$. The assumption is about the chosen directions. Large coefficients in $p_i$ or $q_i$ can amplify small entry errors. This is a comparison of fits with a given trace.

For equality, take $P=Q=\mathbb R^2$, $X_L=X_R=\mathbb R$ with one identity step on each side. The left probes project to and include the first coordinate, and the right probes use the second. Take

$$
x_L=1,\quad y_L=(2n+2)\varepsilon,\quad x_R=-\varepsilon,\quad y_R=1,
$$

where scalar readouts act by multiplication. Both fits have least order and identify every length. Set $p_i=(1,(2i+1)\varepsilon)$ and $q_i=(2i\varepsilon,1)$. Each signed term equals $\varepsilon$, proving sharpness.

See [`Trace`, `transfer`, `has_defects` and `stability`](../lean/Sensitivity.lean), [`wire_minima`, `wire_defects` and `exact_error`](../lean/SharpError.lean), and [`comparable`](../lean/Main.lean).

## 7. An exact entrywise modulus in one dimension

Suppose all data are scalars, $H\ge s>0$, and $r,\ell,G_a\in[0,1]$. Every record has a least-order fit $J=1$, $K=H$, $x=r/H$, $y=\ell$, $T_a=G_a/H$. The response therefore equals

$$
\frac{r\ell\prod_{i=1}^n G_{a_i}}{H^{n+1}}.
$$

**Theorem 6.** For two such records with every absolute entry difference at most $0\le\varepsilon\le1$, the largest possible absolute response difference is

$$
\frac{1}{s^{n+1}}-\frac{(1-\varepsilon)^{n+2}}{(s+\varepsilon)^{n+1}}.
$$

Scale the responses by $s^{n+1}$. Their products now contain $n+2$ numerator entries and $n+1$ copies of $s/H$, all in $[0,1]$. Corresponding numerator entries differ by at most $\varepsilon$. The pivot factors differ by at most $1-s/(s+\varepsilon)$, as $s/u-s/(u+\varepsilon)$ decreases for $u\ge s$.

For $a,b,c,d\in[0,1]$ with $|a-b|\le1-t$ and $|c-d|\le1-u$ and $t,u\ge0$, one has $|ac-bd|\le1-tu$. Indeed if $c\ge d$, use

$$
ac-bd\le(c-d)+d(1-t)=c(1-t)+t(c-d)\le1-tu.
$$

If $c<d$, use $ac-bd\le d(a-b)\le1-t$. Exchange sides for the other direction. Iteration proves the claimed bound. Equality holds when one record has pivot $s$ and all numerator entries one, the other pivot $s+\varepsilon$ and all numerator entries $1-\varepsilon$. This works for repeated modes and the empty word.

See [`scalar_observed`, `close_mul`, `scalar_bound` and `scalar_sharp`](../lean/Scalar.lean).

## 8. Literature and scope

[Petreczky and van Schuppen, 2010, Section 6 and Theorem 4](https://arxiv.org/pdf/1010.5160#page=29) obtain isomorphism of minimal partial realizations under a rank condition on Hankel truncations. The present data specify direct and shifted rectangular blocks together with two private margins. The determination theorem compares just the private responses and still applies when internal maps can vary.

After choosing bases and exchanging block rows, the order formula is the two-block instance of the triangular minimum-rank formula recalled by [Woerdeman, Theorem 2.2](https://arxiv.org/pdf/math/0608130#page=3). For finitely many modes, the completed matrix would have first block row $[H\ \ G_{a_1}\ \ \cdots\ \ r]$ and first block column stacking $H$, all $G_a$, and $\ell$. The remaining rectangle is free. The proof above also factors all the shifted blocks through common probes and constructs actual mode operators.

The proposed contribution is the data-only dichotomy with a sharp exceptional horizon, together with the signed comparison and exact error bounds. No claim of priority is made. The literature search and limits are recorded in [metadata](../metadata.json). The proofs do not address generic parameter recovery, internal similarity, numerical rank decisions, or stability with unrestricted scalar pivots near zero.

The [independent rational checks](../scripts/check.py) use ordinary matrices and count forward products in chronological order. The extra scalar check evaluates a near-equality family $1+\varepsilon-(1-2\varepsilon)^{n+1}$ against its linear upper and quadratic lower estimates on a dyadic grid. The exact equality family in Theorem 5 suffices for sharpness.
