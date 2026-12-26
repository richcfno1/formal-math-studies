# When Birkhoff contraction is multiplicative

## 1. Three questions about a product

Suppose $A_1,\ldots,A_m$ are strictly positive real matrices with compatible dimensions. Each index set is finite and nonempty. Define

$$
R(A)=\max_{i,j,k,l}\frac{A_{ik}A_{jl}}{A_{il}A_{jk}},
\qquad
\tau(A)=\frac{\sqrt{R(A)}-1}{\sqrt{R(A)}+1}.
$$

This is the finite formula for Birkhoff's contraction coefficient. [Cohen and Fausti, arXiv:2309.02413v2, Proposition 4.1, equation (25)](https://arxiv.org/pdf/2309.02413v2#page=16) take the minimum reciprocal ratio for square matrices. Their Theorem 2.6 gives a related hyperbolic contraction inequality. [Jones, Annals of Applied Probability 7 (1997), p. 774](https://doi.org/10.1214/aoap/1034801253) records the classical product bound

$$
\tau(A_1\cdots A_m)\leq \prod_{h=1}^m\tau(A_h).
$$

We use that bound as a starting point and ask three questions here.

1. Can one decide equality by inspecting only single factors and neighboring pairs?
2. When two factors nearly attain the bound, how closely must the extremizing rows and columns agree?
3. If we may insert a diagonal matrix between each pair of factors, what is the largest possible coefficient?

The results below answer all three. Lean takes the cross-ratio formula as the definition, extends it directly to rectangles and proves the product bound algebraically. The separate identification with the Lipschitz coefficient for Hilbert's projective metric belongs to the background literature. We assume the individual coefficients are positive in the equality and stability questions. A factor of coefficient zero already forces both sides of the product bound to vanish.

## 2. Equality is a local property

**Local criterion.** For $m\geq 2$ the product bound is an equality if and only if

- $\tau(A_h A_{h+1})=\tau(A_h)\tau(A_{h+1})$ for every $1\le h<m$, and
- $\operatorname{rank} A_h\le 2$ for $1<h<m$.

There is no rank restriction at either end. Each neighboring pair may initially have its own maximizing rectangle. The proof shows why the witnesses can be made compatible. See [`triple_criterion` and `chain_criterion`](../lean/Main.lean) and [`local_to_global`](../lean/Local.lean). The chain theorem allows any upper bounds $a_h\in(0,1)$ on the coefficients in place of their actual values. In that version equality is tested against the product of these bounds throughout.

### Two factors

Write $a=\tau(A)$ and $b=\tau(B)$. Choose two rows of $A$ and two columns of $B$. In a common intermediate index $t$ write

$$
\begin{aligned}
 A_{it}&=p u_t(1+a x_t),& A_{jt}&=u_t(1-a x_t),\\
 B_{tk}&=q v_t(1+b y_t),& B_{tl}&=v_t(1-b y_t).
\end{aligned}
$$

The scales $p,q,u_t,v_t$ are positive, and $|x_t|,|y_t|\le 1$. Such coordinates always exist. For the first pair take $p$ equal to the smallest ratio $A_{it}/A_{jt}$ times $(1+a)/(1-a)$. Then $A_{it}/(p A_{jt})$ lies between $(1-a)/(1+a)$ and its reciprocal. Their coordinates satisfy $2u_t=A_{it}/p+A_{jt}$ and $2u_t a x_t=A_{it}/p-A_{jt}$. The same argument applies to the columns. This is [`frame_exists`](../lean/Frames.lean).

With $z_t=u_tv_t$, equality holds at the chosen oriented rectangle precisely when

$$
x_t=y_t\in\{-1,1\}\quad\text{for all }t,
\qquad \sum_t z_t x_t=0.
$$

Thus every intermediate index must choose one of two common signs. The two classes have equal total weight. Section 3 proves this test by controlling the whole defect. It applies to any valid choice of coordinates for the selected pairs. [`product_equality`](../lean/Contraction.lean) quantifies over the choices of rows and columns.

### Three factors

Suppose $A,B,C$ have coefficients $a,b,c$. Equality first for $A(BC)$ selects a row pair of $A$ and a column pair of $BC$ with common signs $x_i$ and balance. Use the same two terminal columns to represent $C$ by scales $q,v_j$ and labels $y_j$.

Take two rows of $BC$ with opposite signs. Their cross ratio in the selected columns attains the full bound $bc$. Applying the two-factor test to $B,C$ forces $y$ to be a sign vector. It also fixes the relative scales of these two rows of $B$. Comparing all such pairs gives the single representation

$$
B_{ij}=w_i z_j(1+b x_i y_j),
\qquad \sum_i u_i w_i x_i=0,\qquad \sum_j z_j v_j y_j=0.
$$

Here $u$ is the scale for the row pair of $A$. The scales $w,z$ are positive. To see the consistency, fix an opposite pair. Every other row shares an opposite partner with one of these two. The already fixed partner determines the entire column scale. This is [`opposite_rows`](../lean/Corners.lean) followed by [`middle_shape`](../lean/Sandwich.lean). Conversely, summing across a balanced interface preserves the two signs and multiplies their coefficients. This gives [`exact_triple_iff`](../lean/Sandwich.lean).

The displayed middle matrix is the sum of two outer products. Consequently its rank is at most two. Equality at the two neighboring pairs also follows by regrouping the product.

**Why the converse works.** Start with separate maximizing rectangles for $AB$ and $BC$. From the first one, two columns of $B$ separate all rows into two nonempty classes with labels $x$. Rows in one class are proportional on those two columns, with scales $w_i$. Since the columns are independent, rank at most two forces this proportionality across every column. In Lean, [`same_rows`](../lean/RankTwo.lean) expands a vanishing three-by-three minor using one row of the other class.

The rows of $B$ selected by the second rectangle must therefore belong to opposite classes. Orient them as $i,j$ with $x_i=1$, $x_j=-1$, reversing both selected pairs of the second rectangle if needed. Their row scale ratio is $w_i/w_j$, because the selected columns of the first rectangle attain the two endpoint ratios. This calculation is [`compatible_scales`](../lean/Gluing.lean). Every row is now a scaled copy of one of those two rows. The two initial balance equations give exactly the two balances in the displayed representation. This proves the converse. Induct on the length of the product, treating the tail as a single third factor at each step. [`cascade_equality`](../lean/Cascade.lean) also records the resulting simultaneous representation using only the individual matrices.

### Powers and the first possible failure

For a strictly positive square matrix $D$ with $a=\tau(D)>0$, and any fixed $m\ge 3$, the following are equivalent.

1. $\tau(D^m)=a^m$.
2. $\tau(D^2)=a^2$ and $\operatorname{rank}D\le 2$.
3. Equality holds for every positive power.
4. For some positive $r,s$, a nonconstant sign vector $x$ and $\varepsilon\in\{-1,1\}$,

$$
D_{ij}=r_i s_j(1+\varepsilon a x_i x_j),
\qquad \sum_i s_i r_i x_i=0.
$$

For the last equivalence apply the three-factor description to $D^3$. The outer row pair also occurs inside the middle matrix. At each sign the upper and lower entry bounds force its row scale ratio and fix the column scales up to one constant. Hence the two signs of the middle matrix agree up to a global reversal. [`scales_forced` and `coherent_balanced`](../lean/Balance.lean) formalize this step. With $T=\sum_i s_i r_i$, direct multiplication gives

$$
(D^m)_{ij}=T^{m-1}r_i s_j(1+(\varepsilon a)^m x_i x_j).
$$

See [`power_entries`](../lean/Powers.lean) and [`power_criterion`](../lean/Main.lean).

The threshold three is necessary. Consider

$$
D=\begin{pmatrix}27&15&36\\15&75&20\\36&20&16\end{pmatrix}.
$$

The first two rows and columns use $p=q=3/5$, $u=v=(30,50,40)$, $x=y=(1,-1,1)$. Balance follows from $30^2+40^2=50^2$. Here $\tau(D)=1/2$ and $\tau(D^2)=1/4$, yet $\det D=-57600$. Thus every exponent at least three is strict. In dimensions at most two the rank condition is automatic, so this example has the smallest possible size. See [`square_only` and `small_dimension`](../lean/Examples.lean).


## 3. How close is a near extremizer?

For the selected rows and columns from Section 2, let $M=AB$ and write

$$
\begin{aligned}
T&=\sum_t z_t,& U&=\sum_t z_t x_t,& V&=\sum_t z_t y_t,& W&=\sum_t z_t x_t y_t,\\
e&=T-W,& d&=U-V,& c&=ab,& E&=\frac{2Te+(U+V)^2}{T^2}.
\end{aligned}
$$

The first part of the quantity $E$ measures disagreement with a common sign. The second measures imbalance. Let $E_*$ be the infimum of $E$ over every choice of row pair of $A$, column pair of $B$ and valid coordinates. Put $r=\tau(M)$, $\alpha=1-a^2$, $\beta=1-b^2$.

**Stability theorem.** The coefficient defect controls this quantity in both directions.

$$
\begin{aligned}
(c-r)\big((1-a)(1-b)\big)^2 &\le cE_*,\\
c\alpha\beta E_* &\le 4(c-r)\big((1+a)(1+b)\big)^2.
\end{aligned}
$$

In the second inequality we can replace $E_*$ by the actual $E$ of **any** valid coordinates at **any** maximizing oriented rectangle of $M$. Thus one can recover approximate signs by inspecting a maximizing rectangle, without optimizing over any additional parameters. The constants are independent of the dimensions. Uniform control up to the ends of the parameter interval is outside this statement. See [`quantitative_product`](../lean/Main.lean) and [`inverse_estimate`](../lean/Stability.lean).

### An identity for the slack

At the selected rectangle define

$$
G(s)=(1+s)^2 M_{il}M_{jk}-(1-s)^2 M_{ik}M_{jl}.
$$

This is [`gap`](../lean/Coefficient.lean). A matrix has coefficient at most $s\in[0,1)$ precisely when $G(s)\ge 0$ at every rectangle. The maximum cross ratio supplies a zero at the exact coefficient. Repeated indices are allowed.

Divide the four entries $M_{ik},M_{il},M_{jk},M_{jl}$ by $pq,p,q,1$ respectively. They become the four expressions

$$
T+\sigma a U+\rho b V+\sigma\rho c W
$$

for the corresponding signs $(\sigma,\rho)=(+,+),(+,-),(-,+),(-,-)$. Expanding $L=G(c)/(pq)$ gives

$$
\frac{L}{4c}
 =\alpha\beta(Te+UV)
 +a^2\beta(Te-Ud)
 +\alpha b^2(Te+Vd)
 +a^2b^2(e-d)(e+d).
$$

We have $|U|,|V|,|W|\le T$. The inequalities $(1-x_t)(1+y_t)\ge 0$ and $(1+x_t)(1-y_t)\ge 0$ give $|d|\le e$. In particular $d^2\le e^2\le 2Te$. The four weights in the identity sum to one. Each of the last three expressions they multiply lies in $[0,2Te]$. The first satisfies

$$
Te+UV=\frac{2Te+(U+V)^2}{4}+\frac{2Te-d^2}{4}.
$$

Consequently

$$
c\alpha\beta\, T^2 E\le L\le 4c\, T^2 E.
$$

See [`loss_identity` and `loss_bound`](../lean/Deficit.lean), [`product_loss`](../lean/Composition.lean) and [`loss_upper`](../lean/Reverse.lean).

Both coefficients of $2Te$ and $(U+V)^2$ in the lower bound are optimal for this inequality on moments. Take $T=1$ with constant $x=1,y=-1$ to make only the first term survive with equality. Take $x=y$ a common sign with unequal class weights to isolate the second. These are [`dispersion_sharp` and `imbalance_sharp`](../lean/Deficit.lean). This sharpness pertains to the moment inequality, which allows upper bounds on the individual coefficients. Sharpness of the two constants after passing to the infimum remains open here.

The lower bound proves $G(c)\ge 0$ for every rectangle. For $a,b>0$, vanishing forces $W=T$ and $U+V=0$. Since every $z_t>0$, the first identity implies $x_t y_t=1$ at every index, hence $x_t=y_t=\pm1$. The second identity is then exactly balance. Conversely these conditions give $L=0$. The case of a zero factor coefficient follows directly from proportional rows or columns. This completes the two-factor test and proves [`submultiplicative`](../lean/Contraction.lean).

### Passing from a rectangle to the coefficient

Subtract the slack at $r$ from the slack at $c$.

$$
G(c)-G(r)=(c-r)\big((2+c+r)M_{il}M_{jk}+(2-c-r)M_{ik}M_{jl}\big).
$$

The coefficients inside the parentheses are nonnegative and sum to four. Each product of matrix entries divided by $pq$ lies between $((1-a)(1-b)T)^2$ and $((1+a)(1+b)T)^2$. This follows by bounding each term in the original positive sums, as in [`product_cells`](../lean/Cells.lean). For any rectangle use $G(r)\ge 0$ with the upper bound for $L$. For a maximizing rectangle use $G(r)=0$ with the lower bound for $L$. Taking the infimum gives the stated theorem.

### Recovering signs

Round $x_t,y_t$ together to $s_t=1$ if $x_t+y_t\ge0$ and $s_t=-1$ otherwise. The elementary bound $2-|x_t+y_t|\le 2(1-x_t y_t)$ gives

$$
\begin{aligned}
\sum_t z_t\big(|x_t-s_t|+|y_t-s_t|\big)&\le 2e\le TE,\\
\left|2\sum_t z_t s_t\right|&\le TE+|U+V|.
\end{aligned}
$$

See [`rounding`](../lean/Weights.lean), [`energy_rounding` and `sign_imbalance`](../lean/Stability.lean). Since $|U+V|\le T\sqrt{E}$, the second line gives a normalized imbalance at most $(E+\sqrt{E})/2$. With $a,b$ held fixed, the mean rounding error at a maximizing rectangle is therefore at most a constant times $c-r$, and the imbalance is at most a constant times $\sqrt{c-r}$. These are weighted conclusions. An index with very small weight can still be far from an endpoint.

## 4. Exact optimization over inserted diagonal matrices

Let $I_0,\ldots,I_m$ be the successive index sets of a product, so $A_h$ has rows $I_{h-1}$ and columns $I_h$. Insert a diagonal matrix $D_h$ at every internal set. Assume that its diagonal entries are nonnegative with at least one positive. This ensures strict positivity of the output

$$
P=A_1D_1 A_2 D_2\cdots D_{m-1} A_m.
$$

Here the individual coefficients may vanish. A pair $s_h\in I_h^2$ chooses two indices, possibly equal. Write $A_h[s_{h-1},s_h]$ for the corresponding two-by-two submatrix.

**Optimization theorem.** Define

$$
\Lambda=\max_{s_0,\ldots,s_m}
       \prod_{h=1}^m \tau\big(A_h[s_{h-1},s_h]\big).
$$

Then $\Lambda$ is the maximum of $\tau(P)$. There is a maximizer with at most two positive diagonal entries in each $D_h$. If all diagonal entries must be strictly positive, the supremum remains $\Lambda$. Attainment may fail. See [`diagonal_optimization`](../lean/Main.lean).

A dynamic program evaluates the maximum. For a fixed terminal pair $s_m$, start with $F_m(r)=\tau(A_m[r,s_m])$ and work backwards by

$$
F_h(r)=\max_s \tau(A_h[r,s]) F_{h+1}(s).
$$

Finally maximize $F_1$ over the two exterior pairs. [`optimum`](../lean/Optimization.lean) uses this recursion. For computing the scalar value one may maximize over the terminal pair in the initialization, since multiplication by a nonnegative number preserves maxima. This gives a computation with at most $\sum_h |I_{h-1}|^2|I_h|^2$ evaluations of two-by-two coefficients.

### Why two intermediate indices suffice

Fix the two exterior pairs in a product $M=A\operatorname{diag}(d)B$. Orient them as $i,j,k,l$ so $G(r)=0$ for the coefficient $r$ of their submatrix. On the intermediate set form the two functions

$$
\begin{aligned}
f_h&=M_{jl}A_{ih}B_{hl}-M_{il}A_{jh}B_{hl},\\
g_h&=(1-r)^2 M_{jl}A_{ih}B_{hk}-(1+r)^2 M_{il}A_{jh}B_{hk}.
\end{aligned}
$$

Both have zero sum against $d$. We claim there is a new nonzero weight supported on at most two indices, against which $f$ sums to zero and $g$ sums to a nonnegative number.

It suffices to work on the positive support of $d$. An index with $f=0$ and $g\ge0$ works alone. Otherwise, $g<0$ wherever $f=0$, so $f$ must take both signs. Choose a positive $f_p$ maximizing $R=g_p/f_p$ among the positive values of $f$. For any $f_q<0$, weights $-f_q,f_p$ at $p,q$ cancel $f$. If their weighted $g$ is negative for every such $q$, then $g_q<Rf_q$ throughout the negative class. Throughout the rest of the support $g\le Rf$ by construction. This contradicts the two zero sums. See [`two_atoms`](../lean/PairReduction.lean).

Write $N$ for the output from these new weights. The first equation fixes $N_{il}/N_{jl}=M_{il}/M_{jl}$. The second inequality gives

$$
(1-r)^2 N_{ik}N_{jl}\ge (1+r)^2 N_{il}N_{jk}.
$$

Hence the new submatrix has coefficient at least $r$. This is [`pair_reduction`](../lean/Mixtures.lean). On a single intermediate index we can split its weight into two parts and repeat that index. The two-by-two product bound and invariance under positive column scaling now show

$$
\tau(M[u,v])\le\max_s \tau(A[u,s])\tau(B[s,v]).
$$

### Why every step is attainable

Conversely take any intermediate pair $s$ and restrict both matrices to the selected pairs. If the resulting two coefficients are positive, orient the outer rows and columns so that the shared labels are both $(1,-1)$. This works because a nonzero extremal rectangle of a two-by-two matrix necessarily uses both rows and both columns. Its ratios realize the two endpoints. With the scales from Section 2 take $d_t=1/(u_t v_t)$ at each intermediate position. The two weights in the balance equation are then equal. If a coefficient is zero, every positive choice already attains zero. See [`binary_optimum`](../lean/Binary.lean).

Set all other diagonal entries to zero and add weights at repeated indices. This realizes the desired product for the prescribed exterior pairs. [`window_upper` and `window_attained`](../lean/Window.lean) prove the two directions. The recurrence follows by induction. For each chosen intermediate pair first optimize the remaining tail with that pair at its input. Then use the two-factor construction with this realized tail as the second matrix. This order avoids imposing incompatible weights on any diagonal. [`path_optimum`](../lean/Optimization.lean) takes the maximum over the exterior pairs.

To approximate any such construction by strictly positive diagonals, add $\delta>0$ to every diagonal entry. Each output entry is continuous at $\delta=0$. For any nonnegative trial coefficient below the original value, some oriented rectangle has strictly negative slack. Continuity preserves the strict inequality for small $\delta$. This proves the claim about the supremum, including the immediate case $\Lambda=0$. See [`positive_approximation` and `positive_supremum`](../lean/Supremum.lean).

### A calculation where the improved bound matters

For the following four matrices, the individual maxima at consecutive factors cannot all use the same intermediate pairs.

$
\begin{pmatrix}49&49&1\\25&81&64\end{pmatrix},
\quad
\begin{pmatrix}49&25&64&36\\100&16&81&9\\25&9&4&100\end{pmatrix},
\quad
\begin{pmatrix}25&81&100\\9&25&4\\4&121&36\\64&81&4\end{pmatrix},
\quad
\begin{pmatrix}36&49\\36&100\\121&16\end{pmatrix}.
$

The [rational calculation](../scripts/check.py) gives the individual coefficients $51/61,7/8,11/13,43/67$. Their product is $168861/425048$. The optimal path, using indices starting at zero, can be chosen as

$
(0,1)\longrightarrow(1,2)\longrightarrow(2,3)\longrightarrow(0,2)\longrightarrow(0,1).
$

It gives $\Lambda=191807/682760$, about $0.281$ against the original bound of about $0.397$. One way to realize this path explicitly is to take zero weights off each selected pair and set the remaining two diagonal entries proportional to

$
\frac{1}{\sqrt{A_{it}A_{jt} B_{tk}B_{tl}}}
$

at every boundary between consecutive matrices $A$ and $B$, using the selected surrounding row and column pairs. Indeed $A_{it}A_{jt}=p(1-a^2)u_t^2$ and $B_{tk}B_{tl}=q(1-b^2)v_t^2$ on a nonzero two-by-two extremizer. The formula makes the two masses equal simultaneously at each boundary. The rank conditions from Section 2 are automatic on the restricted matrices. For this example the entries are squares, so all the diagonal weights and all the comparisons can be computed exactly with rational arithmetic.

### Attaining the full product bound

Suppose again that every individual coefficient is positive. The path optimum is always bounded by their product. A stricter question is whether positive diagonals can actually realize **that product**. For each adjacent pair ask for two rows and two columns whose coordinates from Section 2 have common signs taking both values. Omit the balance equation. This depends only on the original pair of matrices.

**Attainment test.** Strictly positive diagonal entries can realize $\prod_h\tau(A_h)$ if and only if all these adjacent tests hold and every interior factor has rank at most two.

For one pair, adjust the weight $u_t v_t$ to the number of indices of opposite sign by a positive diagonal entry. The two classes then carry identical total weight. Conversely any successful scaling must preserve the common signs when undone. This is [`tune_iff`](../lean/Scales.lean). Treat each diagonal as scaling the columns of the preceding factor. Such a scaling preserves rank and the cross ratios. In each adjacent test, the second factor's column scaling also scales the columns of the adjacent product, leaving its coefficient unchanged. Thus the choices decouple, and Section 2 gives the test for a chain. See [`tuning_test` and `path_le_budget`](../lean/Tuning.lean).

When $\Lambda$ is smaller than the full product, this last criterion leaves open the general characterization of positive attainment of $\Lambda$. Even when they coincide, the distinction between supremum and maximum matters. In the three copies of $D$ from Section 2 the first two indices, chosen at every stage, give $\Lambda=1/8$. Since $D$ has rank three, every choice of strictly positive diagonal entries gives a coefficient strictly below $1/8$. The supremum is a maximum as soon as zeros are permitted. The three claims appear together in [`unattained`](../lean/Nonattainment.lean).

## 5. Scope of verification

The proofs apply to arbitrary nonempty finite index types. The parameters stored with the individual matrices in [`Layer`](../lean/Cascade.lean) are upper bounds strictly between zero and one. Exact positive coefficients are allowed, and one can choose any positive bound below one for a factor of coefficient zero. Each step of the dynamic program uses the **actual** coefficient of each two-by-two submatrix. The bounds serve only to record admissibility and to formulate tests against a prescribed product.

Lean verifies the algebraic statements over the real numbers, including the existence of the sparse optimizers and the least upper bound for strictly positive diagonal entries. The operation count above is a reading of the recursion. The implementation uses finite maxima defined by choice. The independent [Python checks](../scripts/check.py) use rational arithmetic on instances whose relevant radicals can be eliminated or evaluated exactly. The [study overview](../README.md) gives the source context, verification instructions and limitations.
