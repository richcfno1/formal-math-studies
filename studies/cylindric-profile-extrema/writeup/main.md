# Coefficientwise order and sharp equality tests for periodic profile products

## 1. The optimization problem

Take a circular word with $k>0$ marked sites and $h>0$ holes. Its period has length $N=k+h$, which need not be minimal. Identify the marks with a support $W$ in $\{0,\ldots,N-1\}$. Define a spectrum by

$$
m_d(W)=\#\{x\in W:(x+d)\bmod N\notin W\}
\quad (0\le d<N),\qquad m_N(W)=1 .
$$

In particular, $m_0=0$. Define $C_W(n)$ to be the coefficient of $X^n$ in

$$
F_W(X)=\prod_{j\ge0}\prod_{d=1}^{N}(1-X^{jN+d})^{-m_d(W)}.
$$

A color here means one independent copy of an unrestricted part size. One period contributes $kh$ cross-color pairs and one additional part at $N$. Fixing $k,h$ preserves this total but leaves room to change the individual multiplicities dramatically.

[Alexei Borodin, *Periodic Schur process and cylindric partitions*, section 5, Proposition 5.1, pp. 40–42 of the preprint](https://arxiv.org/pdf/math/0601019#page=41) identifies this product with enumeration by norm of cylindric partitions of a prescribed marked profile. Take $W$ to be the support of his $B$ and the holes to be the support of $A$. The positive representative of $p-q$ contributes the distance from $q\in W$ to $p\notin W$. The remaining factor at every multiple of $N$ accounts for $m_N=1$. Our marks therefore mean all $B$-sites. Borodin also distinguishes a single such site as origin. His Comment 2 after the proposition explains why this distinction disappears from the product. For his example on p. 40 the support is $\{0,2,5\}$ at period seven. The spectrum including both indices $0$ and $N$ is $(0,3,1,2,2,1,3,1)$, checked by `source_example`.

The question formulated here asks for the extremal *individual coefficients*, including equality and the earliest degrees that detect extremizers. All formal results below start from the displayed product. Borodin's link to tableaux and the Schur process is external to the Lean proof.

### Results

Write $K$ for $k$ consecutive marks and $R$ for the marks at $\lfloor iN/k\rfloor$ with $0\le i<k$. Call a profile **packed** if it is one block of marks. Call it **balanced** if, at each fixed rank $r$, forward distances to the $r$-th next mark differ by at most one. Put $M=\lfloor N/2\rfloor$.

**Theorem A.** For all $n\ge0$,

$$
C_K(n)\le C_W(n)\le C_R(n).
$$

For $n\ge3$ the left equality is equivalent to packing. For $n\ge M-1$ the right equality is equivalent to balance, with the possible exception $2n=N$ and $\min(k,h)=2$ together. The inequality and equality theorems are `word_extrema`, `extremes`, `packed_test` and `maximum_test`.

**Sharpness.** At every $N\ge4$, take $k=2$ and marks at $0,M-1$. This profile is unbalanced. Its ties with the maximum are exactly the degrees

$$
n<M-1\qquad\text{or}\qquad 2n=N.
$$

For $N=4$ the packed and balanced products coincide in degree two. Thus even the exceptional isolated tie has to be retained. These constructions concern uniform bounds over the color counts. Some fixed choices of $k,h$ distinguish profiles earlier.

**Theorem B.** For two profiles $A,B$ of the same color counts, write $m=m(A)$, $l=m(B)$ and

$$
H_m(t)=\sum_{d=0}^{N}(t-d)_+m_d,\qquad D(t)=H_m(t)-H_l(t),
\qquad (u)_+=\max(u,0).
$$

If $D(t)\ge0$ for every integer $t\ge0$, then $C_A(n)\ge C_B(n)$ for every $n$. Moreover $C_A(n)=C_B(n)$ holds precisely when these three conditions hold.

1. $D(t)=0$ for $0\le t<n$.
2. $D(n+1)=0$.
3. $D(n)=0$ or $m_1=2$.

The Lean statements are `comparison` and `tie_test`. The conditions use the upper spectrum for $m_1$. They can be evaluated using just the finite word data. For $n>M$, equality for a comparable pair is equivalent to full spectrum equality.

**Theorem C.** For arbitrary pairs, with no sign assumption on $D$, equality in all degrees $0,\ldots,M-1$ is equivalent to equality of spectra, hence to equality of the whole generating series. The preceding two-mark example shows that shortening this prefix by one degree fails uniformly at every $N\ge4$.

Here is an illustration of why one needs to distinguish comparable and arbitrary pairs. At period ten the supports $\{0,5,7,8\}$ and $\{0,4,5,9\}$ have coefficient pairs $(3,2)$ in degree one and $(2685,2698)$ in degree eleven. Their relative order changes. This numerical illustration is reproduced by [the independent check](../scripts/check.py).

## 2. From cyclic supports to ranks

Choose increasing coordinates $x_i$ of successive marks, extended by $x_{i+k}=x_i+N$. Subtract the origin and write $x_i-x_0=i+p_i$. Then $p_0=0$, $p$ is nondecreasing and $p_{i+k}=p_i+h$. These are the fields of `Profile`. The rank-$r$ gap and arc are

$$
g_{ir}=p_{i+r}-p_i,\qquad d_{ir}=r+g_{ir}.
$$

For $0\le r<k$ we have $0\le g_{ir}\le h$ and $0\le d_{ir}<N$. At a fixed starting index $i$ the arcs increase strictly with $r$. Thus, among $k$ possible starting marks, the number with a hole at distance $d<N$ is

$$
m_d=k-\sum_{i,r<k}\mathbf 1_{\{d=d_{ir}\}} .
$$

The formalization verifies both representations in [CylWords](../lean/CylWords.lean). For any given support, sort its elements $w_0<\cdots<w_{k-1}$ and take $x_i=\lfloor i/k\rfloor N+w_{i\bmod k}$. Strict increase within a period follows from the ordering. At a period boundary it follows from the bound $w_j<N$. The observation that $x_i+d$ wraps at most once within the initial period proves the target test, `target`. This yields `word_realization`. In the other direction $x_i=i+p_i$ produces a support by taking the image of the first $k$ indices, giving `word_support`.

For a fixed rank we have the conservation law

$$
\sum_{i<k}g_{ir}=rh .
$$

Indeed, in the difference of the sums of $p_{i+r}$ and $p_i$, the $r$ terms leaving the sum are replaced by terms larger by $h$. Define the rank cost

$$
J_A(r,t)=\sum_{i<k}(t-d_{ir})_+ .
$$

Double counting yields `spectral_identity`,

$$
H_m(t)+\sum_{r<k}J_A(r,t)
=k\sum_{d<N}(t-d)_+ +(t-N)_+ .
$$

For $t\ge N$ each rank cost is $kt-rN$, so $D(t)=0$ there. Complementing an arc exchanges $r$ and $k-r$ and replaces $d$ by $N-d$. For $0\le t\le N$ summing $(t-d)_+-(d-t)_+=t-d$ gives

$$
J_A(r,t)+rN=J_A(k-r,N-t)+kt.
$$

With rank $k$ included at zero cost, reflection now permutes the ranks. Subtraction for two profiles and the spectral identity give $D(t)=D(N-t)$, proved in `mirror_pot`.

## 3. Hinge bounds and rigidity

For $u=(t-r)_+$ the rank cost is $\sum_i(u-g_{ir})_+$. Since each summand is at least $u-g_{ir}$ and at least zero,

$$
J_A(r,t)\ge (ku-rh)_+.
$$

Equality at a given integer $u$ fails precisely when some gap lies strictly below $u$ and another strictly above it. Thus equality at every threshold means that all gap values at this rank differ by at most one. The regular lift $p_i=\lfloor ih/k\rfloor$ achieves this condition simultaneously at every rank.

For the opposite direction use the chord bound

$$
h(u-g)_+ + \min(u,h)g\le hu \quad (0\le g\le h).
$$

It is an equality for $g=0,h$. At $u=1$ all interior integers give strict inequality. Consequently

$$
hJ_A(r,t)\le khu-\min(u,h)rh
$$

with equality for every threshold precisely when all gaps at this rank are endpoints. The packed lift $p_i=\lfloor i/k\rfloor h$ attains all these upper bounds. Requiring endpoint gaps at every rank is `Packed`. Looking at rank one and summing the adjacent gaps shows that all holes occur together. The single-mark case is automatic.

These rank inequalities and the spectral identity give $H_{m(K)}\le H_{m(A)}\le H_{m(R)}$ pointwise. If spectra agree at either extreme, then every rank inequality is an equality because all differences have the same sign. Conversely, equality of all rank costs recovers $H$ and hence the whole spectrum by the discrete curvature formula

$$
H_m(d+1)+H_m(d-1)=2H_m(d)+m_d .
$$

At $d=0$ read the negative argument as zero. These are `balanced_iff` and `packed_iff`.

The rank condition is related to the most-homogeneous sequences of [van Enter, Koivusalo and Miękisz, section 2, Theorem 2.7](https://arxiv.org/pdf/1906.12103#page=7). We use the finite periodic spacing condition directly. The obstacle remaining is a formal power series comparison. Even if a spectrum is larger in convex order, the unrestricted partition products of two arbitrary spectra can have coefficients of both signs in their difference.

## 4. Integral order and the power series comparison

For example, $(1,3)$ is a wider pair of sizes than $(2,2)$ and has the larger integrated multiplicities, yet its unrestricted partition series begins $1+X+X^2$ while the latter begins $1+2X^2$. The additional structure of the profile residues matters.

Write $P_a=(1-X^a)^{-1}$ for $a\ge1$ and $U=P_1$. All series in the proof live in $\mathbb Z[[X]]$. Write $P\succeq Q$ if $P-Q$ has nonnegative coefficients, and call $P$ good if $P\succeq1$. The proofs in [CylEuler](../lean/CylEuler.lean) and [CylBlocks](../lean/CylBlocks.lean) keep track of an explicit lower summand in each comparison.

### 4.1. The local identity

For $1\le a<b$ a common denominator gives

$$
U^2(P_aP_{b+1}-P_{a+1}P_b)
=X^aP_aP_{a+1}P_bP_{b+1}
\sum_{i=0}^{b-a-1}X^i .
$$

Indeed, the difference of cross-multiplied numerators is $X^a(1-X)(1-X^{b-a})$. Two available unit colors cancel the two factors of $1-X$. The result dominates $X^aP_aP_{a+1}$. At $a=1,b=2$ only one outside unit color is needed, since $P_a$ supplies the other one. Precisely,

$$
U(P_1P_3-P_2^2)=X P_2^2P_3 .
$$

This identity supplies the lower bound in `spread_seed`. It handles the profile whose only unit color comes from a single block.

### 4.2. Periodic repetitions and truncation

For a cutoff $L\ge0$ write

$$
R_d=\prod_{j=0}^{L}P_{d+jN}=P_d T_d,\qquad
E_L(m)=\prod_{d=1}^{N}R_d^{m_d}.
$$

Apply the local identity with sizes shifted by $jN$. Telescoping a difference of products shows

$$
U^2(T_aT_{b+1}-T_{a+1}T_b)\succeq0.
$$

At each stage the same two unit factors multiply a single difference, with all other factors good. To compare the full rows, split their difference as

$$
(P_aP_{b+1}-P_{a+1}P_b)T_{a+1}T_b+
P_aP_{b+1}(T_aT_{b+1}-T_{a+1}T_b).
$$

For the ordinary shift two external unit factors suffice. For the exceptional shift apply the one-unit identity to the first summand. The second summand already contains $P_1$, so it needs just one more. The retained lower summands are respectively $X^aP_aP_{a+1}$ and $XP_2P_3$.

In Lean, `part d` is defined by the divisibility indicator for each coefficient. `part_inverse` proves the inverse identity for $d>0$. The implementation indexes $0,\ldots,N$ with exponent zero at the artificial index zero. `count` uses cutoff $L=n$ for degree $n$. By `stable` any cutoff with $n\le (L+1)N$ gives the same coefficient, since the next positive size is at least $(L+1)N+1$. This handles the infinite product with no convergence assumption.

### 4.3. Comparing arbitrary integral spectra

Suppose $H_m\ge H_l$, the two potentials agree at and beyond $N$, $m_0=l_0=0$ and $l_1\ge2$. For a nonzero difference $D$ take the first component of $\{D>0\}$, say the integers $a+1,\ldots,b$. Then $0<a<b<N$. The curvature formula at $a,b+1$ implies $m_a,m_{b+1}>0$. Remove one part of each of these sizes and replace them with $a+1,b$, calling the resulting spectrum $w$. Their changes cancel outside this component, and

$$
H_w(t)=H_m(t)-\mathbf 1_{\{a<t\le b\}} .
$$

Thus $H_w\ge H_l$ and $\sum_{t=0}^N H_w(t)$ is strictly smaller. Neither replacement has size one. Since $H_w(2)=w_1\ge l_1$, there are at least two unused unit colors. The periodic comparison therefore gives

$$
E_L(m)-E_L(w)\succeq X^aP_aP_{a+1}.
$$

Induction on the integer potential sum proves $E_L(m)\succeq E_L(l)$. This is `compare_two`. Intermediate spectra need not be realized by profiles.

For two different comparable profile spectra, the upper profile cannot be packed, by the lower extremal bound already proved. Necessarily $k,h\ge2$ because every profile with just one site of one color is packed. Here $m_1$ counts positive adjacent gaps, so $m_1\ge2$. If $l_1<2$, the lower profile is packed. Then $l_1=1,l_2=2$. Replace the two twos by a one and a three. The only increase of the lower potential is by one at $t=2$, where the upper potential has room. The exceptional identity compares this step. The remaining comparison now falls under `compare_two`. This proves `compare_one` and completes the coefficientwise order theorem.

## 5. Filling the positive coefficients

The initial summand $X^aP_aP_{a+1}$ ensures strictness at degree $a$ and at sufficiently large degrees. To locate the last possible tie, one must control its gaps when $a$ is large. Two observations supply all missing offsets from two onward.

### 5.1. A period obstruction

Suppose $m_d=0$ for some $0<d<N$. Shifting by $d$ sends each mark to a mark. Let $f(i)$ be the number of ranks advanced, so $x_{i+f(i)}=x_i+d$. As $i$ increases by one the target index increases strictly, hence $f(i+1)\ge f(i)$. Periodicity forces a constant rank $r>0$. Summing the arc lengths gives $kd=rN$.

The indicator $z_i$ that a nonempty gap follows mark $i$ has both periods $r$ and $k$. Counting in a block of length $kr$ gives

$$
r m_1=k\sum_{i<r} z_i\ge k .
$$

The right sum is positive because at least one hole occurs. Combining the equalities gives

$$
m_d=0\quad\Longrightarrow\quad N\le d\,m_1 .
$$

This is `period_bound`. In particular a profile with exactly two unit colors and $N\ge8$ has colors of sizes two and three.

### 5.2. A strict hinge forces strictness one degree later

If $D(t)>0$ and $a+1$ is the first strict threshold, then $a+1\le t$ and $2(a+1)\le N$ by reflection. Consider the first move of the integral comparison.

* In the exceptional one-unit case the difference dominates $XP_2P_3$, strictly positive in every degree at least three. Also $t\ge2$.
* For $a=1,2$ the ordinary summand $X^aP_aP_{a+1}$ is positive in every degree at least $a+2$.
* For $a\ge3$ and $m_1\ge3$, an extra unit color survives the comparison, so we have positivity at every degree from $a$ on.
* For $a\ge3$ and $m_1=2$, the short-threshold inequality gives $N\ge8$. A part of size two is left over, and a part of size three is also available. When $a=3$ use the $P_a$ factor in the retained summand itself. Thus the difference dominates $X^aP_2P_3$.

The last case uses `spare_pair` to factor the unused colors out of both products before applying the local identity. The elementary positivity bound `consecutive_parts` represents each $s\ge b(b-1)$ as $b(q-r)+(b+1)r$ for $q=\lfloor s/b\rfloor$ and $r=s\bmod b$. Here $q\ge r$. In particular $P_2P_3$ fills every offset at least two.

The rest of the comparison contributes nonnegative coefficients. Therefore

$$
D(t)>0,\quad n>t\quad\Longrightarrow\quad C_A(n)>C_B(n).
$$

This is `strict_hinge`. By reflection some strict threshold is at most $M$ whenever comparable spectra differ, proving `half_test`.

## 6. Local reconstruction and the exact tie rule

If $D(t)=0$ for $t<n$, the curvature identity shows the spectra agree at all $d<n-1$. When $n>N$ the spectra must then agree, by reflection and curvature. For $3\le n\le N$ the only possible changes through degree $n$ lie at $n-1$ and $n$. One part of size $n-1$ leaves room for just one unit part, and two such large parts cannot occur together. Consequently

$$
\begin{aligned}
C_A(n)-C_B(n)
&=(m_n-l_n)+m_1(m_{n-1}-l_{n-1})\\
&=D(n+1)+(m_1-2)D(n).
\end{aligned}
$$

Here $m_1=l_1$. The argument in `delta_local` uses exact coefficient identities for multiplying by successive unrestricted parts. In degree two there is a different formula since unit parts can repeat,

$$
2(C_A(2)-C_B(2))=2D(3)+(m_1+l_1-3)D(2).
$$

Indeed $C_A(2)=m_2+m_1(m_1+1)/2$. For different comparable spectra $m_1\ge2$ and $l_1\ge1$. Also $D(2)=m_1-l_1$. If $D(2)>0$ then $m_1+l_1=3$ is equivalent to $m_1=2$. Together with the trivial coefficients in degrees zero and one and `strict_hinge`, this proves the three conditions of Theorem B.

For Theorem C, the coefficient at the **first** changed size $d$ differs by exactly $m_d-l_d$, since all smaller sizes supply the same prefix and larger sizes are invisible. This is `first_change`. Induction gives equality of spectra below $M$ from equality of the prefix below $M$. Then $D(t)=0$ through $t=M$. Reflection and the affine tail extend this to every threshold. Curvature recovers every exponent. In particular the series determines the multiplicities, even though rotating a support already gives examples of different labeled words with the same series.

## 7. From the half-period test to sharp extrema

For a nonpacked profile compared against $K$, the potential difference is already positive at two. Thus `strict_hinge` gives the packed test in every degree $n\ge3$.

Now compare $R$ against an unbalanced $A$. Suppose they tie at $n\ge M-1$. There is some positive $D(t)$ with $t\le M$. By the tie rule, the only possibility is $t=n$ with $m_1(R)=2$. For $k\ge2$ the regular rank-one hinge gives

$$
m_1(R)=k-J_R(1,2)=k-(k-h)_+=\min(k,h).
$$

Thus only two geometries remain. In both, the middle potential $D(M)$ is strictly positive.

* If $k=2$, the two adjacent gaps sum to $h$ and differ by at least two. The smaller is below $\lfloor h/2\rfloor$, so its arc contributes positively to $J_A(1,M)$ while $J_R(1,M)=0$.
* If $h=2$, some rank has gaps zero and two. The arc with both holes, or the complement of the zero-gap arc, has rank at most $\lfloor k/2\rfloor$. Extend that arc to rank $s=\lfloor k/2\rfloor$ without losing either hole. At threshold $M=s+1$, one gap now exceeds one. Since the sum of these gaps is $2s\le k$, some gap is also below one. This forces a strict rank hinge.

If $n=M-1$, strict positivity at $M=n+1$ precludes the tie. If $n=M$ and $N$ is odd, reflection gives $D(M+1)=D(M)>0$, again precluding it. Degrees above $M$ already distinguish different comparable spectra. The only exception left is $2n=N$ and $\min(k,h)=2$. This proves `maximum_test`.

### Matching constructions

For $k=2$, $h\ge2$ the regular arcs have lengths $M,N-M$. Shorten the first by one and lengthen the second by one. The result has arc lengths $M-1,N-M+1$, hence fails balance. Its rank costs still agree with the regular ones through threshold $M-1$, so the tie rule gives equality for $n<M-1$. If $N$ is even, reflection yields $D(M+1)=D(M-1)=0$. Because the upper spectrum has two unit colors, the degree-$M$ coefficient ties as well. The test just proved excludes all other ties. See [CylSharp](../lean/CylSharp.lean).

For example, the regular and perturbed two-mark profiles of period eight have the following initial data.

| Quantity | Regular | Perturbed |
|---|---:|---:|
| Support | $\{0,4\}$ | $\{0,3\}$ |
| $(m_1,m_2,m_3,m_4)$ | $(2,2,2,0)$ | $(2,2,1,2)$ |
| $(C(0),C(1),C(2),C(3),C(4))$ | $(1,2,5,10,18)$ | $(1,2,5,9,18)$ |

At degree three the regular series gains one part. At degree four this gain can be paired with either unit color, exactly offset by the other profile's two parts of size four. At every higher degree the regular coefficient is strictly larger.

## 8. Checks and interpretation

The Lean code uses natural subtraction for the positive part in $H_m$ and $J_A$. It proves bounds before interpreting any subtraction as an ordinary integer difference. In particular, `hit_unique` and `hits_bound` justify subtracting hits from $k$. The signed potential difference `delta` and all power series coefficients use $\mathbb Z$. All divisions by the number of marks in the distinguished constructions require a positive denominator. When $k=1$ or $h=1$, all profiles are packed and balanced. The inequalities cover $n=0$ with coefficient one. There are no numerical cutoffs on $k,h$ or $n$ in the main inequalities.

An independent finite test uses [scripts/check.py](../scripts/check.py). It computes spectra by direct translations and expands part colors by the ordinary partition recurrence. For every period from two through fourteen, every nonconstant support containing zero and every degree through sixty, it checks both bounds and the rigidity ranges. It also groups supports by spectrum, checks prefix inversion and tests the complete tie criterion on every distinct comparable pair in each class of fixed period and color counts. The run covered 16,369 supports, 1,492 spectra counted within their color classes and 32,529 ordered comparable pairs with unequal spectra. These tests are outside the formal argument.

[Han and Xiong, *Some useful theorems for asymptotic formulas and their applications to skew plane partitions and cylindric partitions*, Lemma 4.1 and Theorem 4.2](https://arxiv.org/pdf/1707.04907#page=13) give a residue formulation and an asymptotic formula. The finite-degree comparison here requires positivity before taking any asymptotic limit. Prior work on most-homogeneous sequences provides context for the balanced geometry. The literature search found no matching coefficient theorem, but coverage is incomplete. The metadata records access limitations. The Lean audit establishes the stated results for the formal products and makes no determination of historical priority.
