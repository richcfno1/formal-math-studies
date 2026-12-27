# Restricted images of commutators

## Questions

An unconstrained commutator on triangular matrices can use the diagonal entries as variables. Holding both diagonal functions fixed changes the problem, particularly over small fields.

1. For which prescribed pairs does every strict incidence matrix occur, and how many lifts does each have?
2. If the two exterior levels have the same scalar diagonal pair, which targets survive the obstruction? Can the different lifts be classified?
3. How much can be repaired by varying one corner, or by adding further constrained summands?

Throughout $F$ is any field. All dimensions and ranks are finite. Write $rA$ for the rank of a linear map $A$ and use juxtaposition for composition, with the rightmost map applied first. Zero-dimensional spaces are allowed.

## The separation principle

An incidence matrix on a finite poset $I$ is zero outside $i\le j$. A strict matrix is zero outside $i<j$. Write $a,b$ for the prescribed diagonal functions of $A,B$. Every commutator $[A,B]=AB-BA$ has strict support.

**Theorem** (`onto_iff`). Every strict matrix occurs exactly when

$$
i<j\ \Longrightarrow\ (a_i,b_i)\ne(a_j,b_j).
$$

### The forbidden matrix unit

Suppose a vertex $j$ has an earlier vertex with the same pair. Choose $i$ maximal among such earlier vertices. Subtract $a_j,b_j$ times the identity from the two operands. Their commutator is unchanged and both diagonal entries vanish at $i$ and $j$. At every $i<k<j$ at least one of $A_{kk},B_{kk}$ is nonzero.

Suppose $[A,B]=E_{ij}$. On the open interval choose at each $k$ a row from an operand with nonzero diagonal there. Use rows of the identity elsewhere. The resulting incidence matrix is invertible. Indeed at a maximal nonzero position of a kernel vector only the diagonal could contribute, a contradiction. Solve this operator against $e_j$ to obtain $v$. Then $v_j=1$, the support lies below $j$, and the chosen rows annihilate $v$ on the open interval.

Let $p=Av,q=Bv$. The commutator assumption gives $Aq-Bp=e_i$. If either $p$ or $q$ were nonzero somewhere strictly above $i$, choose a maximal such $k$. It must lie below $j$, and $k=j$ is impossible by the zero diagonals. At $i<k<j$ the equation reduces to

$$
A_{kk}q_k-B_{kk}p_k=0.
$$

The chosen row kills one of $p_k,q_k$ and supplies a nonzero coefficient for the other, so both vanish. This contradiction shows that all coordinates above $i$ vanish. At $i$ the zero diagonals now force $0=1$. This proves the obstruction (`lift_last`, `collision`). Incomparable pairs create no such obstruction.

### Synthesis and exact multiplicities

Use the size of the principal down-set of $i$ as its position. Process strict comparable pairs in increasing difference of positions. At $(i,j)$ the equation for a target $Z$ becomes

$$
(a_i-a_j)B_{ij}-(b_i-b_j)A_{ij}
= Z_{ij}-\sum_{i<k<j}A_{ik}B_{kj}+\sum_{i<k<j}B_{ik}A_{kj}.
$$

The right side is already determined. If $a_i\ne a_j$, assign $A_{ij}$ freely and solve for $B_{ij}$. Otherwise assign $B_{ij}$ freely and solve for $A_{ij}$. An update at a fixed position difference cannot affect another equation of the same difference. Induction also gives uniqueness once all free entries are specified.

Consequently each solution set is in bijection with $F^e$, for $e$ the number of strict comparable pairs. This is a bijection of sets. The theorem `solution_count` uses `Nat.card` with its ordinary counting interpretation over finite fields.

If diagonal pairs must belong to a finite palette $T\subseteq F^2$, universality is achievable exactly when all chains have size at most $|T|$. Necessity follows by injectivity along chains. For sufficiency give each vertex the size of a longest chain strictly below it, starting at zero. These levels increase on comparable pairs and are smaller than $|T|$. Assign distinct palette entries to the levels. In particular the height threshold over a field of order $q$ is $q^2$ (`palette`, `field_threshold`).

## Two repeated end blocks

Let $X,U,Y$ be spaces and $n=\dim U$. Fix endomorphisms $A,B$ of $U$. On $Y\oplus U\oplus X$ consider

$$
\mathcal A=\begin{pmatrix}0&s&e\\0&A&c\\0&0&0\end{pmatrix},
\qquad
\mathcal B=\begin{pmatrix}0&t&f\\0&B&d\\0&0&0\end{pmatrix}.
$$

Adding a scalar multiple of the identity to either operand leaves the commutator unchanged (`scalar_shift`). Thus zero represents equal scalar values at the two ends of each operand with a corresponding shift of its middle block. All rectangular blocks are free.

Pack the possibly nonzero output into the map

$$
M:U\oplus X\longrightarrow U\oplus Y,\qquad
M=\begin{pmatrix}Z&T\\S&C\end{pmatrix}.
$$

The commutator sends $(y,u,x)$ to $((M(u,x))_2,(M(u,x))_1,0)$. Thus $C$ is the far corner. Let $i:U\to U\oplus X$ be inclusion, $P:U\oplus Y\to U$ projection, and set

$$
D=\binom{A}{B},\quad E=(-B\ \ A),\quad
\ell=r(Mi),\quad t_0=r(PM),\quad
\sigma=2n-rD-rE.
$$

Since $rD,rE\le n$, the subtraction is nonnegative. Multiplying the blocks gives

$$
M=RL,\qquad
L=\begin{pmatrix}A&c\\B&d\end{pmatrix},\qquad
R=\begin{pmatrix}-B&A\\-t&s\end{pmatrix}.
$$

The prescribed parts are $Li=D$, $PR=E$. Conversely every such pair comes from these blocks. The extreme corners $e,f$ have no effect (`block_product`, `fiber_pinned`).

**Image theorem** (`commutator_image`). The necessary and sufficient conditions are

$$
\begin{aligned}
Z&=[A,B],\\
\ker D&\subseteq\ker(Mi),\qquad \operatorname{im}(PM)\subseteq\operatorname{im} E,\\
rM&\le \ell+t_0+\sigma .
\end{aligned}
$$

For $D$ injective and $E$ onto, only the equality for $Z$ and $rM\le\ell+t_0$ remain. For a pure corner $S=T=Z=0$, the middle operators must commute and $rC\le\sigma$. If both vanish, the rank threshold is $2n$. If $A$ is the identity and $B$ is zero the threshold is zero. Both examples have the same prescribed inner commutator.

### A variable incidence middle

Suppose the middle operators vary over incidence matrices with prescribed pairs separating comparable vertices and avoiding the common exterior pair, normalized to $(0,0)$. Theorem `exterior_image` says that the exact conditions are strict incidence support of $Z$ and $rM\le\ell+t_0$.

Indeed $D$ is injective by the maximal-support argument for a common kernel vector. The row $E$ is onto because selecting at each column a column of $A$ or $B$ with nonzero diagonal there gives an invertible incidence matrix whose range is contained in $\operatorname{im} E$. This holds for every allowed realization of the middle. The separation theorem supplies one with the prescribed strict $Z$. It follows that a pure corner must vanish, regardless of its dimensions.

## A general prescribed-product theorem

The proof works more generally. In this section $X,Y$ denote the **entire** input and output spaces of $M$. Fix

$$
i:U\hookrightarrow X,\quad P:Y\twoheadrightarrow V,\quad
D:U\to W,\quad E:W\to V,\quad M:X\to Y.
$$

Only $i$ and $P$ are assumed injective and surjective respectively. Seek $L:X\to W$, $R:W\to Y$ with $Li=D$, $PR=E$, $RL=M$.

**Classification with specified kernel and image** (`singular_profile`). A solution with $\ker L=K$ and $\operatorname{im}R=J$ exists precisely when

$$
\begin{gathered}
ED=PMi,\qquad K\subseteq\ker M,\qquad i^{-1}K=\ker D,\\
\operatorname{im}M\subseteq J,\qquad PJ=\operatorname{im}E,\\
\dim X+\dim J\le\dim W+rM+\dim K .
\end{gathered}
$$

The last inequality is Sylvester's rank inequality for $RL$. The key is imposing $K,J$ simultaneously.

### Correcting the two factors

Given a linear map $H$, a subspace $S$ of its domain, $x\in\ker H$ outside $S$, and $y\notin\operatorname{im} H$, take a functional $\lambda$ vanishing on $S$ but nonzero on $x$. Then $H'(v)=H(v)+\lambda(v)y$ agrees with $H$ on $S$ and has strictly smaller kernel. No nonzero multiple of $y$ can cancel an image vector. This is `rank_bump`.

First assume $D$ injective and $E$ onto. Put $H=PM$. We have $K\cap iU=0$ and $PJ=V$. Choose a left inverse $\alpha$ of $i$ annihilating $K$, by taking a left inverse after quotienting by $K$. Choose a section $s$ of $E$. Start from

$$
L_0=D\alpha+s(H-Hi\alpha).
$$

It satisfies $L_0i=D$, $EL_0=H$ and $K\subseteq\ker L_0$. Choose such an $L$ of maximal rank. The dimension hypothesis implies

$$
\dim\ker H\le\dim K+\dim\ker E
$$

since $\dim J\ge\dim V+rM-r(PM)$ by applying $P$ on $J$ and on $\operatorname{im} M$. If $K$ were a proper subspace of $\ker L$, then $\ker E$ could not be contained in $\operatorname{im} L$. Otherwise restricting $E$ to $\operatorname{im} L$ would give $rL=rH+\dim\ker E$, too large. Pick $y\in\ker E$ outside $\operatorname{im}L$. There is also $x\in\ker L$ outside $iU+K$, since $D$ is injective. Correcting along $x,y$ with $S=iU+K$ contradicts maximality. Hence $\ker L=K$.

Choose a generalized inverse $s_L$ with $L s_L L=L$ and a section $g$ of $P$ taking values in $J$. Then

$$
R_0=M s_L+g(E-PM s_L)
$$

satisfies $R_0L=M$, $PR_0=E$ and has range in $J$. Choose a maximal-rank such $R$. If its range is smaller than $J$, subtract an image vector from any missing vector of $J$ to get $y\in J\cap\ker P$ outside $\operatorname{im}R$. This uses $PR=E$ onto. There must be an $x\in\ker R$ outside $\operatorname{im}L$. Otherwise $rL+rR=\dim W+rM$, contrary to the bound for $\dim J$. Correcting with $S=\operatorname{im}L$ gives the final contradiction.

### Singular prescribed pieces

Choose a section $a:\operatorname{im}D\to U$ of $D$ onto its image and a retraction $b:V\to\operatorname{im}E$ of the inclusion. Apply the previous result with $i'=ia$, $D'$ the inclusion of $\operatorname{im}D$ into $W$, $P'=bP$ and $E'$ the corestriction of $E$. The conditions on $K,J$ give $i'(\operatorname{im}D)\cap K=0$ and $P'J=\operatorname{im}E$. For any solution with these exact kernel and image, $u-aDu\in\ker D$ implies $Li u=Du$, while $PRw$ belongs to $\operatorname{im}E$ and is determined by $bPRw$. This recovers both original prescriptions.

### Orbits

Two solutions are equivalent under a change $G$ of intermediate basis fixing the prescribed pieces if

$$
GD=D,\qquad EG=E,\qquad GL=L',\qquad R'G=R.
$$

They are equivalent exactly when $\ker L=\ker L'$ and $\operatorname{im}R=\operatorname{im}R'$ (`gauge_iff`). Necessity is immediate. For sufficiency identify $Lx$ with $L'x$ on the first image. Equal kernels make this an isomorphism onto the second image. Corestrict $R,R'$ to their common range. They agree along the prescribed identification since the products agree. The preceding left-factor construction extends the identification to an injective endomorphism $G$ of $W$ with $R'G=R$. The two corestrictions have equal kernel dimensions, as required for this extension. Finite dimension makes $G$ invertible. The pin equations force the remaining two equalities. This orbit relation concerns the factors, without the invisible exterior corner blocks.

### The full rank spectrum

The consistency conditions are

$$
ED=PMi,\qquad \ker D\subseteq\ker(Mi),\qquad
\operatorname{im}(PM)\subseteq\operatorname{im}E.
$$

Subject to them, the feasible integer pairs $a=rL,b=rR$ are exactly

$$
\begin{aligned}
rD+rM-r(Mi)&\le a\le \dim X-\dim\ker D,\\
rE+rM-r(PM)&\le b\le rE+\dim\ker P,\\
a+b&\le\dim W+rM .
\end{aligned}
$$

To see the first interval, $K$ must lie in $\ker M$ and meet $iU$ in exactly $i(\ker D)$. Its minimum dimension is $\dim\ker D$. Its maximum is obtained by adjoining a complement of $\ker M\cap iU$ within $\ker M$. Every intermediate dimension is possible by taking a partial complement. Subtract these dimensions from $\dim X$ to recover the first row. For the second interval, $J$ contains $\operatorname{im}M$ and satisfies $J+\ker P=P^{-1}(\operatorname{im}E)$. Starting at $\operatorname{im}M$, adjoin a complement of $\operatorname{im}M+\ker P$ in that preimage. This is a minimal choice, and enlarging up to the preimage gives all intermediate dimensions. These are `meet_fiber` and `join_fiber` in the relevant subspaces.

The two choices are independent up to the last dimension inequality. Thus `full_spectrum` gives exact simultaneous attainability. Substitution of the two lower endpoints proves that solutions exist exactly when the consistency conditions hold and

$$
rD+rE+rM\le\dim W+r(Mi)+r(PM).
$$

In particular both ranks can be minimized at once. Setting $W=U\oplus U$ and using the pinned pieces from the block multiplication proves the image theorem including singular middles.

## Repairing the far corner

Return to the block notation. Hold $Mi$ and $PM$ fixed, so only $C$ can change. Write $p=\dim X$ and $q=\dim Y$ for the two exterior dimensions and $m=rM$. Given an integer rank $a$ and nonnegative budget $k$, seek an attainable $N$ with these same boundaries, $rN=a$ and $r(M-N)\le k$.

**Theorem** (`attainable_rank`). The three consistency conditions must hold. Together with them, the following inequalities are necessary and sufficient,

$$
\ell+t_0-rZ\le a\le
\min(\ell+p,t_0+q,\ell+t_0+\sigma),
\qquad |m-a|\le k .
$$

The first lower bound comes from comparing $\operatorname{im}(Mi)\cap\ker P$ with $\operatorname{im} M\cap\ker P$. The first two upper bounds count the extra columns and rows. The third is the image theorem. The distance bound follows from subadditivity of rank.

To decrease rank while above the lower bound, choose $y\in\operatorname{im}M\cap\ker P$ outside $\operatorname{im}(Mi)$ and a functional $\lambda$ annihilating $\operatorname{im}(Mi)$ with $\lambda(y)=1$. Replace $M$ by $M-y\lambda M$. It loses exactly one rank and keeps both boundaries. To increase rank below both unconstrained upper bounds, there are $x\in\ker M$ outside $iU$ and $y\in\ker P$ outside $\operatorname{im}M$. Apply the rank-one correction with $S=iU$. This gains exactly one rank. Iteration and the rank triangle inequality realize each permitted rank at the least possible cost, over every field.

When no final rank is prescribed, failure of consistency cannot be repaired. Otherwise the exact cost is

$$
\max(0,m-\ell-t_0-\sigma).
$$

Theorem `repair_test` expresses this as a budget inequality, avoiding any ambiguity about subtraction of natural numbers.

## Sums with separately prescribed middles

For a finite family of middle pairs $(A_j,B_j)$ use one commutator per index, choosing all off-diagonal blocks independently. Define

$$
D_*u=(D_j u)_j,\qquad E_*((v_j)_j)=\sum_j E_jv_j .
$$

The sum of the packed outputs has a single factorization through the product of the intermediate spaces. Conversely, taking components of the first factor and restricting the second to each coordinate recovers the individual factorizations. Thus `many_test` uses the same consistency and capacity test with pins $D_*,E_*$ and dimension $2n$ times the number of indices. This argument works with empty index sets and in characteristics dividing the number of summands.

For $m>0$ repetitions of one pair with injective $D$ and surjective $E$, the stacked and summed pins retain those properties. The two conditions become

$$
Z=m[A,B],\qquad
2n+rM\le 2nm+\ell+t_0 .
$$

The first equality uses scalar addition in the field. The second is an ordinary integer inequality. For commuting middles and a pure corner of rank $s$, this gives $2n+s\le 2nm$. In `width_family` take $U=F$, $A=1,B=0$, and $C$ the identity on $F^s$. The permitted positive counts are exactly $2m\ge s+2$. In particular even these constant middle operators give unbounded minimum counts as the exterior dimensions grow.

## Background and verification

* I. G. Gargate and T. C. de Mello, [Theorem 4.3, p. 8 of the preprint](https://arxiv.org/pdf/2106.12726v1#page=8), [Israel Journal of Mathematics 252 (2022)](https://doi.org/10.1007/s11856-022-2350-2), characterize multilinear images over infinite fields for freely varying upper triangular inputs. Our questions impose diagonal or operator restrictions, including finite fields.
* Y. Tian and S. Cheng, [Theorems 2.4 and 2.5](https://nyjm.albany.edu/j/2003/9-18p.pdf), give classical extremal rank formulas for $A-BXC$. The one-corner rank endpoints have this background. The additional tests above concern representability by constrained commutators and optimal displacement from a given corner.
* S. Panja and S. Prasad, [The image of polynomials and Waring type problems on upper triangular matrix algebras](https://arxiv.org/abs/2206.08827), study freely varying triangular operands. Our sum problem retains each specified pair of middle maps.

The fixed-data questions are posed here. Related classical factorizations may give other proofs of individual steps. [Search notes](../metadata.json) record database limitations. Priority is unverified.

The [binary experiment](../scripts/check.py) encodes rows as bit masks. It exhausts all 341 pairs of prescribed diagonals on chains of sizes zero through four and computes the unrestricted output set by direct matrix multiplication. A second loop fixes five pairs of one- or two-dimensional middle operators and varies exterior dimensions from zero to two. It enumerates the free parts of both factors over the two-element field, storing each attained target and pair of ranks. All five choices have injective stack and surjective row. The script compares 19,065 indexed targets with the predicted image and the full rank spectrum. These checks are independent of the proofs. Singular pins, arbitrary posets and unbounded dimensions are covered by the [Lean development](../lean/Main.lean).
