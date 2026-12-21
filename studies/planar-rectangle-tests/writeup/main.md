# Reconstructing disjoint rectangles from collinear values

Can all one-dimensional placements determine the value at a triangle? In the class below the answer changes exactly at 40 edges. A pair with 41 edges also gives two intersection tables with the same output statistics. At every noncollinear placement the same table has the larger value.

## 1. The two pricing rules

Each entry $(i,j)$ in a finite list $L$ specifies a fresh block with $2^i$ left vertices, $2^j$ right vertices and all $2^{i+j}$ edges between them. Different blocks have disjoint vertex sets. Write $n_{ij}$ for the entry multiplicities and put

$$
P_L(u,v)=\sum_{i,j} n_{ij}u^i v^j,\qquad K_L=P_L(2,2).
$$

Thus $K_L$ counts edges. For a nonempty bipartite graph $E$, give each edge its own output basis vector and consider the tensor over $\mathbb C$

$$
T_E=\sum_{(x,y)\in E} e_x\otimes e_y\otimes e_{xy}.
$$

Let the input sites be $A,B$ and the output site be $C$. Use binary logarithms, $a=AC$, $b=BC$, $c=AB$ and the half-perimeter $d=(a+b+c)/2>0$. Set $u=2^{a/d}$ and $v=2^{b/d}$. The following two rules for a score $H$ on nonempty layouts suffice.

1. A singleton list $[(i,j)]$ has score $ia+jb$.
2. Under concatenation of two nonempty lists the quantities $2^{H/d}$ add.

To apply [*Arithmetic tensor geometry*, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L255), observe that a single rectangle has tensor

$$
\sum_{x=1}^{2^i}\sum_{y=1}^{2^j} e_x\otimes e_y\otimes e_{xy}.
$$

This is the product of two independent shared indices, with the two factors at $C$ grouped together. One index is shared along $AC$ and the other along $BC$. Their costs give rule 1. Across rectangles the spaces at **all three** sites decompose as direct sums, since an edge label also identifies its rectangle. Rule 2 follows by additivity of the normalized functional. Invertible local basis changes preserve the score by monotonicity in both directions. Thus every compatible planar spectral functional has these rules on the given tensors.

For the resulting layout score, induction on the blocks gives

$$
2^{H(L)/d}=P_L(u,v). \tag{1}
$$

In [Spectral.lean](../lean/Spectral.lean), `WireRules` records exactly these two scalar hypotheses and `evaluation` gives (1). Conversely $d\log P_L(u,v)$ on nonempty layouts satisfies the rules, so they are consistent even without importing tensor theory. The empty list has polynomial zero and needs no logarithmic score. The existence of a compatible system on all complex tensors is part of the cited ATG theorem.

## 2. A single strict ordering on every triangle

The middle site on a line determines the polynomial restriction.

| Middle site | Distance relation | Restriction |
| --- | --- | --- |
| $B$ | $a=b+c$ | $u=2$ |
| $A$ | $b=a+c$ | $v=2$ |
| $C$ | $c=a+b$ | $uv=2$ |

Take the positive and negative parts of the product of these three vanishing factors. In each layout add a common singleton, distinguished as the base edge. This gives

$$
\begin{aligned}
P_X &= 1+u^2v^2+2uv+4u+4v,\\
P_Y &= 9+2u^2v+2uv^2,\\
P_X-P_Y &= (u-2)(v-2)(uv-2).
\end{aligned} \tag{2}
$$

In a nondegenerate triangle, $a<d$ and $b<d$ while $a+b>d$. Therefore the first two factors in (2) are negative and the last is positive. Equation (1) and strict monotonicity give $H(X)>H(Y)$ for **every** such triangle. On every line the difference is zero. The scalar equality also covers coincident sites as long as $d>0$. Under a positive tensor power the normalized scores are raised to that power, so the logarithmic gap grows linearly.

The following counts include the base edge. The notation $rK_{p,q}$ means $r$ disjoint copies.

| Layout | Blocks besides the base edge | Left vertices | Right vertices | Edges |
| --- | --- | --- | --- | --- |
| $X$ | $K_{4,4}\sqcup 2K_{2,2}\sqcup4K_{2,1}\sqcup4K_{1,2}$ | 21 | 21 | 41 |
| $Y$ | $2K_{4,2}\sqcup2K_{2,4}\sqcup8K_{1,1}$ | 21 | 21 | 41 |

For the unit equilateral triangle put $t=2^{2/3}$. Since $t^3=4$, the normalized scores are $1+t^4+2t^2+8t$ and $9+4t^3=25$. Multiplying their binary logarithms by $3/2$ gives about $6.973431$ and $6.965784$ bits. Removing the base edge on both sides leaves a 40-edge pair with the same polynomial difference.

The factorization is a special case of the switching polynomials of Hajdu and Tijdeman, [*Algebraic aspects of emission tomography with absorption*](https://doi.org/10.1016/S0304-3975(02)00585-6), sections 2–3, [author copy](https://math.unideb.hu/sites/default/files/inline-files/emtom.pdf#page=3). The directions are $(1,0),(0,1),(1,1)$, each with absorption parameter 2. Their theorem describes the integer kernel of weighted line sums. Here the objective is the edge count $K_L$.

## 3. Why fewer edges determine the layout

Agreement on lines implies equality of the following three sets of quantities for all row indices $i$, column indices $j$ and signed offsets $k$.

$$
R_i=\sum_j 2^j n_{ij},\qquad C_j=\sum_i 2^i n_{ij},\qquad
D_k=\sum_{i-j=k}2^j n_{ij}.
$$

Indeed the three restrictions are $P(x,2),P(2,x),P(x,2/x)$ for $x=2^t$ with $0<t<1$. These agree for infinitely many distinct $x$. For the last restriction, multiply by $x^N$ before comparing polynomial coefficients. For each chosen $k$, the proof takes $N$ at least the largest second exponent in either list and at least $|k|$. Thus $i+N-j$ never truncates on the actual lists, and the sought coefficient has index $k+N\ge0$. The row data alone also determine $K=\sum_i 2^i R_i$.

Suppose both edge counts are below 64. Fix a cell $(i,j)$ of weight $w=2^{i+j}$. The margin $2^i R_i+2^j C_j$ counts its edges twice and each other edge at most once. If the first list contains one or more extra copies of this cell, its contribution alone is at least $2(n'_{ij}+1)w$, while the second margin is at most $K'+n'_{ij}w$. Equality forces $K'\ge 2w$. Swapping the lists proves agreement on every cell with $i+j\ge5$.

Cancel those common cells. The remaining difference polynomial has total degree at most four. For a short mathematical explanation, the two straight restrictions force factors $u-2$ and $v-2$. Substitution $v=2/u$ in the rational Laurent polynomial ring has kernel $(uv-2)$ because the quotient identifies $u^{-1}$ with $v/2$. These three irreducible factors are pairwise nonassociate. Their product has degree four, so the difference is a constant multiple of $Q$. Its coefficient of $u^2v^2$ makes the multiple an integer. Either sign of a nonzero multiple requires at least 40 edges per layout.

The Lean proof takes a finite route for the last step. It expands the 15 possible cells $i+j\le4$, applies the row, column and diagonal identities and the two strict edge budgets, and uses integer arithmetic to force equality of the $(2,2)$ counts and then all the other counts. This proves equality up to list permutation. If each layout ends with a designated singleton, remove it on both sides. Evaluations drop by one, so the corresponding sharp count is 41.

## 4. Two intersection tables and their integral bases

The following construction makes the distinguished edge useful. Start with the 40 edges other than the base edge as a ground set. On each side take the empty set and the incident edge set of every remaining vertex. Different nonempty rows on the same side are disjoint, so each family is intersection-closed. The intersection of two rows from opposite sides is either empty or the singleton carrying their common edge. Each nonempty output is attained by exactly one pair.

More generally let the row labelled $0$ at each input meet every opposite row in the empty output, also labelled $0$. The nonzero labels on the two sides form lists $A',B'$. Assume each nonempty output identifies a pair and write $z_{xy}$ for the output at $(x,y)$. Then

$$
T=\left(\sum_x e_x\right)\otimes\left(\sum_y e_y\right)\otimes e_0
   +\sum_{z_{xy}\ne 0} e_x\otimes e_y\otimes(e_{z_{xy}}-e_0). \tag{3}
$$

Indeed every pair first contributes $e_0$ in the output slot. At a nonempty entry the second term replaces that value by $e_{z_{xy}}$. On each input, replace the base vector by the sum of all basis vectors, keeping the others. At the output use $e_0$ and the vectors $e_z-e_0$ for $z\ne0$. Each change is invertible over the integers. In the new bases the first term is one isolated edge and the other terms are precisely the nonbase rectangles. This explains the additional singleton in (2).

[Change.lean](../lean/Change.lean) proves (3) by evaluating against arbitrary covectors $f,g,h$ over a commutative ring. The first change replaces $f(0)$ by $f(0)+\sum_{x\in A'} f(x)$, leaving all other coordinates fixed. The second has the same description for $g$. The third replaces $h(z)$ by $h(z)-h(0)$ for $z\ne0$. Reversing the signs gives the inverse maps. The code labels outputs by the bit masks in Section 5. Theorems `raw_to_edge` and `edge_to_raw` prove both trilinear identities, and `realized_forms` applies them to a certified table. Although the covectors are indexed by natural numbers, the formulas use only entries on the indicated finite supports. Evaluation at coordinate covectors recovers every coefficient.

## 5. Selecting actual rows in the 27th power

Consider the two chains

$$
F=(\{b\},\{b,c\},\{a,b,c\}),\qquad
G=(\{a\},\{a,c\},\{a,b,c\}).
$$

Here $a,b,c$ denote elements of a ground set. Powers use separate copies of that set at each position and take intersections coordinatewise. Encode the first two rows of either chain by bits $0,1$. Same-side intersection acts by AND. Across the two sides, only the pair $(1,1)$ gives $\{c\}$, and the other three pairs give the empty set. Thus the output mask is also the bitwise AND. The all-zero word is the base row on each side. Its set contains a copy of the first chain element at every position, and all its opposite-side outputs are empty.

For each nonbase block $(i,j)$ reserve $1+i+j$ private positions. In its own positions a left word has form $(1,s,1^j)$ and a right word has form $(1,1^i,t)$ for binary strings $s,t$ of lengths $i,j$. Put zeros outside these positions.

* Within a side, meeting words in a common block retains the marker and takes the AND of their free strings. Distinct blocks meet in the base word.
* Across sides, different blocks give the empty output. A common block gives $(1,s,t)$ on its own positions, so the output identifies the block and both rows.

The lengths are $5+2\cdot3+4\cdot2+4\cdot2=27$ for $X$ and $2\cdot4+2\cdot4+8=24$ for $Y$. Append three zero bits to the latter. The two tables have exactly the same entry patterns as the respective incidence constructions of Section 4, up to relabelling. This realizes both as subfamilies of $F^{27},G^{27}$ while preserving intersection closure.

[Tables.lean](../lean/Tables.lean) uses element weights $1,2,4$ for $a,b,c$, so the two chain segments have masks $2,6$ and $1,5$. Theorem `meet_position` checks the three bit identities. Theorem `mask_ext` proves that the first 27 bits determine a bounded mask. In `raw_X` and `raw_Y` the kernel checks the two explicit lists on each side. It verifies the width bound, distinctness, closure, block multiplicities, all pairwise tests for the nonempty pattern, uniqueness of nonempty outputs and the counts of Section 7. The final statement `closed_separation` combines these certificates with the score comparisons on the two layouts.

## 6. A smaller power after changing the input bases

A different realization uses the full chains in Section 5. The seven possible outputs are $\varnothing,a,b,c,ac,bc,abc$, with juxtaposition denoting a subset. Send each output basis vector $e_w$ to the sum of $e_z$ over the listed $z\subseteq w$. The resulting $z$-slice is the product of the two sums over rows containing $z$. These are suffixes of the input chains. At either input use the first difference $e_i\mapsto e_i-e_{i+1}$ with $e_4=0$. A suffix then becomes its first basis vector. All three matrices are unitriangular in suitable orders.

The resulting endpoint pairs in the listed output order are $11,31,13,22,32,23,33$. Rename the row indices $1,2,3$ by $0,1,*$. This gives a graph with just two forbidden pairs $(0,1),(1,0)$. The chain calculation is a paper argument. [Embedding.lean](../lean/Embedding.lean) starts from this graph.

Two words in its fifth power are adjacent precisely when they avoid both forbidden pairs at every position. Use a different binary prefix for each rectangle, with no prefix extending another. The intervals below are inclusive and use the indicated fixed length.

| Layout | Length 3 | Length 4 | Length 5 |
| --- | --- | --- | --- |
| $X$ | 000 | 0010 through 1011 | 11000 |
| $Y$ | 000 through 011 | none | 10000 through 11000 |

The prefix for $(i,j)$ has length $5-\max(i,j)$. On the left use $i$ suffix letters chosen independently from $\{0,*\}$, followed by wildcards to length five. On the right use $j$ such letters. Different blocks force a conflicting prefix position. All pairs within a block are allowed. The Lean certificates check the two disjoint masks of fixed zero and one positions, distinctness, block sizes, and all $21^2$ adjacencies. Keeping the selected input vectors and the corresponding output labels gives induced copies of $X$ and $Y$ **after** the changes of basis. Section 5 selects rows **before** any such changes.

## 7. Which measurements coincide?

The following deductions from the layouts are paper arguments. The first uses the verified multiplicities and hit profiles.

**Uniform inputs.** With independent uniform choices of rows, each of the 441 pairs has probability $1/441$. In each raw table the empty output occurs 401 times and 40 other outputs occur once each. For a fixed row with $s$ nonempty entries, the output counts are $21-s$ for the empty output and one for each of $s$ distinct outputs. On either side the list of $s$ has one zero, eight ones, eight twos and four fours. Hence the two conditional entropies of the output given either input agree between the tables. Both inputs are uniform and independent, and the output is a deterministic function of them. The chain rule gives equality of every subset entropy of the three variables.

**Flattenings and individual wires.** In the edge basis each edge has a distinct output coordinate, and no vertex is isolated. The rows of each flattening are nonzero and have disjoint supports. The three ranks are therefore $21,21,41$. Contracting $B$ with the all-ones covector gives rank 21 on $AC$, and likewise for $BC$. On $AB$ we may contract $C$ to any matrix supported on the rectangles. Its largest rank is the sum over blocks of the smaller side length, attained by a partial matching in each block. Both layouts give 17. In power $r$ the largest rank becomes

$$
\sum_{i,j} [u^i v^j] P_L(u,v)^r\,2^{\min(i,j)}.
$$

Here $[u^i v^j]$ takes a coefficient. In the Laurent polynomial $P_L(u,2/u)^r$ the coefficient at offset $k=i-j$ sums the same terms with weight $2^j$. Multiplication by $2^{\min(k,0)}$ restores the desired weight. Thus agreement on that one collinear section already gives equality for the $AB$ wire in every power.

**Two independent wires.** Suppose a restriction of the $r$th power by separate linear maps at the three sites produces the complete $p$-by-$q$ rectangle. Let $a\ge b>0$ be weights on $\log p,\log q$ and put $\lambda=b/a$. For a left word $x$ of degree $D_x$, all its incident edges contribute at most $\min(D_x,q)$ dimensions to the $AB$ span. This span must contain every matrix unit of the target, obtained by contracting the output. Consequently

$$
p q^\lambda \le \sum_x D_x^\lambda
    = (9+8\cdot 2^\lambda+4\cdot 4^\lambda)^r.
$$

The inequality uses $\min(D_x,q)\le q^{1-\lambda} D_x^\lambda$. The equality uses the degree profile including the base edge.

For the reverse estimate, there are at most $2r+1$ possible left degrees, all powers of two between 1 and $4^r$. Choose a degree class contributing at least $1/(2r+1)$ of the sum. Keep its $p$ left words and set $q$ to their common degree. They form a union of whole rectangles. Within each retained rectangle label its right words bijectively by the same $q$ labels. Each left word now sees every label once. Relabelling output edges by the left word and right label gives the full target by integer maps. Taking logarithms, dividing by $r$ and passing to the limit gives the common optimal weighted rate

$$
a\log(9+8\cdot 2^{b/a}+4\cdot 4^{b/a}).
$$

For $b\ge a>0$ exchange sides and weights. This argument compares asymptotic weighted rates. It makes no assertion that every finite pair of feasible dimensions agrees.

**Scope.** The example distinguishes planar evaluations from this collection of measurements. The full block information still permits an entropy formula. For a distribution on edges let $U,V$ be the endpoints, $Z=(U,V)$ and $h$ Shannon entropy. For triangle distances the maximum of

$$
(d-b)h(U)+(d-a)h(V)+(d-c)h(Z)
$$

over these distributions equals $H(L)$. Each variable determines the block. Expanding by this common block label gives coefficient $d$ for its entropy. All three coefficients are nonnegative, so uniform independent endpoints maximize the conditional terms in a block $(i,j)$, giving $ia+jb$. Optimizing the block probabilities gives weights proportional to $2^{(ia+jb)/d}$, by nonnegativity of relative entropy. This recovers (1). Thus equality of the uniform table statistics leaves room for a different optimized value. The construction neither computes the unrestricted triangle value of the seven-edge source nor gives a general bound for Frankl's conjecture.
