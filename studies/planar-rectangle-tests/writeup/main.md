# Reconstructing disjoint rectangles from collinear values

## Evaluation and domain

Each entry $(i,j)$ in a finite list specifies a fresh block with $2^i$ left vertices, $2^j$ right vertices and all $2^{i+j}$ edges between them. There are no edges between different blocks. Write $n_{ij}$ for the number of occurrences. Define

$$
P(u,v)=\sum n_{ij}u^i v^j,\qquad K=P(2,2).
$$

The formal evaluation at distances $a=AC,b=BC,c=AB$ is $P(2^{a/d},2^{b/d})$ with $d=(a+b+c)/2$. Collinear tests have all three lengths positive, with one equal to the sum of the other two. The three possible middle points give, respectively, $u=2$, $v=2$ and $uv=2$. On strictly triangular triples one has $u<2$, $v<2$ and $uv>2$. The model allows the empty list, whose evaluation vanishes. The spectral interpretation below is for nonempty lists and $d>0$.

For a bipartite graph $E$ consider the complex tensor

$$
T_E=\sum_{(x,y)\in E} e_x\otimes e_y\otimes e_{xy}.
$$

The third site has a separate basis element per edge. Each rectangle is a product of two shared labels of logarithmic sizes $i$ and $j$. Its logarithmic value is $ia+jb$. All three sites have separate spaces across blocks. By the shared-index, product and direct sum rules of [ATG, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L255), $2^{H(T_E)/d}=P(u,v)$ for every compatible planar spectral functional. In particular, a strict ratio of evaluations becomes a positive difference of logarithmic values, multiplied by $n$ on the $n$th tensor power. This paragraph applies the external theorem. Lean starts with the displayed evaluation.

## Construction

Use the two polynomials

$$
P_+=u^2v^2+2uv+4u+4v,\qquad
P_-=2u^2v+2uv^2+8.
$$

Their difference is
$$
Q=(u-2)(v-2)(uv-2).
$$
The sign and vanishing conditions give the claimed separation on every strict triangle and agreement in every linear order. Each polynomial has value 40 at $(2,2)$. The lists $X,Y$ in the formalization add one constant term each, giving 41 edges. Deleting their last entries recovers the 40-edge witnesses. At unit equilateral distances, $t=u=v=2^{2/3}$, so the two evaluations with the extra term are $1+t^4+2t^2+8t$ and $9+4t^3=25$. The logarithmic difference is about $0.007647$ bits per copy.

The factorization is a special case of the switching polynomials of Hajdu and Tijdeman, [*Algebraic aspects of emission tomography with absorption*](https://doi.org/10.1016/S0304-3975(02)00585-6), sections 2–3, [author copy](https://math.unideb.hu/sites/default/files/inline-files/emtom.pdf#page=3). The directions are $(1,0),(0,1),(1,1)$, each with absorption parameter 2. That result concerns the integer kernel of weighted line sums. The edge cost $K$ and the placements motivate the extremal question here.

## Why fewer edges determine the layout

Agreement on lines implies equality of the following three sets of quantities for all row indices $i$, column indices $j$ and signed offsets $k$.

$$
R_i=\sum_j 2^j n_{ij},\qquad C_j=\sum_i 2^i n_{ij},\qquad
D_k=\sum_{i-j=k}2^j n_{ij}.
$$

Indeed the three restrictions are $P(x,2),P(2,x),P(x,2/x)$ for $x=2^t$ with $0<t<1$. These agree for infinitely many distinct $x$. For the last restriction, multiply by $x^N$ before comparing polynomial coefficients. For each chosen $k$, the proof takes $N$ at least the largest second exponent in either list and at least $|k|$. Thus $i+N-j$ never truncates on the actual lists, and the sought coefficient has index $k+N\ge0$. The row data alone also determine $K=\sum_i 2^i R_i$.

Suppose both edge counts are below 64. Fix a cell $(i,j)$ of weight $w=2^{i+j}$. The margin $2^i R_i+2^j C_j$ counts its edges twice and each other edge at most once. If the first list contains one or more extra copies of this cell, its contribution alone is at least $2(n'_{ij}+1)w$, while the second margin is at most $K'+n'_{ij}w$. Equality forces $K'\ge 2w$. Swapping the lists proves agreement on every cell with $i+j\ge5$.

Cancel those common cells. The remaining difference polynomial has total degree at most four. For a short mathematical explanation, the two straight restrictions force factors $u-2$ and $v-2$. Substitution $v=2/u$ in the rational Laurent polynomial ring has kernel $(uv-2)$ because the quotient identifies $u^{-1}$ with $v/2$. These three irreducible factors are pairwise nonassociate. Their product has degree four, so the difference is a constant multiple of $Q$. Its coefficient of $u^2v^2$ makes the multiple an integer. Either sign of a nonzero multiple requires at least 40 edges per layout.

The Lean proof takes a finite route for the last step. It expands the 15 possible cells $i+j\le4$, applies the row, column and diagonal identities and the two strict edge budgets, and uses integer arithmetic to force equality of the $(2,2)$ counts and then all the other counts. This proves equality up to list permutation. If each layout ends with a designated singleton, remove it on both sides. Evaluations drop by one, so the corresponding sharp count is 41.

## Fifth power and intersection tables

Take the graph on two copies of $\{0,1,*\}$ with all pairs except $(0,1),(1,0)$. Two words in the fifth power are adjacent precisely when they avoid both forbidden pairs at every coordinate. Use a different binary prefix for each block, with no prefix extending another.

| Layout | Length 3 | Length 4 | Length 5 |
| --- | --- | --- | --- |
| $X$ | 000 | 0010 through 1011 | 11000 |
| $Y$ | 000 through 011 | none | 10000 through 11000 |

In a block $(i,j)$ the left suffix has $i$ positions independently chosen from $\{0,*\}$, followed by wildcards to length five. Use $j$ such positions on the right. Different blocks force a conflicting prefix position. All pairs in one block are allowed. The certificate stores disjoint masks of the zero and one positions. Lean checks the coordinate interpretation, validity, distinctness, block sizes, absence of extraneous indices and all $21^2$ adjacency tests in each example.

The seven-edge graph arises from the three-point intersection table with row families $(b,bc,abc)$ and $(a,ac,abc)$, where letters stand for elements of subsets. For each possible output $z$, its two least containing rows determine it by intersection. Replacing each output basis vector $e_z$ by the sum of $e_s$ over possible outputs $s\subseteq z$ produces slices that are products of suffix sums on the two chains. Invert the suffix basis at both inputs. The resulting pairs are exactly the seven edges, with the full row denoted by $*$. The three basis changes are integral and invertible. The fifth-power embedding acts after these changes.

For a separate realization as intersection tables, use the 40 edges other than the last singleton as the ground set. On each side take the empty set and the incident edge set of each remaining vertex. Different nonempty rows on one side are disjoint, so each family is intersection-closed. Each nonempty intersection appears once, and the other 401 entries give the empty set. The input bases using the all-ones vector in place of the empty row and the output basis using $e_z-e_\varnothing$ for nonempty $z$ give precisely the 41-edge tensors. The degree counts on either side are nine vertices of degree one, eight of degree two and four of degree four. Thus the uniform output distribution and the conditional output entropies given either input also agree.

The two interpretations by basis change are mathematical explanations outside the formal graph certificate. The two layouts have the same number of outputs. Spectral separation alone yields no general lower bound on the number of distinct intersections in terms of point frequencies.
