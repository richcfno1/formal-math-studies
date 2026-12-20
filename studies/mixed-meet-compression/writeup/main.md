# A lower bound for an intersection product and an obstruction to tightness

## The test

[Mira, equation (2)](https://github.com/Mira-Cult/math/blob/ea28013bc7ee4da8fdaa9318aefcbfe46fc46450/notes/combinatorics/union-closed-families/manuscripts/random-families.md#L24-L30) gives a random-family formulation of [Frankl's conjecture](https://arxiv.org/pdf/1309.3297#page=1). Take complements on one finite nonempty ground set. Draw a nonempty intersection-closed family $F$, and let $G$ be an independent copy. Write $p_F(i)$ for the fraction of rows containing $i$, and set $q=\min_i\mathbb E p_F(i)$. The proposed inequality is

$$
 \mathbb E\log|F\wedge G|\ \ge\ 2q\,\mathbb E\log|F|,\qquad
 F\wedge G=\{x\cap y:x\in F,\ y\in G\}.
$$

All logarithms are natural. The inequality above is external context. This study proves a lower bound on its left-hand counts and gives an example where the bound falls short of the target even after optimization.

## Two operations

A family is a set of sets. For a point $i$, write $x^-=x\setminus\{i\}$. A shift $S_i$ replaces $x$ by $x^-$ precisely when $x^-$ is missing from the family. An expansion $E_i$ retains every row and adds all $x^-$. In the two slices with $i$ absent or present, a shift replaces the slices by their union and intersection, respectively. In particular $S_i$ is inclusion preserving and preserves the number of rows.

Take any nonempty list of families $F_j$. A schedule gives at each step a coordinate and a nonempty selection of inputs to shift. Expand all other inputs. Apply only shifts, in the same coordinate order, to the original product $D$ of all intersections. Denote its resulting family by $D'$, and the resulting individual families by $F'_j$. Then

$$
 \bigcap_j F'_j\ \subseteq\ \bigwedge_j F'_j\ \subseteq\ D',
 \qquad |D'|=|D|.
$$

To see the second inclusion in one step, let $z$ be a new intersection. If $i$ is absent, either $z$ or $z\cup\{i\}$ belonged to the old product, so $z$ belongs to its shift. If $i$ is present, all chosen rows are old. One of them survived a shift with $i$ present, so its deletion was available in that input. This witnesses $z^-$ in the old product, and $z$ survives. Iteration uses monotonicity. More generally, one may trim the expanded families row by row as long as every surviving tuple with $i$ in its intersection has the deletion of that intersection in the old product. This is the hypothesis of `covered_step`.

Both operations make $i$ deletable and preserve previously available deletions. A schedule visiting every point therefore makes all the inputs downsets. An intersection then belongs to every input, giving equality in the first inclusion. Repeating a coordinate has no effect. None of these statements requires closure of the original families.

For intersection-closed inputs the result also has an inverse interpretation. The original product is closed under intersections, including intersection with any row of any factor. During ordinary shifts of the product, the current family stays stable under intersection with each original product row $v$. If moving $x$ to $x^-$ made the row a subset of $v$ for the first time, $x\cap v=x^-$ would already have been present. Hence a shifted row remains below exactly the same original rows. Its original row is the least of these. This identifies a unique original output for every final code, and different codes reconstruct different outputs. The recovered row is contained in every input row containing the code, by stability. See `recover` and `unique_code`.

## Three points

Write $ab$ for $\{a,b\}$ and likewise for other rows. Take

$$
 F=\{b,bc,abc\},\qquad G=\{a,ac,abc\}.
$$

Both are chains. The complete table of intersections is

| | $a$ | $ac$ | $abc$ |
|---|---|---|---|
| $b$ | $\varnothing$ | $\varnothing$ | $b$ |
| $bc$ | $\varnothing$ | $c$ | $bc$ |
| $abc$ | $a$ | $ac$ | $abc$ |

There are seven distinct outputs. Every valid schedule yields at most six common rows. Indeed, discard operations at already deletable coordinates, leaving at most three steps. At most one input expands at each step, so one input expands at most once. Its size is at most six. This also covers incomplete schedules. The following full schedule attains six.

| Coordinate | First input | Second input |
|---|---|---|
| $c$ | Shift | Expand |
| $b$ | Expand | Shift |
| $a$ | Shift | Expand |

The common rows are $\varnothing,a,b,c,ab,bc$. In particular the common rows need not themselves be original outputs. This distinction is why the inclusion above uses the shifted product.

## Disjoint copies

Take $r>0$ disjoint copies of the three points. The first family takes one row of $F$ independently in each block and joins these rows. The second does the same with $G$. Draw **one** of these two product families with equal probabilities for the entire ground. Each has $3^r$ rows. Each point has a total of $4\cdot3^{r-1}$ occurrences across the two families, so its frequency averaged over the draw is $2/3$.

The cross product has $7^r$ distinct outputs since intersections are computed blockwise. At every intermediate step, each family is still a direct product. Whether a deletion exists depends only on the block being processed. Projecting the schedule onto any block retains validity there, and the common row count factors. Thus even arbitrary interleavings certify at most $6^r$. Concatenating the displayed schedules attains $6^r$. The precise induction is in `Gap.next` and `tensor_gap`.

Both diagonal products give $m=3^r$ rows each by closure and idempotence. For a cross count $t$ the two-draw score is $(\log m+\log t)/2$ and the proposed threshold is $(4/3)\log m$. Testing the score against the threshold amounts to comparing $(mt)^3$ with $m^8$. At $r=1$ one has

$$
 18^3=5832 < 6561=3^8 < 9261=21^3 .
$$

Taking any positive power preserves both strict inequalities. Thus the actual cross count passes, while substituting the best scheduled common count fails. Lean verifies the logarithmic comparison in `power_compare` and the diagonal and cross identities together in `Gap.separates`. The example rules out relying exclusively on this substitution. It leaves other approaches and Frankl's conjecture open.

## References and scope

[Mészáros, Proposition 7](https://arxiv.org/pdf/1908.03045#page=6) discusses Boolean downshifts in terms of standard monomials. [Even-Zohar, Lemma 6](https://arxiv.org/pdf/1108.4902#page=5) treats a related inclusion for sumsets over the two-element field. [Rodaro](https://arxiv.org/abs/1208.5371) studies rising maps on union-closed families. The construction here concerns intersections with a mixture of shifts and expansions. These comparisons are background and are not imported as results into Lean.
