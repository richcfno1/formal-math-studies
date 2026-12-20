# Nonintersecting unit diagonals in odd rectangular arrays

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove the odd-rectangle conjecture of Boyland, Roth, Pintér, Laukó, Schoenfield and Wasielewski. A height function gives an upper bound on the size of any packing. For the converse we construct monotone strands recursively, allowing a controlled displacement at one boundary. Both arguments and their connection to closed Euclidean segments are verified in Lean.

## 1   Statement and background

In an array of $W$ by $H$ unit squares, choose diagonals of individual cells with no point common to two chosen segments. Let $D(W,H)$ be the largest possible size. Suppose $W=2w-1$ and $H=2h-1$, with $1\leq w\leq h$.

**Theorem 1.** A braided arrangement attains the maximum, and

$$D(W,H)=(2h-1)w+\left\lfloor\frac{w-2h+2\sqrt{h^2-wh+w^2}}{3}\right\rfloor. \qquad (1)$$

The other order of the sides follows by symmetry. Formula (1) is the value proposed for braids in Proposition 13 of [1]. The conjecture on p. 14 and Question 1 on p. 23 ask if a general packing can do better. The feasibility discussion in [1] reports finite tests for a residual construction. We supply a recursion with a termination proof.

Song [2] settled the odd square case using a reduction to the isometric path cover theorem of Fisher and Fitzpatrick [3]. We use the block idea of [2]. Our proof of the bound counts cells by two ranks and does not require a path cover theorem as an input. The construction for arbitrary odd rectangles is independent of the upper bound.

## 2   Two optimal arrangements

Coordinates increase to the right and down. A segment whose endpoint at odd vertical coordinate has odd horizontal coordinate is red. The other segments are blue.

The two rectangles have dimensions $11\times21$ and $29\times35$. The numbers of diagonals are $127$ and $529$ respectively.

The first example has $w=6$, $h=11$ and a gain of one over $wH$. The second has $w=15$, $h=18$ and a gain of four. In the latter case the odd-numbered rows have 19 segments each, and the even-numbered rows have 11. The construction will give both row counts for every size, including rectangles consisting of a single column.

## 3   From a packing to two chain bounds

Index vertices from zero. Partition them into $wh$ blocks by taking the integer parts of both coordinates divided by two. Direct a segment from its endpoint of odd vertical coordinate toward its endpoint of even vertical coordinate. In block coordinates a red segment goes weakly east and south, a blue one weakly west and south. In either case each coordinate changes by at most one.

For each color separately, sources are distinct blocks and targets are distinct blocks. Indeed, within a block the two parities specify a single vertex. Write $r=wh-m_R$ and $s=wh-m_B$, where $m_R,m_B$ are the two segment counts. Call a block active for a color if that color has no segment internal to the block. Every block is active for at least one color, since the two internal diagonals intersect.

**Lemma 2.** Among red-active blocks a sequence with both coordinates strictly monotone in opposite directions has length at most $r$. Among blue-active blocks a strictly increasing sequence in both coordinates has length at most $s$.

**Proof.** Order blocks in the direction of travel of one color, using both weak coordinate inequalities. Either proposed sequence forms an antichain $C$ for its order. Take its downward closure $I$. Map each segment with target in $I$ to its source, and every remaining segment to its target.

The first set of images lies in $I$, the second outside. Both maps are injective. A source in $C$ in the first case would lie below its target and hence below a member of $C$. Antisymmetry and incomparability would force a loop there, contrary to activity. Thus the images avoid $C$, and the number of segments of this color is at most $wh-|C|$.

## 4   Counting by heights

For this section write $a=s$, $b=r$ and assume $a+b<\min(w,h)$. Let $L(x,y)$ be the maximum length of a strictly increasing chain of blue-active blocks in $[0,x)\times[0,y)$. Define

$$F(x,y)=\max\{L(x,y),\min(y,x+a-w)\}. \qquad (2)$$

This function is nondecreasing and increases by at most one per coordinate step. A chain uses at most one point in an added row or column. Also $0\leq F(x,y)\leq\min(x,y,a)$. Call $(x,y)$ a rise if $F(x+1,y+1)>F(x,y)$. Every blue-active point is a rise, since it extends a longest chain and the second term in (2) increases by one.

At a rise of height $i=F(x,y)$ we have $i<a$ and $x,y\geq i$. The label $x-y$ is injective at that height, since two distinct points with the same label are strictly comparable. This gives at most $w+h-1-2i$ rises there.

All other points are red-active. Give such a point the rank $j$ of a longest strictly decreasing chain in the region to its left with larger second coordinate. Thus $j<b$, $x\geq j$ and $y<h-j$. Points of rank $j$ are comparable in the weak increasing order. Along them the label $x+y-F(x,y)$ increases strictly. For increments $d,e\geq0$ with $d+e>0$, the height increases by at most

$$\max(d-1,0)+\max(e-1,0)<d+e,$$

because the starting point is flat. The label is at least $j$. Since $F(w,h-j)=a$, comparing with this corner from $(x+1,y+1)$ bounds the label by $w+h-j-a-2$. There are at most $w+h-1-a-2j$ such points.

## 5   The numerical criterion

Summing the preceding bounds over the two sets of ranks gives

$$wh\leq (w+h)(r+s)-r^2-rs-s^2. \qquad (3)$$

Put $p=r+s$. Then $(w-p)(h-p)\leq rs\leq p^2/4$. If the initial deficiency is at least $\min(w,h)$, we may replace it by $\min(w,h)$ for the purpose of bounding the packing from above. In all cases some integer $p$ satisfies

$$0\leq p\leq\min(w,h),\qquad 4(w-p)(h-p)\leq p^2 \qquad (4)$$

and the packing has at most $2wh-p$ segments. We will realize this bound for each $p$ satisfying (4) by taking $r=\lfloor p/2\rfloor$, $s=p-r$. The product $rs=\lfloor p^2/4\rfloor$ suffices by integrality.

For $w\leq h$ set $k=w-p$. The quadratic inequality in (4) is equivalent to

$$3k^2+(4h-2w)k\leq w^2. \qquad (5)$$

Its largest nonnegative integer solution is the floor in (1), which is at most $w$. Since $2wh-p=w(2h-1)+k$, constructing the asserted packings will prove Theorem 1.

The construction uses two parameters $k=w-p$ and $l=h-p$, both nonnegative. If $k>0$, we first build to height $p+\lfloor rs/k\rfloor$ and retain the first $h$ block rows. This is possible by (4). For $k=0$ take $r=p$, $s=0$ and use straight strands.

## 6   The boundary invariant

Each block carries one strand of either color or one of each. Each present strand has one incoming and one outgoing edge. Red travels east or south and blue travels west or south. A grid edge cannot carry both colors. These rules allow a crossing at a block, where the two strands use separate ports. Each path progresses strictly in one of the two diagonal coordinates, so cycles cannot occur.

At the red starting corner, top left, prescribe one port for each distance $i=0,\ldots,r-1$. A bit $A(i)$ chooses an entry on the left side at row $i$ when true and on the top at column $i$ otherwise. Prescribe the blue start at top right using $s$ bits $B$, and the red finish at bottom right using $r$ bits $C$, always counting from that corner. A true bit denotes a horizontal edge.

**Lemma 3.** Let $p=r+s$, $w=p+k$, $h=p+l$, with all four parameters nonnegative. If

$$\delta=rs-kl\geq0,\qquad \delta<k+s\ \mathrm{or}\ \delta=0, \qquad (6)$$

every such prescription can be met. Blue exits are on the bottom at coordinates $x<s+\min(k,\delta)$, with no other boundary edges.

For Theorem 1 all bits are false. The untrimmed height chosen in Section 5 gives $0\leq\delta<k$ when $k>0$. Allowing a displaced blue exit accounts for unused capacity, and freeing the other three corners permits rotation of smaller rectangles. The proof is by induction on $p$. The two steps below include the needed boundary checks.

## 7   Attaching two strips

Suppose $0<k\leq r$, $0<s\leq l$. Place a solution with parameters $(r-k,s,k,l-s)$ in $x<p$, $y\geq d=s+k$. Here and below all block coordinates begin at zero. Its red entry bit at $i$ is $A(i+d)$ if $i+d<r$ and false otherwise. Its blue entry bits are false, and its red exit bit is $C(i+k)$.

Outside this smaller rectangle, put red exactly where $x<r$ or $y\geq s$. For $t=x+y$, choose the incoming and outgoing orientations at indices $t$ and $t+1$. Set $N=w+h-1$. The red orientation at index $z$ is horizontal precisely in the following cases.

$$z<r\ \mathrm{and}\ A(z),\qquad p\leq z<w+s,\qquad z>N-r\ \mathrm{and}\ C(N-z). \qquad (7)$$

Put blue where $x\geq r$ and either $x<p$ or $y<s$. Use indices $w-1-x+y$ and its successor. The horizontal rule is

$$z<s\ \mathrm{and}\ B(z),\qquad\mathrm{or}\qquad s\leq z<s+k. \qquad (8)$$

At blocks carrying both colors the red edges are horizontal and the blue ones vertical. For neighboring active blocks the same index determines their connecting edge. Where a color ceases to be active, its direction is parallel to the separating boundary.

At the horizontal join, the incoming red edge below the cut is vertical exactly when $x<r-k$ and the indicated shifted entry bit is false. Blue enters at $r\leq x<p$. At the vertical join the red side port at distance $i$ is used exactly for $i<r-k$ with $C(i+k)$ true. No blue edge crosses this join. This proves the gluing rule including boundary indices.

## 8   Symmetries, the frame and termination

Exchanging colors and reflecting horizontally gives the reduction $(r,s-k,k,l-r)$ when $k\leq s$ and $r\leq l$. Its blue exits acquire an offset $k$, and the first $k$ bottom positions receive the added blue strands. This respects the bound of Lemma 3. Reflection in the anti-diagonal, reversing red directions, gives $(r-l,s,k-s,l)$ when $l\leq r$ and $s\leq k$. It interchanges the orientations and the two red corners. The displaced blue exits lie on the unchanged part of the boundary. Their permitted displacement in the smaller rectangle is at most $k-s$.

If $\delta\geq s>0$, use a frame instead. Put $(r-1,s,k,l)$ at offset $(1,0)$. Shift $A,C$ by one index, preserving $B$. Fill the new left column and bottom row with red, turning at their common corner. In the left column enter horizontally exactly when $y<r$ and $A(y)$ holds, and leave horizontally by the same test at $y+1$. In the bottom row, at distance $i$ from the right, leave vertically exactly for $i<r$ with $C(i)$ false. Use the test at $i+1$ for vertical entry. Extend old blue exits straight down. Since $\delta-s<k$, their new positions are less than $s+\min(k,\delta)$, disjoint from the vertical red edges.

When $0\leq\delta<s$ and $r,s>0$, both $k,l$ are positive. If $l>r$, then $s\geq k$ by (6). If $l\leq r$ and $s>k$, either $l=r$ or $\delta\geq s$. Hence a strip reduction applies. Each strip reduction preserves $\delta$ and satisfies (6) for the reduced parameters. Every step decreases $p$.

For the second example in Section 2 the quadruples are $(5,6,4,7)$, $(1,6,4,1)$, $(1,2,4,0)$ and $(0,2,4,0)$. Here the two strip operations leave $\delta=2$ and the final frame step absorbs it. In the $47$ by $61$ example the recursion reaches $(2,3,6,1)$, where the anti-diagonal reflection reduces the problem to $(1,3,3,1)$.

## 9   Completing the construction

If either color count is zero, $kl=0$. With just red present, fill every block with red and use its two successive diagonal indices as in Section 7. For $z<r$ use $A(z)$, and for $N-z<r$ use $C(N-z)$. In the intervening range use vertical edges if $w=r$, horizontal edges otherwise. This meets all ports because at least one dimension equals $r$. Reflect the rule for a lone blue color, with vertical exits. This also covers empty residual rectangles and completes Lemma 3.

To recover the unit diagonals, take vertical boundary data and truncate as in Section 5. For each color and each block, use the internal segment if that color is absent. Otherwise connect the source in the preceding block to the target here, omitting incoming boundary edges. In red coordinates an internal segment joins

$$(2x+1,2y+1)\quad\mathrm{to}\quad(2x,2y).$$

For horizontal arrival decrease the first source coordinate by two. For vertical arrival decrease its second coordinate by two. Blue uses the horizontally reflected rule. All segments are unit diagonals. A repeated endpoint would require two uses of the same input or output of a color. A repeated cell would require either two internal diagonals or two uses of a common grid edge. Both are excluded by the local rules.

There are $2wh$ possible targets and $p$ omitted arrivals. Furthermore no cell with both one-based indices even is used. Across any cut between adjacent block rows the number of vertical strands is $p$, since the horizontal contributions cancel along a row and the sides are closed. Thus each even-numbered cell row contains $p$ segments and each odd-numbered row contains $2w-p$. This is the braided packing claimed in Theorem 1.

## 10   Verification and scope

The Lean theorem `allOdd` ranges over all positive odd side lengths in either order. With the shorter side horizontal, `conjecture` also returns an attaining braid. The predicate `Packing` tests intersection using real parameters on closed segments. The equivalence `identical` proves that distinct endpoints and distinct unit cells are exactly the required checks. Ordering the endpoints by vertical parity gives a unique representative for each diagonal.

The upper bound `areaBound` uses the proved rank estimate `rankBound`. The recursion `possible` and the conversion `construct` are checked independently of that upper estimate. The proof does not import the results of [1–3] as hypotheses.

The accompanying program `scripts/check.py` reconstructs the arrangements and separately computes small optima by a transfer over occupied vertex masks. The transfer allows both orientations in every cell subject only to the packing constraints. It agrees on 95 rectangles. Direct endpoint and cell checks cover 1,419 boards with 1,922,068 segments, plus seven examples.

The flexible output positions in Lemma 3 are deliberate. Truncating a braid need not place all its exits at the extreme columns. The theorem concerns attainable size and supplies the row counts and monotone strands. It imposes no additional requirement of a prescribed terminal permutation.

### References

[1] P. Boyland, I. Roth, G. Pintér, I. Laukó, J. E. Schoenfield and S. Wasielewski. [On the Maximum Number of Non-intersecting Diagonals in an Array](https://cs.uwaterloo.ca/journals/JIS/VOL20/Pinter/pinter3.pdf#page=14). Journal of Integer Sequences 20 (2017), Article 17.2.4, pp. 11–16, 23.

[2] L. Song. [Nonintersecting Unit Diagonals in Odd Square Arrays](https://arxiv.org/abs/2610.33042). Preprint, 2026, Sections 3–4.

[3] D. C. Fisher and S. L. Fitzpatrick. [The Isometric Path Number of a Graph](https://combinatorialpress.com/jcmcc-articles/volume-038/the-isometric-path-number-of-a-graph/). Journal of Combinatorial Mathematics and Combinatorial Computing 38 (2001), 97–110, Theorem 7.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
