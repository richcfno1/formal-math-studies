# Counting canyon polycubes with and without a rectangular base

> Technical note for the Lean formalization. The main statement is [`Canyon.conjecture13`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** The two geometric conditions in Conjecture 13 of Carré et al. admit too many polycubes for the proposed asymptotic equivalence to hold. Three families in coordinate planes already exceed its leading term. The numerical sequence cited alongside the conjecture suggests an additional restriction. For solid columns on a complete rectangular base we prove the full three-term expansion, identify its third coefficient exactly and give a uniform exponential error bound. Both statements are verified in Lean 4.

## 1   The two counting problems

A polycube is a nonempty finite face-connected subset of the integer lattice in three dimensions, taken up to translation. Following [1, pp. 2–4], we place its lexicographically least cell at the origin. Write a cell as $(a,b,c)$ with $a$ vertical. The volume of a polycube is the number of cells in the set. We retain the ordering of the two horizontal axes.

The rules on p. 19 of [1] require a cell immediately below each cell with $a>1$. A highest cell on a vertical line must be highest in at least one of the two coordinate planes through that line. Let $L_d(v)$ count the shapes of volume $v$ under these two rules, using $a>d$ as the cutoff. Thus $d=1$ gives the printed rule and $d=0$ gives solid columns in the zero-based convention.

Let $N(v)$ count the latter shapes subject also to a complete rectangular base. This distinction is already visible at volume three.

| Volume | Printed | Solid | Rectangular |
| --- | --- | --- | --- |
| 3 | 15 | 11 | 7 |
| 4 | 82 | 44 | 16 |
| 5 | 452 | 180 | 35 |

## 2   Statements and the obstruction

Let $\phi=(1+\sqrt{5})/2$, $g=(10-2\sqrt{5})/5$. Write $\beta$ for the unique positive root of $X^4-X^3-X^2+X-1$. Indeed the root equation is $X(X+1)(X-1)^2=1$. For $0<X\leq1$ the left side is at most $1/4$ by factoring it as $X(1-X)(1-X^2)$. Above one it increases strictly. Substitution of rational endpoints gives $1.51287639<\beta<1.51287640$.

**Theorem 1.** For every integer $d\geq0$ and $v\geq1$,

$$L_d(v)\geq 3\cdot 2^{v-1}-6.\qquad (1)$$

Consequently $L_d(v)$ is not asymptotic to $2^v+A\phi^v+B\beta^v$ for any fixed real $A,B$, since the latter divided by $2^v$ tends to one.

**Proof.** Take any ordered composition of $v$ into at least two parts, at least one exceeding one. In the horizontal plane, place consecutive columns of these lengths on a common baseline. Equivalently, a part $x_j$ contributes $(0,j,k)$ for $0\leq k<x_j$. Two further placements use $(k,0,j)$ or $(k,j,0)$. Each shape is face-connected. In the horizontal plane all heights coincide. In either vertical plane one horizontal coordinate is constant, so a column top satisfies the required maximum condition.

The two varying coordinates each take at least two values. The constant coordinate therefore identifies the placement, and the column sizes recover the composition. Only the single part and the all-ones composition are excluded from the $2^{v-1}$ choices. This proves (1), including $v=1$ where the bound is vacuous.

## 3   Geometry of the rectangular model

A complete base consists of all $(0,i,j)$ for $0\leq i<m$ and $0\leq j<n$, with $m,n>0$, and there are no cells above locations outside it. Let $x_i,y_j$ be the maximum column lengths in row $i$ and column $j$. They are positive and the two lists have the same maximum.

**Lemma 2.** Each pair of such ordered lists describes exactly one admissible solid shape on the rectangle. Its column lengths and volume are

$$h_{ij}=\min(x_i,y_j),\qquad V(x,y)=\sum_{i,j}\min(x_i,y_j).\qquad (2)$$

A column length is bounded above by both maxima. The condition on its top forces equality with at least one, proving (2). Conversely, a position of maximum in $y$ realizes all the row maxima in $x$, and a position of maximum in $x$ realizes all the column maxima in $y$. The base connects all columns. This proves both uniqueness and existence.

The positive layers of (2), numbering levels from one, are Cartesian products of the surviving row and column indices. Above an $i$ by $j$ layer, a nonempty $k$ by $l$ layer can be chosen in $\binom{i}{k}\binom{j}{l}$ ways. Reading these choices backwards gives the two binomial factors of the Maple program for A239257 [2]. The formal theorem below counts the geometric class (2). This interpretation of the numerical sequence is an additional hypothesis about the intended question.

**Theorem 3.** With the constant $\alpha$ computed in Section 6, for every $v\geq1$,

$$|N(v)-2^v-g\phi^v-\alpha\beta^v|\leq330v^4(3/2)^v.\qquad (3)$$

In particular the error is $o(\beta^v)$, which determines the two smaller exponential terms as well as the leading one.

## 4   Large rectangles

Set $q=2/3$ and assign to each shape the weight $q^V$. For a list $x$ of length $m$ write $S(x)$ for its sum and $T(x)=S(x)-\max x$. If $y$ has length $n$ and the maxima agree, then

$$V(x,y)\geq T(x)+S(y)+(m-1)(n-1).\qquad (4)$$

A row attaining the maximum contributes exactly $S(y)$. Every other row contributes its own maximum and at least one at each of its remaining $n-1$ entries. This gives (4) even in the presence of ties.

All entries and dimensions of a shape of volume $v$ lie between one and $v$. For fixed $m,n$, sum the bound on $q^V$ from (4) over all lists in this box, dropping the equal-maximum constraint. The sum of $q^{S(y)}$ is at most $2^n$ since $\Sigma_{j\geq1}q^j=2$. To bound the sum of $q^{T(x)}$, mark a position realizing the maximum, choose its value in at most $v$ ways, and sum freely over the other positions. This is at most $(vm+1)2^m$.

For $m,n\geq3$, the inequality

$$(m-1)(n-1)\geq4+2(m-3)+2(n-3)$$

and $2q^2<1$ give $2^{m+n}q^{(m-1)(n-1)}\leq16$. Thus every fixed pair of dimensions contributes at most $16(v^2+1)$ in weight. If $W(v)$ counts the shapes with both dimensions at least three, summing over the dimensions gives

$$q^v W(v)\leq16(v+1)^4.\qquad (5)$$

This estimate is uniform in the aspect ratio. It avoids summing separate asymptotic estimates whose errors might grow with the dimensions.

## 5   Narrow rectangles and multiplicities

Let $C_l(v)$ count ordered lists of positive integers of total cost $v$ when a letter $a$ costs $a+\min(l,a)$. Include the empty list at zero. A single row has $l=0$. For two rows, let $l$ be the smaller row maximum. If the other list is $x$, the row maxima are $\max x$ and $l$ in either order. Formula (2) gives precisely the stated cost. Set

$$B_v=2C_0(v)+4C_1(v)+4C_2(v).$$

The factor two allows transposition. The factor four includes both orders of the two rows. For $l\geq3$ the sum of the letter weights is bounded by

$$q^2+q^4+\frac{q^6}{1-q}=\frac{220}{243}<1.$$

Summing over the at most $v+1$ lengths gives $q^v C_l(v)\leq v+1$. The contribution from all such smaller maxima is at most $4(v+1)^2$ in weight. Together with (5) this bounds the excess of $N(v)$ over $B_v$.

For the reverse inequality retain only lists of length at least three with maximum greater than $l$. Then the long dimension, the order of the maxima and $l$ can all be recovered. For each $l\leq2$, discarding short lists costs at most $1+v+v^2$ in weight. If $\max x\leq l$, the alphabet lies in $\{1,2\}$ and the costs are doubled letters. Their weight sum is at most $q^2+q^4<1$, giving a further loss of at most $v+1$. The three multiplicities sum to ten. Hence

$$q^v|N(v)-B_v|\leq20(v+1)^4.\qquad (6)$$

## 6   The two smaller exponentials

We have $2C_0(v)=2^v$ for $v>0$. Allowed costs for $C_1$ are all integers at least two. Splitting off the first letter gives $C_1(0)=1$, $C_1(1)=0$ and the Fibonacci recurrence. Hence $E_j=4C_1(j)-g\phi^j$ satisfies $E_{j+1}=-(\phi-1)E_j$, so $|E_j|\leq4$.

For $D_j=4C_2(j)$, allowed costs are two and every integer from four onwards. Subtracting two consecutive first-letter sums gives

$$D_{j+4}+D_{j+1}=D_{j+3}+D_{j+2}+D_j,\quad (D_0,D_1,D_2,D_3)=(4,0,4,0).$$

Put $s=\beta-1$, $t=\beta^2-\beta-1$, $r=\beta^3-\beta^2-\beta+1$. The quartic factors as $(X-\beta)(X^3+sX^2+tX+r)$. Thus $D_{j+3}+sD_{j+2}+tD_{j+1}+rD_j=4(s+r)\beta^j$. Define

$$\alpha=\frac{4(s+r)}{\beta^3+s\beta^2+t\beta+r},\qquad 0.94695<\alpha<0.94696.\qquad (7)$$

The denominator is positive and the bounds follow from the rational enclosure in Section 2. Subtracting $\alpha\beta^j$ leaves a sequence satisfying the cubic recurrence. Its first three absolute values are at most $5(3/2)^j$, and the bound propagates since

$$|s|(3/2)^2+|t|(3/2)+|r|\leq0.52(3/2)^2+0.25(3/2)+0.67<(3/2)^3.$$

Combining both estimates with (6) and $v+1\leq2v$ proves (3).

## 7   Verification and reproducibility

The Lean definitions use finite sets of integer triples. `Poly` includes lexicographic normalization and a face-adjacent path from the origin to each cell. `bounded` proves that a shape of volume $v$ lies in the box of radius $v$. Along a connecting path every intermediate signed coordinate value occurs, so the finite enumeration omits no shape.

`literal_refutation` in `Journal` treats every nonnegative cutoff and every choice of the two subleading coefficients. `exact_count` in `Solid` is the cardinality identity for (2), in both directions. `Upper` bounds the two errors in (6), `Deflate` proves the cubic estimate, and `corrected` gives both (3) and the two limits

$$\frac{N(v)}{2^v+g\phi^v+\alpha\beta^v}\to1,\qquad \frac{N(v)-2^v-g\phi^v}{\beta^v}\to\alpha.$$

`conjecture13` collects the geometric distinction, root uniqueness and numerical enclosures.

The independent program [`check.py`](../scripts/check.py) grows all face-connected sets through volume seven, normalizes by translation and tests the definitions. It reproduces the table in Section 1. A separate recursion chooses the surviving row and column subsets layer by layer. At volume 33 it gives 8,600,826,484. These finite calculations check conventions and examples. The proof of the asymptotic statements uses no fitted constants.

More precisely, let $A(i,j,v)$ count objects with a full base of dimensions $i,j$. The values are zero for $v<ij$ and one for $v=ij$. For larger volumes one sums over the next layer.

$$A(i,j,v)=\sum_{k=1}^i\sum_{l=1}^j \binom{i}{k}\binom{j}{l}A(k,l,v-ij).$$

### References

[1] C. Carré, N. Debroux, M. Deneufchâtel, J.-Ph. Dubernard, C. Hillairet, J.-G. Luque and O. Mallet. [Enumeration of Polycubes and Dirichlet Convolutions](https://cs.uwaterloo.ca/journals/JIS/VOL18/Dubernard/dub4.pdf), J. Integer Sequences 18 (2015), Article 15.11.4, [Conjecture 13, p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL18/Dubernard/dub4.pdf#page=19).

[2] OEIS Foundation. [A239257, Number of canyon polycubes of a given volume](https://oeis.org/A239257), Maple and Mathematica programs.
