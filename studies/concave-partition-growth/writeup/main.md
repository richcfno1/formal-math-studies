# The logarithmic factor in the growth of concave partitions

*Technical note accompanying the Lean formalization.*

**Result.** We determine the order of the logarithm of the number of concave partitions of an integer. The cube-root scale conjectured by Snellman and Paulsen needs a factor of $(\log n)^{2/3}$. Every fixed power of the number of super-concave partitions is eventually smaller than the concave count. The lower bound uses primitive directions in rectangles of many aspect ratios. For the upper bound we assign a cost to each edge and estimate a finite product. Lean checks both estimates and the correspondence with integral closure.

## 1. The growth problem

Write a partition as a decreasing sequence in the weak sense, $p_0,p_1,\ldots$, of nonnegative integers with sum $n$. With the row coordinate first, its complementary monoid ideal consists of points $(i,y)$ satisfying $y\geq p_i$. Call the partition concave when the ideal is integrally closed. Let $p_c(n)$ count all such partitions. Write $G=\log p_c(n)$ and $L=1+\log n$, with natural logarithms.

**Theorem 1.** For every integer $n\geq16$ we have

$$ 2^{-41} n L^2 \leq G^3 \leq 19^3 n L^2. \qquad (1)$$

The conjecture following (30) of [1, p. 9] predicts growth of $G$ as $n^{1/3}$. The ratio to that scale tends to infinity. If the assertion concerns only the power of $n$, then it holds. More precisely,

$$ \log G=\frac{1}{3}\log n+\frac{2}{3}\log\log n+O(1). \qquad (2)$$

The count is unrestricted in its number of parts. The fixed-length asymptotics in [1] do not give estimates uniform in that parameter.

## 2. Concavity and ordered edges

The journal criterion [1, Lemma 2.1] is the following strict inequality for every triple $0\leq i<j<k$, including indices among the terminal zeros.

$$ p_j(k-i)<p_i(k-j)+p_k(j-i)+(k-i). \qquad (3)$$

A monoid ideal is integrally closed if $m(x,y)$ being the sum of $m$ ideal points implies $(x,y)$ belongs to it, for every positive integer $m$. Failure of (3) implies $p_j>0$. Take $k-j$ copies of $(i,p_i)$ and $j-i$ of $(k,p_k)$. The sum has first coordinate $(k-i)j$ and second coordinate at most $(k-i)(p_j-1)$. Raise one summand to achieve equality. This violates closure.

**Lemma 2.** Partitions satisfying (3) correspond bijectively to finite lists of positive integer pairs $e_r=(a_r,b_r)$ with $b_r/a_r$ strictly decreasing. Equal slopes are grouped, so coprimality is optional. Starting at height $\sum_r b_r$, draw the successive vectors $(a_r,-b_r)$, then continue horizontally. Round the height up at each integer abscissa to obtain the parts.

This description is related to the unique block decomposition [2, Theorem 3.8]. We give a direct proof. As long as $p_0>0$, maximize $(p_0-p_i)/i$ over positive indices, breaking ties in favor of the largest index $a$. It suffices to search through the first zero. With $b=p_0-p_a$, the line of descent $b/a$ from the initial point lies below all the sample heights and touches at $a$. Applying (3) with endpoints $0,a$ forces the samples between them to be exactly the rounded heights.

Restart at $a$. All later samples lie strictly above the extension of the first line, so the next descent is strictly smaller. This process terminates. Conversely the first edge of such a rounded path is recovered by the same rule. Its endpoint is exact and every sample strictly farther right is above its line. Induction gives uniqueness.

## 3. Supporting lines and size

For a list as in Lemma 2 define, for nonnegative integers $u,v$,

$$ H(u,v)=\sum_r\min(ub_r,va_r). $$

At every integer abscissa $x$ the rounded path satisfies $u p_x+vx\geq H(u,v)$. Indeed an edge already traversed contributes $va_r$, a future edge contributes $ub_r$, and an edge meeting the abscissa contributes at least their minimum by linear interpolation. Rounding up preserves the bound.

At each $x$ one can choose $u>0,v\geq0$ so that

$$ u p_x+vx < H(u,v)+u. \qquad (4)$$

On edge $r$ take $(u,v)=(a_r,b_r)$. The ordering of slopes makes the unrounded expression exactly $H(u,v)$, and rounding raises it by less than $u$. On the terminal ray take $(1,0)$.

If $m(x,y)$ is a sum of $m$ points above or on the rounded path, the lower bound gives $uy+vx\geq H(u,v)$. Equation (4) gives $p_x<y+1$, proving integral closure. The rounded heights decrease weakly, so this completes Lemma 2 and proves the equivalence with Definition 1 of [1] without a convex-hull theorem.

**Area estimate.** Write $A_r=\sum_{j\leq r} a_j$, $M=\sum_x p_x$, and $E=\sum_r A_r b_r$. Then

$$ M\leq E\leq 2M. \qquad (5)$$

For edge $(a,b)$ with final height $h$, the mass over its half-open interval is $ah$ plus the sum of $\lceil b(a-j)/a\rceil$ for $0\leq j<a$. The latter sum lies between $ab/2$ and $ab$, by pairing $j$ with $a-1-j$. The total of all $ah$ terms is $\sum_{j<r}a_j b_r$, giving (5). Both total width and initial height are at most $M$.

## 4. A lower bound at each exact size

Fix $s\geq0$, let $Z=16^s$ and take $s+1$ rectangles with side lengths $X_i=16^i$, $Y_i=16^{s-i}$ for $0\leq i\leq s$. In rectangle $i$ collect the pairs

$$ X_i/16<a\leq X_i,\qquad 1\leq b\leq Y_i,\qquad \gcd(a,b)=1. $$

Each collection has size between $Z/8$ and $Z$. Starting from the full positive rectangle, the first restriction loses at most $Z/16$ points. Noncoprime pairs cost at most $Z\sum_{d\geq2} d^{-2}\leq3Z/4$ by counting pairs divisible by $d$ in both coordinates. Keep the $d=2$ term and majorize the rest by $1/(d(d-1))$. The intervals in $a$ are disjoint and the reduced slopes are distinct across the union.

Take any subset of this union in slope order. Expand $E$ as a sum over ordered pairs of edges, allowing the same edge twice. When $e=(a,b)$ precedes or equals $f=(c,d)$, we have $d/c\leq b/a$ and their term is $ad=\min(ad,bc)$. Fixing $e$ in rectangle $i$ and summing over the whole subset gives the upper bound

$$ \sum_{f=(c,d)}\min(ad,bc)\leq Z\sum_{j=0}^s\min(X_iY_j,Y_iX_j)\leq4Z^2. $$

The last estimate sums $Y_iX_j$ for $j<i$ and $X_iY_j$ for $j\geq i$. Each geometric sum is at most $2Z$. Thus $M\leq4(s+1)Z^3$ for every subset.

For $n\geq16(s+1)Z^3$, prepend $(1,n-M-h)$ where $h$ is the initial height. Since $h\leq M$ and $n\geq4M$ with $n>0$, its slope exceeds $h$, hence all existing slopes. The mass increases by exactly $n-M$. Removing this first edge recovers the subset. Therefore

$$ G\geq(s+1)Z\,(\log 2)/8\geq(s+1)Z/16. $$

Take the largest admissible $s$. Failure at $s+1$ implies $n\leq2^{17}(s+1)Z^3$ and $L\leq64(s+1)$ by $\log x\leq x-1$. Substitution gives the left half of (1).

## 5. Paying for edges

For $d>0$ charge an edge $(a,b)$ the price $d\sqrt{ab}$. If $A$ is its right endpoint, then

$$ d\sqrt{ab}\leq d^4 Ab+d^{-2} a/A. $$

The product of the two right-hand terms is the square of the price. The first edge has $a/A=1$. For the others $a/A\leq\log A-\log(A-a)$. Summing and using (5) bounds the total price of any path of mass $n$ by $2d^4n+d^{-2}L$.

The edge set determines the path and is contained in $[1,n]^2$. Give each subset of this square weight equal to the exponential of minus its total price. The path subsets have weight at least $\exp(-2d^4n-d^{-2}L)$. Summing instead over every subset, including those with repeated slopes, gives

$$ p_c(n)\leq \exp(2d^4n+d^{-2}L)\prod_{a,b=1}^n (1+\exp(-d\sqrt{ab})). \qquad (6)$$

For $x\geq0$, raising $\exp(x/4)\geq 1+x/4$ to the fourth power gives $\exp(-x)\leq(1+x^2/16)^{-2}$. Fix $a$ and put $u=d^2a/16$. The row sum of the exponential terms in (6) is at most $1/u$ since

$$ \frac{u}{(1+ub)^2}\leq\frac{1}{1+u(b-1)}-\frac{1}{1+ub}. $$

The logarithm of the product is therefore bounded by $16d^{-2}\sum_{a\leq n}1/a\leq16d^{-2}L$. This yields $G\leq2d^4n+17d^{-2}L$. Choose $d^6=L/n$. Both $d^4n$ and $d^{-2}L$ are then $n^{1/3}L^{2/3}$. Cubing proves the upper bound in (1).

The harmonic sum here and the number of rectangles in Section 4 both grow logarithmically. In particular a construction at only one aspect ratio would miss the extra factor.

## 6. Comparison with super-concave partitions

For super-concavity replace (3) by $p_j(k-i)\leq p_i(k-j)+p_k(j-i)$. Write $p_{sc}(n)$ for the resulting count. Reference [1] relates these partitions to triangular parts. The next finite estimate suffices to compare the two growth rates directly.

**Theorem 3.** For all $n\geq1$, $p_{sc}(n)\leq\exp(12n^{1/3})$. For every fixed real $C\geq0$, eventually $p_c(n)>p_{sc}(n)^C$.

The first differences $p_i-p_{i+1}$ decrease weakly by the consecutive triple tests. Thus $c_i=p_i-2p_{i+1}+p_{i+2}$ is nonnegative, and the $n$ values $c_0,\ldots,c_{n-1}$ determine $p$ by two backward sums. They are at most $n$. The backward sums also give the identity $p_i=\sum_{j\geq i}(j+1-i)c_j$. In particular, summing $p_i$ over all rows gives a triangular weight $(j+1)(j+2)/2$ on $c_j$. Summation by parts twice gives

$$ \sum_{i=0}^{n-1}(i+1)^2c_i=\sum_{i=0}^{n-1}(2i+1)(p_i-p_{i+1})\leq2n. $$

Put $t=\lceil n^{1/3}\rceil$. Weight a vector by the exponential of minus the sum on the left divided by $t^2$. Summing independently over entries from zero to $n$, each geometric sum at index $i$ is at most $1+1/x$ for $x=(i+1)^2/t^2$, since $e^x\geq1+x$. Hence

$$ p_{sc}(n)\leq\exp(2n/t^2)\prod_{j=1}^n(1+t^2/j^2). $$

The first $t$ factors satisfy a binomial bound.

$$ \prod_{j=1}^t (1+t^2/j^2) \leq \prod_{j=1}^t(1+t/j)^2=\binom{2t}{t}^2\leq 2^{4t}\leq e^{4t}. $$

The logarithm of each remaining factor is at most $t^2/(j(j-1))$. The sum of these bounds telescopes to $t-t^2/n\leq t$. Now $2n/t^2+5t\leq12n^{1/3}$, proving the estimate. The second assertion follows from the divergence in Theorem 1.

## 7. Formal verification and checks

The Lean statement `ConeCount.refuted` negates even an eventual constant upper bound at the proposed scale. The proof uses every integer size from 16 onward. No monotonicity assumption on the partition count is needed.

| Lean declaration | Content |
|---|---|
| `original_count` | Closure definition and triple count agree |
| `chain_exists`, `faithful` | Complete and unique edge description |
| `lower`, `upper` | Explicit inequalities in (1) |
| `divergence` | Ratio to the cube root tends to infinity |
| `weak_exponent` | Limit of the double logarithm ratio |
| `log_correction` | Coefficient of the next logarithm |
| `separation` | Every fixed power comparison |

In detail, the formal correction limit divides $\log G-(\log n)/3$ by $\log L$, which is asymptotic to $\log\log n$. The estimates leave open whether $G^3/(nL^2)$ tends to a constant.

An independent program checks all partitions through size 32 against edge enumeration. It recovers the published counts through 20. At 32 there are 2,220 concave and 92 super-concave partitions among 8,349 partitions. These checks have no role in the proof.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] J. Snellman and M. Paulsen, [Enumeration of Concave Integer Partitions](https://cs.uwaterloo.ca/journals/JIS/VOL7/Snellman/snellman2.pdf#page=9), Journal of Integer Sequences 7 (2004), Article 04.1.3. See Definition 1, Lemma 2.1, Definition 3 and the conjecture after (30).

[2] V. Crispin Quiñonez, [Integrally Closed Monomial Ideals and Powers of Ideals](https://www2.math.su.se/reports/2002/7/2002-7.pdf#page=13), Research Reports in Mathematics 7 (2002), Stockholm University, Theorem 3.8.
