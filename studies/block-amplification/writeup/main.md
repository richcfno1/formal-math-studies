# From a single strict counterexample to quadratic growth

## What the equivalence says

Call a family **strict** when every point occurs in strictly fewer than half its rows. The ground is finite and a row is a set, with no multiplicity. A map from the ground to a finite label set encodes a partition. A label is hit when it is in the image of the row. Unused labels are harmless. A partition is **strict** when each label is hit in strictly fewer than half the rows. Such a partition forces the family to be strict.

For integers $q,k\ge1$, let $B(q,k)$ mean that every union-closed family of size $M$ admitting a strict partition into at most $k$ blocks satisfies
$$
 M^q < 2^{k^2}.
$$
This also covers sizes zero and one without taking a logarithm. The following conditions are equivalent.

1. Every finite union-closed family of at least two rows has a point in at least half the rows.
2. For every $q\ge1$, $B(q,k)$ holds for all sufficiently large $k$.
3. For every $q\ge1$, $B(q,k)$ holds for arbitrarily large $k$.
4. For each positive integer $C$ there is some positive integer $n$ for which no union-closed family with at least $2^{n^2}$ rows admits a strict partition into at most $Cn$ blocks.

In condition 4 one may instead ask for a **strict family** with at most $Cn$ distinct inclusion-maximal columns. Here a column is the set of rows containing one particular point. This replacement preserves feasibility at each given size threshold and block budget.

The forward implications are immediate. We prove the contrapositive by constructing the families forbidden in 4 from a single counterexample, with a fixed $C$. For any $k\ge C$, take $n=\lfloor k/C\rfloor$. Then $1\le n$, $Cn\le k\le2Cn$, and $M\ge2^{n^2}$ implies $M^{4C^2}\ge2^{k^2}$. This contradicts even condition 3. In particular the construction rules out a uniform subquadratic bound if there is a counterexample.

The quadratic upper bound motivating this question appears in [Long's rank argument, equation (2)](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md). Our proof of the equivalence does not require that bound.

## A binary array at the required scale

Fix a scale $n\ge1$. Choose $d\ge3$ with $2n+2\le2^d\le8n$, for example by using the least eligible exponent. Put $m=2^d-1=2h+1$. Start with the $m$ nonzero binary vectors as both rows and columns, placing a one when their scalar product is one modulo two. The weight of every row and every column is $h+1$, by translation by a vector that flips the scalar product. The one-sided difference of two distinct rows has size $(h+1)/2$, since their sum is another row of weight $h+1$.

For any three rows, at least $h+1$ columns contain two or more ones among them. Indeed for three bits $x,y,z$ the identity
$$
 2\mathbf1_{x+y+z\ge2}+(x\oplus y\oplus z)=x+y+z
$$
reduces this estimate to an upper bound of $h+1$ on the weight of the binary sum. The sum may be zero.

Regularity gives a perfect matching on the ones by Hall's theorem. Delete the matched entries and let $S_a$ be the remaining support in row $a$. Every row and column now has weight $h$. For $a\ne b$,
$$
 |S_a\setminus S_b|\ge (h+1)/2-1\ge m/8,\qquad
 |S_a\triangle S_b|\le h+3.
$$
The number of majority columns of any three distinct rows is at least $h-2$.

## Two kinds of coordinates

Assume that $F$ is a strict union-closed family of size $f\ge2$ on a ground $V$ of size $v$. Define
$$
 r=4f,\qquad w=8(r+5),\qquad I=[r]\times[m],\qquad D=I\times[w].
$$
A source $i=(c,a)\in I$ uses register positions $S_a$. It also marks a set of copy indices
$$
 A_i=\{c\}\times S_a\times[w]\subseteq D.
$$
There is a layer for each nonempty $T\subseteq I$. Each row in the layer is formed by taking the following choices independently.

* **Registers.** Each of the $m$ positions is a single block. It has a common marker and, for each source, a private marker and $m$ data points. If no source in $T$ uses the position, its value is empty. If only $i$ uses it, include the common marker and all points belonging to other sources. Omit the marker of $i$ and choose any subset of its data points. If at least two sources use it, include the full block.
* **Copies.** For each $d'\in D$ use a separate copy of $V$. Every point in a copy has its own block. Put $A_T=\bigcup_{i\in T}A_i$. For $d'\in A_T$ take all of $V$, and otherwise choose any row of $F$.

Unions of rows from layers $T,U$ belong to layer $T\cup U$. The register values assigned to different single sources have full union. For the same source one takes the union of its data. On the copies the assertion follows from union closure and the absorbing value $V$. Thus the union of all the layers is itself union-closed. Encoding the two arrays as sets of tagged positions preserves row counts and unions.

## Bounding every mixed layer

Each one-source layer has size
$$
 N=2^{mh}f^{rmw-hw}.
$$
They are pairwise disjoint. At a position used by the first source, the other row is either empty there or has a different missing private marker. The one-source layers therefore supply $rmN$ distinct rows.

For $|T|\ge2$ let $u_T$ count register positions used by exactly one source in $T$. We have $u_T\le h+3$. For two sources this is the symmetric difference estimate, also valid when the supports agree. For three or more sources fix three. If two of their row indices agree, at least $h$ positions already have two hits. Otherwise the majority estimate gives $h-2$ such positions. Further sources cannot turn a multiple hit into a single hit, and $m-(h-2)=h+3$.

Also
$$
 |A_T|\ge hw + m(r+5).
$$
Indeed, two different sources with the same first index contribute at least $m/8$ new positions before the repetition by $w$. With different first indices their marked sets are disjoint and $h\ge m/8$. This is where strictness of the original counterexample will be useful. It lets us accommodate marked copies while keeping the overall point counts small.

The size of the layer is exactly $2^{m u_T} f^{rmw-|A_T|}$. Dividing by $N$ gives at most
$$
 2^{3m}f^{-m(r+5)}\le 2^{-rm-2m}\le \frac{1}{4\cdot 2^{rm}}.
$$
There are at most $2^{rm}$ layers, so all mixed layers together contribute at most $N/4$ rows, even counted with repetitions. The Lean proof uses integer products and checks $|A_T|\le rmw$ before subtracting.

## Frequency margins

For a block let $s$ be its total hits on the one-source layers. We will have $2s+N\le rmN$ in both cases.

* A register is used by $rh$ sources. Therefore $2s=2rhN=r(m-1)N$.
* Fix a point in a copy. Write $b$ for its degree in $F$. In any layer from a single source that leaves this copy unmarked, the number of hits is $Nb/f$ by the product formula, with $2b\le f-1$. At most $m$ sources mark this copy, since they must have the given first index. Bounding the hits by $N$ for each such source gives
  $$
  2fs \le rm(f-1)N+2fmN \le rmfN-fN.
  $$
  The last inequality uses $r=4f$ and $m\ge1$.

Adding the mixed layers increases twice the number of hits by at most $N/2$. Thus twice the final count is strictly below $rmN$, which is at most the size of the whole family. The proof only uses that $F$ is strict, so the margin in the initial family may be as small as one in the doubled count.

We have $h\ge n$ and $2n+1\le m\le8n$. The final family has at least $2^{mh}\ge2^{n^2}$ rows, with block budget
$$
 m+rmwv\le8(1+rwv)n.
$$
All parameter choices depend only on the starting family and the prescribed scale.

## Passing to distinct maximal columns

Given a strict partition, adjoin a marker for each block to every row that hits it. This transformation is injective and preserves unions. Marker frequencies are exactly the block frequencies. Every old column is contained in its marker column, so each maximal column is equal to a marker column. There are at most as many distinct maximal columns as blocks.

Conversely, in any strict family assign each point to a maximal column containing its own column. Such a column exists by finiteness. A row hitting the block is in that column, so each block is strict. Counting distinct columns avoids any assumption that different points have different incidence patterns.

These two transformations prove the finite equivalence in `large_iff_many`. They need not preserve the ground size. The distinction between a point and a whole block matters throughout the construction. It is also essential that the block frequencies be strictly below one half. With the weak inequality the forward implication from Frankl used here would no longer follow by excluding all families of size at least two.
