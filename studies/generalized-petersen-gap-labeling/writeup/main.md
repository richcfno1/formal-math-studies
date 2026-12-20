# Gap-vertex numbers of generalized Petersen graphs

> Technical notes for the [Lean formalization](../README.md). This independent reproof is an informal, unreviewed exposition. No priority claim is made.

[Sundarrajan and Murugan, Conjecture 4.1](https://combinatorialpress.com/ars-articles/volume-168/gap-vertex-labellings-of-generalized-petersen-graphs/) asks for the remaining ternary labelings. [Troy Valiyaparampil’s public proof and Lean archive](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.0) already give the complete answer. We describe a separate construction using two periodic sequences of labels and modular arithmetic.

## 1. The statement and label conventions

For integers $n\ge3$ and $1\le k<n/2$ use vertices $v_i,u_i$ indexed modulo $n$. The three sets of edges are $v_iv_{i+1}$, $v_iu_i$ and $u_iu_{i+k}$. A labeling assigns one of $1,\ldots,q$ to each vertex. Its induced color at each vertex is the range of the three labels on its **open** neighborhood. The least $q$ allowing distinct induced colors at the ends of every edge is

- four for $(n,k)=(3,1)$ and $(6,2)$,
- two if $n$ is even and $k$ is odd,
- three in all other cases.

The calculation in [Petersen.lean](../lean/Petersen.lean) replaces the labels by $0,\ldots,q-1$ using `GP.equivalent`. Let $x_i,y_i$ be the new outer and inner labels. For $R(a,b,c)=\max(a,b,c)-\min(a,b,c)$ the two colors are

$$C_i=R(x_{i-1},x_{i+1},y_i),\qquad D_i=R(y_{i-k},y_{i+k},x_i).$$

The property `GP.Proper` requires $C_i\ne C_{i+1}$, $D_i\ne D_{i+k}$ and $C_i\ne D_i$ for every integer $i$. The two sequences must be $n$-periodic. This formulation also allows several disjoint inner cycles.

## 2. Small palettes and two exceptions

One label gives only one color. With two labels the colors are zero and one, so $C_i$ must alternate and $D_i$ must be its complement. The outer cycle forces even $n$, while the inner edge test forces odd $k$. Conversely, take $x_i=i\bmod 2$ and $y_i=1$. The resulting colors are $C_i=x_i$ and $D_i=1-x_i$, as required.

In either exceptional graph each inner triangle must have three distinct colors. For a ternary palette, a list of the three labels on one inner triangle and those on its three spoke partners has $3^6=729$ possibilities. Filtering by the inner color test leaves sixty lists. [Forbidden.lean](../lean/Forbidden.lean) proves completeness of this filter before the finite rejection step. No surviving list works for $P(3,1)$, and no ordered pair of surviving lists works for $P(6,2)$. These tests check all remaining edges. [Words.lean](../lean/Words.lean) checks explicit four-label witnesses for both cases.

## 3. A periodic three-label construction

Take $ak\equiv b\pmod n$ and let $z_i$ be the residue of $ai$ in $[0,n)$. Set $x_i=f(z_i)$ and $y_i=0$, using an $n$-periodic profile $f$ taking the values $2,1,0$ on successive half-open intervals. With $M(z)=\max(f(z-a),f(z+a))$ the colors are $M(z_i)$ and $f(z_i)$. Thus it suffices to check

$$f(z)\ne f(z+b),\qquad M(z)\ne f(z),\qquad M(z)\ne M(z+a).$$

The two rows below give conditions that imply all three tests.

| Cut points in $[0,n)$ | Range of $a/n$ | Range of $b/n$ |
| --- | --- | --- |
| $n/5,3n/5$ | $[2/5,3/5]$ | $[2/5,3/5]$ |
| $n/3,2n/3$ | $[4/9,5/9]$ | $[1/3,2/3]$ |

[Templates.lean](../lean/Templates.lean) normalizes the shifted residues and splits at the two cut points to establish the inequalities. Interchanging the roles of the labeled and zero layers interchanges $a,b$ in the local tests. This supplies a third admissible range, reversing the two intervals in the second row.

## 4. Finding the strides

Choose integers $s\ge0,j$ with $s\equiv n\pmod 2$ and $k-j$ odd. Set

$$2a=n-s,\qquad 2b=n-(sk-jn).$$

Then $ak-b=n(k-j-1)/2$ is a multiple of $n$. The sufficient conditions on the strides become

$$ds\le n,\qquad e\,|sk-jn|\le n,\qquad (d,e)\in\{(9,3),(5,5),(3,9)\}.$$

For $n\ge54$, set aside $k=2$, $2k+1=n$ and the binary cases. The following two estimates treat the ends of the range.

- If $k$ is even and $18k\le n$, then $k\ge4$. Set $j=1$ and round $n/k$ down to the largest integer $s$ of the parity of $n$. Now $3s\le n$ and $0\le n-sk<2k\le n/9$.
- If $n$ is odd and $36k\ge17n$, let $D=n-2k$. Then $3\le D\le n/18$. Round $n/D$ down to the largest $s\equiv2k+3\pmod4$ and put $j=(s-1)/2$. This ensures the required parities and $3s\le n$. Also $2(sk-jn)=n-sD$ lies in $[0,4D)$, giving the required error.

The other ranges have short interval covers. Each pair $(s,j)$ covers $k/n$ between $(j-1/e)/s$ and $(j+1/e)/s$ when $ds\le n$. For example, for odd $n,k$ the choices $(s,j,d,e)=(1,0,9,3),(5,2,9,3),(17,8,3,9)$ cover $[0,17/36]$. The first ends at $1/3$, the second runs from $1/3$ to $7/15$, and the third runs from $71/153$ to $73/153$. [Arithmetic.lean](../lean/Arithmetic.lean) checks this cover and the nine- and seven-case covers for the two remaining parities in `middle10` and `middle00`. [Small.lean](../lean/Small.lean) handles the smaller orders with a table of slopes and additional explicit pairs of words.

## 5. Step two and the last odd step

For $k=2$ a test of the three outgoing edges at $i$ uses labels from $i-2$ through $i+4$. In each layer of the four seed pairs of lengths 15 through 18 the entries at $j,j+4$ agree for $0\le j\le5$. Prepend a copy of the first four entries in each layer. Every length-seven window of the new cyclic words occurs in the old ones. For a window crossing from the prepended block to the original start, the initial agreement compares the six possible trailing entries. At the other seam the prepended entries repeat the previous beginning.

The same initial agreement holds after insertion, so induction adds any multiple of four to the seed length. [Extend.lean](../lean/Extend.lean) proves preservation of the local tests and [Step.lean](../lean/Step.lean) supplies the seeds and the short cases except the obstruction at $n=6$.

Finally, when $2k+1=n\ge5$, take the step-two labeling $x,y$ and use $y_{-2i},x_{-2i}$ in that order. A step of one now traverses a step of minus two, and a step of $k$ traverses a step of one modulo $n$. This exchanges the two layers while preserving all color comparisons. [Answer.lean](../lean/Answer.lean) combines these alternatives and proves minimality in `GP.classification` and `GP.solution`.
