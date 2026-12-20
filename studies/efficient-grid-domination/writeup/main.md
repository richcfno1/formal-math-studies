# An exponential lower bound for efficient sets on square grids

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** The predicted count of non-isomorphic $1,2$-efficient dominating sets on a square of side $2^k$ is $2^{k-1}$. We construct at least twice this many classes at side 32. The prediction fails for every $k\geq5$. Our construction encodes a binary word on two families of diagonals. A reflection rule for the word handles all four boundaries. We also prove that the predicted number is a lower bound for every $k\geq1$.

## 1   From words to grids

Let $C(n)$ be the number of such sets up to automorphisms of the square grid. A word of length $r$ will specify a set on a square of side $4r$. Small changes in that word can affect distant vertices.

For example, a three-bit word specifies a set on the $12\times12$ grid. The top row records its bits in order, making it possible to recover the word from the set.

**Theorem 1.** For each positive integer $r$ we have

$$2^r\leq 8C(4r).\qquad (1)$$

The factor eight accounts for the symmetries of the square.

## 2   Which sets and which count?

Use coordinates $(x,y)$ from zero to $n-1$, with $x$ increasing downwards and $y$ increasing to the right. Edges join pairs at Manhattan distance one. Write $N(v)$ for the open neighborhood.

**Definition.** A set $S$ is $1,2$-efficient in the sense of Hedetniemi et al. [1] if

$$\#(N(v)\cap S)=1\quad(v\notin S),\qquad \#(N(v)\cap S)\leq 1\quad(v\in S).$$

Thus $S$ induces isolated vertices and disjoint edges. The independent $[1,2]$-sets of Aleid, Cáceres and Puertas [2] allow two neighbors in $S$ for an outside vertex and require independence inside. The two problems have different local rules.

Two sets are equivalent when a graph automorphism maps one to the other. This interpretation reproduces the four power-of-two entries $1,2,4,8$ in [1, Figure 22]. For side eight the induced subgraphs alone give only two types, as checked in Section 6.

**Conjecture 7.1 of [1].** In the context of Section 7 on the number of sets, the proposed formula reads

$$C(2^k)=2^{k-1}\qquad(k\geq1).\qquad (2)$$

The printed sentence uses “has” with a number. The data in Figure 22 give exact counts. To cover a possible weaker reading we also consider the assertion that there are at least that many classes.

**Theorem 2.** For every $k\geq1$, we have $C(2^k)\geq2^{k-1}$. For every $k\geq5$ the inequality is strict.

## 3   An open neighbor in the plane

First let $w$ be any function from the integers to $\{0,1\}$. In the entire integer lattice mark a vertex $(x,y)$ when either of two rules holds for some integer $t$.

$$A:\quad x+y=4t+1,\qquad x\equiv w(t)\ (\mathrm{mod}\ 2).$$

$$B:\quad y-x=4t+2,\qquad x\equiv 1-w(t)\ (\mathrm{mod}\ 2).$$

Each rule selects alternate vertices along the indicated diagonal. The rules never mark the same vertex because $x+y$ and $y-x$ have the same parity.

**Lemma 3.** Every vertex has exactly one marked neighbor.

**Proof.** At a vertex put $s=x+y$ and $d=y-x$. When $s$ is even, neighboring sums are odd, so only rule $A$ can apply. When $s$ is odd, only rule $B$ can apply. The table lists the only possible locations of the marked neighbor. All residues are taken modulo four.

| Residue | Candidate directions | Common index |
|---|---|---|
| $s=0$ | down, right | $\lfloor (s+1)/4\rfloor$ |
| $s=2$ | up, left | $\lfloor (s-1)/4\rfloor$ |
| $d=1$ | up, right | $\lfloor (d+1)/4\rfloor$ |
| $d=3$ | down, left | $\lfloor (d-1)/4\rfloor$ |

The two candidates lie on the same diagonal and have opposite row parity. Hence the common bit selects exactly one of them.

In the finite square we must prevent an unmarked vertex from losing its only marked neighbor when we cut away the exterior. This determines how we extend the word outside its original range.

## 4   Reflecting across the four sides

Take $n=4r$ and assign the $r$ bits $w(0),\ldots,w(r-1)$ freely. For $0\leq q<r$ extend them by

$$w(-1-q)=1-w(q),\qquad w(r+q)=1-w(r-1-q).\qquad (3)$$

In particular $w(r+q)=w(q-r)$. Values beyond these three blocks are immaterial.

**Lemma 4.** Each vertex just across a side of the square has the same mark as its neighbor inside.

**Proof.** Use a coordinate $t$ along a side, with $0\leq t<n$ and $q=\lfloor t/4\rfloor$. At the top compare $(-1,t)$ with $(0,t)$. At the bottom compare $(n,t)$ with $(n-1,t)$. Interchange coordinates to obtain the left and right pairs. The common marks are as follows, with zero in both omitted residues.

| Side | $t\equiv1$ | $t\equiv2$ |
|---|---|---|
| Top | $1-w(q)$ | $w(q)$ |
| Bottom | $1-w(r+q)$ | $w(r+q)$ |
| Left | $w(q)$ | $1-w(q)$ |
| Right | $w(r+q)$ | $1-w(r+q)$ |

For example, when $t=4q+1$, the left exterior vertex $(t,-1)$ uses rule $B$ with index $-1-q$. Its row is odd, so its mark is $1-w(-1-q)=w(q)$. The interior vertex $(t,0)$ uses rule $A$ with index $q$ and has the same mark. Substitution in the other cases gives the table.

By Lemmas 3 and 4, an unmarked interior vertex keeps its marked neighbor. A marked vertex keeps at most one. This argument covers the corners too.

## 5   Counting distinct classes

**Recovering the word.** At $(0,4i+2)$ for $0\leq i<r$, only rule $B$ can apply. The mark equals $w(i)$. Thus there are at least $2^r$ different labeled solutions.

**Bounding the symmetries.** Every grid automorphism preserves the distance

$$D((x,y),(u,v))=|x-u|+|y-v|.$$

Indeed each step can reduce this quantity by at most one, and there is a step toward any different target reducing it by exactly one. Applying an automorphism and its inverse to shortest walks gives equality of distances.

For $n\geq2$, let $a=(0,0)$ and $b=(0,n-1)$. Each belongs to a pair at distance $2(n-1)$, which forces both coordinates to be extreme. Thus the images of $a,b$ are corners at distance $n-1$, giving four choices followed by two.

An automorphism fixing these two vertices fixes every vertex. Its distances to them determine $(x,y)$ from $x+y$ and $x+n-1-y$. Therefore at most eight automorphisms exist. Each class contains at most eight labeled solutions. To see this, choose a representative. For each solution in the class choose an automorphism taking it to the representative. Two solutions assigned the same automorphism must coincide by taking its inverse image. This proves (1).

**Failure of (2).** Put $r=2^{k-2}$ for $k\geq5$. Then $r>3+(k-1)$, since $8>7$ and each increase of $k$ doubles the left side and adds one to the right. Hence

$$8\cdot 2^{k-1}<2^r\leq 8C(2^k).\qquad (4)$$

At $k=5$ the lower bound is 32 classes, against a prediction of 16. It remains to check the weak inequality for smaller $k$.

## 6   Small squares and independent counts

**Finite certificates.** Store a set by an integer whose bit $nx+y$ indicates membership of $(x,y)$. For $n=2,4,8,16$ the file `Reading.lean` gives respectively $1,2,4,8$ integers. For each mask the local rule is checked at every vertex with all exterior bits set to zero.

For each ordered pair of different masks, compare the first row of the first with all eight oriented sides of the second. Every comparison finds a difference. Indeed the image of the first row must be one of these sides. Distances $t,n-1-t$ to the two image corners force the position of every entry $t$. Thus the supplied sets are pairwise inequivalent. This finishes Theorem 2.

**Independent enumeration.** Start with each possible first row and a zero row above it. Given the previous and current rows, count the neighbors already marked above, to the left and to the right. Discard a row if a count exceeds one. A count of one forbids a mark below. A zero count forces a mark below for an unmarked vertex and allows either choice for a marked vertex. Require a zero row after the last row.

| Side | Labeled solutions | Classes |
|---|---|---|
| $2$ | $4$ | $1$ |
| $4$ | $6$ | $2$ |
| $8$ | $10$ | $4$ |
| $16$ | $22$ | $8$ |

The program `scripts/example.py` identifies classes using the eight square symmetries. It also groups induced subgraphs by their numbers of edges and isolated vertices. At side 32 the 256 word grids alone represent 72 classes. That last count concerns just the construction.

## 7   Lean verification and scope

The namespace `Grid` contains the actual square grid, the local predicate `Efficient` and the quotient count `count`. The predicate `Same` quantifies over all vertex permutations preserving adjacency in both directions. In particular the factor eight in `eight` is proved from the graph. The theorem `orbit_bound` injects each solution into its class paired with an automorphism carrying it to a chosen class representative.

The infinite-plane proof is `plane`. The four boundary comparisons imply `retained`, then `good` proves efficiency on the finite square. The theorem `distinguish` formalizes recovery of the word. The result `exponential` combines the construction and the orbit estimate.

The theorems `Grid.counterexample` and `Grid.atLeast` settle the two readings of Conjecture 7.1. The finite certificates for the latter are checked by kernel reduction.

The finite comparison in `lower_of_certify` uses only the outermost row of each mask to distinguish different classes. This provides a sufficient test. No uniqueness theorem for extending a given first row to an entire efficient set is needed.

Exact counts in Section 6 are independent computational results. Only the lower bounds enter the formal proof. We leave the exact general formula for $C(4r)$ open. A search through December 19, 2026 found no prior resolution of Conjecture 7.1. Priority is uncertain.

### References

[1] J. T. Hedetniemi, K. D. Hedetniemi, S. M. Hedetniemi and S. T. Hedetniemi. 1,2-efficiency in grid graphs. Utilitas Mathematica 124 (2025), 171–187. [DOI](https://doi.org/10.61091/um124-11) · [Definition, p. 171](https://combinatorialpress.com/article/um/volume%20124/12-efficiency-in-grid-graphs.pdf#page=1) · [Figure 22 and Conjecture 7.1, p. 184](https://combinatorialpress.com/article/um/volume%20124/12-efficiency-in-grid-graphs.pdf#page=14).

[2] S. A. Aleid, J. Cáceres and M. L. Puertas. Quasi-efficient domination in grids. [arXiv:1604.08521](https://arxiv.org/abs/1604.08521), 2016.

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
