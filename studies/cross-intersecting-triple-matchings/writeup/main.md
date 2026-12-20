# The sharp bound for cross-intersecting matchings of triples

> Technical note for the Lean formalization. The main statement is [`Cross.sharp`](../lean/Sharp.lean). This study has not undergone journal peer review.

**Result.** Füredi, Imolay and Schweitzer conjectured an upper bound on the total number of ordered pairs of distinct blocks in a system of cross-intersecting matchings. We disprove it on nine points. At uniformity three the sharp bound is 24, and the affine plane of order three is the unique system exceeding the proposed bound of 20, up to relabeling and unused points. We also show that 20 is attained and that uniformity three is the first exception.

## 1   The conjecture and the answer

Let $\mathcal{F}$ consist of $t\geq2$ classes of blocks. Each class $C$ contains $d_C\geq2$ pairwise disjoint sets of size $k\geq2$. Every block in one class must meet every block in any other class. Following [1, Section 2.2], call this a cross-intersecting matching. Write

$$S(\mathcal{F})=\sum_{C\in\mathcal{F}}d_C(d_C-1).\qquad (1)$$

In [1, Lemma 7] the authors bound (1) by $(1+\gamma(k))\binom{2k}{k}$ with an exponentially decaying error term. Immediately after (2.1) they conjecture that one can take $\gamma(k)=0$ for every $k$.

**Theorem 1.** For $k=2$ the maximum is six. For $k=3$ every system satisfies exactly one of the following alternatives.

**A.** Its score is at most 20. This bound is attained.

**B.** Its classes are the four parallel classes of the affine plane of order three on nine points, possibly with unused points in the ground set. Its score is 24.

In particular, 22 is impossible. The best error at $k=3$ is $1/5$. This finite exception leaves the decay assertion of Lemma 7 intact and does not settle the separately numbered conjectures on XOR-powers in [1].

## 2   Four parallel classes

Use the nine ordered pairs $(i,j)$ of residues modulo three as points. Take the fibers of each of the four functions

$$i,\qquad j,\qquad j-i,\qquad j+i.\qquad (2)$$

For a fixed function the three fibers are disjoint triples. Any two of the functions are linearly independent over the field of three elements. Prescribing one value of each therefore determines exactly one point. In particular each pair of blocks from different classes meets.

One can visualize each parallel class on the same three-by-three grid. Points with the same value of the corresponding linear form belong to a single block.

These four classes are the familiar parallel classes of the affine plane of order three [3]. The contribution of each class to (1) is six. Consequently

$$S(\mathcal{F})=4\cdot3\cdot2=24>20=\binom{6}{3}.\qquad (3)$$

**Two general facts.** No block can belong to distinct classes. If it did, any other block in the first class would have to be disjoint from it and also meet it as a member of the second class. Moreover, a single block of a different class must supply at least one distinct point to each block of $C$. This gives

$$2\leq d_C\leq k.\qquad (4)$$

Thus at uniformity three we need only consider classes of sizes two and three. We first handle systems in which every class has size two.

## 3   Counting orders and constructing the second value

**Lemma 2.** For every allowed uniformity the number of classes satisfies

$$2t\leq\binom{2k}{k}.\qquad (5)$$

This is the set-pair bound of Bollobás [2]. Here is a direct counting proof. Work on the finite union of the blocks. For each class choose two of its blocks $A,B$ and count orders in which all of $A$ precedes all of $B$, or vice versa.

Among the positions occupied by $A\cup B$, each choice of the first $k$ elements as an unordered set occurs equally often. Indeed, a permutation of the union taking one choice to another, extended by the identity elsewhere, gives a bijection. Hence the fraction of orders counted for one class is $2/\binom{2k}{k}$.

No order contributes to two classes. If it did, choose the names of the two pairs so that $A$ precedes $B$ and $X$ precedes $Y$. Take points

$$x\in A\cap Y,\qquad y\in B\cap X.$$

The two precedence relations put $x$ both before and after $y$. Summing the disjoint fractions proves (5).

If all classes are pairs then $S=2t$. This proves the proposed bound for such systems. By (4) this also covers every system with $k=2$.

**Attainment.** On $2k$ points group every $k$-set with its complement. Two disjoint $k$-sets must be complementary, so blocks in distinct classes always meet. There are $\binom{2k}{k}/2$ classes and the score is $\binom{2k}{k}$. This gives the maximum six for $k=2$ and the value 20 for $k=3$.

## 4   A nine-point reduction

Suppose $k=3$ and some class $C$ contains three blocks. Use these blocks as the rows of an array. Every block outside $C$ must meet each row. Having only three points, it meets each exactly once and lies entirely in the array. This also proves that only nine points of the ground set are used.

Choose another class $D$ and two blocks in it. In each row place their points in columns 0 and 1. Place the remaining point in column 2. Write a transversal as a three-letter word giving its column positions from top to bottom. A block outside $C,D$ must meet the two chosen columns, so its word contains 0 and 1.

**Only one class of size three.** There are $3^3-2\cdot2^3+1=12$ words containing both symbols. By Section 2 the remaining classes do not reuse blocks. Each has size two and contributes one unit per block, giving $S\leq6+2+12=20$.

**At least two classes of size three.** Choose $D$ of size three. Its third block is forced to be the remaining column. Every further word must be a permutation of the three symbols. Let $r$ count the remaining classes and $b$ count their blocks, so $b\leq6$ and $b\leq3r$. Since $d(d-1)=4d-6$ for $d=2,3$,

$$S=12+4b-6r.\qquad (6)$$

For $r\leq1$ this is at most 18. For $r\geq3$ it is again at most 18. If $r=2$, then $S=4b$, which exceeds 20 only when $b=6$. Both remaining classes must then consist of three blocks, and $S=24$.

This proves the numerical bound without any restriction on the original ground set. It remains to determine how the six possible words can split into two classes.

## 5   Rigidity and verification

Partition the six words by the two slopes in (2).

| Slope | Words | Equation |
|---|---|---|
| $+1$ | $012,\ 120,\ 201$ | $j-i=c$ |
| $-1$ | $021,\ 210,\ 102$ | $j+i=c$ |

Every word from the first row agrees somewhere with every word from the second. Indeed, equating the two expressions for $j$ determines $i$ uniquely modulo three. Such words cannot occur together in a class of pairwise disjoint blocks. Each class of size three must therefore be a whole row of the table. The classes $C,D$ already give the horizontal and vertical lines. This proves Theorem 1.

**Formal proof.** The Lean development uses finite sets at the levels of blocks, classes and systems. All hypotheses are visible in `Cross.Valid`. The proof of (5) counts permutations on the finite support and allows arbitrary unused points. The array in Section 4 is an injective map from nine positions into the given ground set.

`Cross.counterexample` refutes the conjecture. The equivalence `Cross.exception` says that precisely the affine systems satisfy the hypotheses and exceed 20 at $k=3$. Theorems `Cross.sharp` and `Cross.runner_up` give the maximum and a witness for the next value.

A separate script enumerates compatible classes on the nine points after the normalization of Section 4. It finds one exceptional system.

Our search through December 19, 2026 found no prior resolution of the conjecture following (2.1) in [1]. Priority is uncertain.

### References

[1] Z. Füredi, A. Imolay and Á. Schweitzer. Clique Number of XOR-Powers of Kneser Graphs. Electronic Journal of Combinatorics 33(2) (2026), P2.47. [DOI](https://doi.org/10.37236/14969) · [Section 2.2, p. 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p47/pdf/#page=5).

[2] B. Bollobás. On generalized graphs. Acta Mathematica Academiae Scientiarum Hungaricae 16 (1965), 447–452. [DOI](https://doi.org/10.1007/BF01904851).

[3] J. Morris. Combinatorics. [Section 18.3, Affine planes](https://opentext.uleth.ca/Combinatorics/sect_triple_projective-Affine.html).
