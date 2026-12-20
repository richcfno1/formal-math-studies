# Extended irregular domination of cycles of order divisible by four

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We construct an optimal extended irregular dominating labeling of $C_{4n}$ for every $n\geq3$. This proves Conjecture 10 of Mella and Pasotti [1]. The solution uses twelve families of arithmetic progressions and a bounded number of additional centers. The appendices give all data. Lean verifies all sizes.

## 1   The result

A center carrying the integer label $j\geq0$ covers precisely the vertices at graph distance $j$. Choose distinct centers with distinct labels, including zero. The aim is to cover the whole graph with as few centers as possible. Write $\gamma_e$ for this minimum when a labeling exists.

**Theorem 1.** For positive $n$, the cycle $C_{4n}$ admits such a labeling if and only if $n\geq3$. In this range,

$$\gamma_e(C_{4n})=2n+1.\qquad (1)$$

In any feasible labeling the labels $0,\ldots,2n$ all occur. Each vertex is covered exactly once.

**Example.** For $C_{12}$ put labels $0,1,\ldots,6$ at centers $0,8,1,5,9,11,4$, respectively. The covered vertex sets in that order are $\{0\},\{7,9\},\{11,3\},\{2,8\},\{5,1\},\{6,4\},\{10\}$.

## 2   Necessary conditions

Put $N=4n$ and identify the vertices with the residues $0,\ldots,N-1$. A center $y$ carrying $j$ contributes the following subset, with arithmetic modulo $N$.

$$E(y,j)=\{y-j,y+j\}\quad(0\leq j\leq2n).\qquad (2)$$

Indeed, a shortest path is one of the two arcs between its endpoints. The two indicated vertices coincide exactly for $j=0$ and $j=2n$. Any label larger than the diameter covers nothing.

There are only $2n+1$ useful labels. Taken together, they can cover at most

$$1+2(2n-1)+1=4n$$

vertices. Consequently all must occur, and their sets must be pairwise disjoint. This gives the lower bound in (1). Useless labels can be dropped. To prove equality it suffices to give distinct centers $y_j$ whose sets (2) partition the cycle.

**The two exceptions.** In $C_4$ the two vertices covered by label 1 are antipodal. The two remaining vertices are also antipodal, forcing the centers for 0 and 2 to coincide.

In $C_8$ the four vertices of either parity form a square in their cyclic order. Labels 1 and 3 each cover an edge of one of these squares, and 2 covers a diagonal. If the edges lie in different squares, neither square has room for that diagonal. In the same square the edges must be opposite. If the first edge is $\{y-1,y+1\}$, its opposite is $\{y-3,y+3\}$. The only possible center for label 3 on this edge is $y$, already used for 1.

**Small sizes.** Appendix B supplies centers in increasing order of the label for $3\leq n<24$. In each line the entries are distinct, and the union in (2) has size $4n$. For example, at $n=3$ the seven sets are

$$\{0\},\{7,9\},\{3,11\},\{2,8\},\{1,5\},\{4,6\},\{10\}.$$

## 3   A construction with twelve moving rows

For $n\geq24$ write $n=6q+24+r$, with $0\leq r<6$. Choose the table in Appendix A indexed by $r$. Its seven columns are $c,y,a,j,t,k,s$. A row specifies $tq+k$ centers with their labels. For $0\leq i<tq+k$ put

$$Y_i=cq+y+si,\qquad J_i=aq+j+2i.\qquad (3)$$

When $s=0$ the row has one term. Twelve rows have $s=\pm1$ and $t=1$. The number of one-term rows is 25, except for residues 2 and 4 where it is 26. The latter two tables separate one additional term at the cut between $N-1$ and 0.

**Why these increments?** Each moving row has consecutive centers and labels of one parity. Its two endpoint sequences have increments $s-2$ and $s+2$. One fills a consecutive interval, the other fills a single residue class modulo 3. Three such sparse sequences can occupy the same interval without collision. When $q$ increases by 1, the number of labels grows by twelve and the number of vertices by twenty-four.

**Example.** In the table for $r=0$, the first row gives $Y_i=1+i$ and $J_i=3+2i$ for $0\leq i<q+2$. Its two sequences of endpoints are

$$24q+94-i,\qquad 4+3i.$$

The sparse sequences of rows 2 and 3 are $3q+8-3i$ and $3q+9-3i$. Together the first three sparse sequences occupy three different residues. Their union is the interval from 4 through $3q+9$.

To find the tables, we first arranged the intervals according to the coefficients of $q$. Small shifts then aligned the residue classes. A finite Boolean satisfiability search placed the remaining labels near the boundaries. The next section provides a direct check of the resulting formulas.

## 4   Verification for all parameters

Each row produces progressions of centers, labels and endpoints. For endpoints use $Y_i+J_i$ and $Y_i-J_i$. Keep only the plus sign for labels $0$ and $2n$. For each progression add or subtract $N=24q+96+4r$ if needed to put its first term at $q=0$ in range. Use that same correction throughout the progression for every $q$.

A progression has first term $F=Aq+B$, increment $d$ and length $T=tq+k$. Use $d=0$ for rows with $s=0$. Its extreme terms are $F$ and $F+d(T-1)$. Check that both belong to $[0,N)$ for centers and endpoints, and $[0,2n+1)$ for labels. For affine functions, $U<V$ on $q\geq0$ follows if $U(0)<V(0)$ and the slope of $U$ is at most that of $V$.

Within each of the three lists compare every pair of progressions. First check whether one maximum is strictly below the other minimum. Otherwise use $h=2$ or $3$ and check

$$h\mid d_1,\quad h\mid d_2,\quad h\mid A_1-A_2,\quad h\nmid B_1-B_2.\qquad (4)$$

These tests guarantee disjointness. The table counts the pairs certified by each test, in order. All progressions of length greater than one have nonzero increment.

| $r$ | Intervals | $h=2$ | $h=3$ |
|---|---|---|---|
| 0 | 3870 | 6 | 12 |
| 1 | 3864 | 6 | 18 |
| 2 | 4085 | 7 | 15 |
| 3 | 3867 | 6 | 15 |
| 4 | 4083 | 7 | 17 |
| 5 | 3867 | 6 | 15 |

Summing $T$ gives $12q+49+2r$ labels. The endpoints number twice this sum minus two, exactly $N$. Disjointness and the bounds prove full coverage. The centers are distinct, completing the proof of Theorem 1.

## 5   Scope and verification

Mella and Pasotti [1] give Definition 1 on p. 718, followed by the zero-label convention. Their Conjecture 10 on p. 735 concerns all $C_{4n}$ with $n\geq3$. It appears as Conjecture 6.1 in the preprint. The adjacent path conjecture is separate. The strong-starter construction of Wang, Feng, Liu and Sun [2] treats cycles of odd order and of twice odd order.

**Formal statement.** In Lean, `Cycles.Extended` describes a list of center-label pairs. Both projections are duplicate-free. Nonnegative labels, the presence of zero and exact-distance coverage are explicit. No upper bound on the labels or uniqueness of coverage is assumed. The theorems `Cycles.shortest` and `Cycles.shortest_le` identify the distance with minimum walk length along cycle edges.

`Cycles.main` proves the published conjecture. Theorems `Cycles.solution` and `Cycles.classification` give the exact optimum and the two exceptions. The proof of `Cycles.unique_cover` works for every feasible labeling.

**Reproduction.** The progressions in `Remainders.lean` and the small lists in `Small.lean` supply all data in the appendices. Ordinary kernel reduction verifies the integer tests. A separate Python program reproduced the table of pair counts and tested the resulting labelings for $3\leq n\leq605$.

The program accepts an optional argument $n$. It prints the centers in label order. Formula (3) gives constant-time access to a center once its row and offset are known. Producing the whole labeling takes linear time in the number of vertices.

A search through December 19, 2026 found no earlier solution to Conjecture 10. This does not establish priority.

### References

[1] L. Mella and A. Pasotti. The extended irregular domination problem. Communications in Combinatorics and Optimization 11(3) (2026), 717–737. [DOI](https://doi.org/10.22049/cco.2024.30046.2289) · [Conjecture 10, p. 735](https://comb-opt.azaruniv.ac.ir/article_14870_c288dce3f5a09781bc4edd1e96a1ffce.pdf#page=19) · [Preprint, p. 17](https://arxiv.org/pdf/2410.04782#page=17).

[2] X. Wang, T. Feng, H. Liu and W. Sun. Existence of strong starters in finite abelian groups. [arXiv:2611.35827](https://arxiv.org/abs/2611.35827), 2026.

## Appendix A    Tables for residues 0 and 1

Use $n=6q+24+r$. Read each row according to (3).

| r = 0 | | | | | | | r = 1 | | | | | | |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c | y | a | j | t | k | s | c | y | a | j | t | k | s |
| 0 | 1 | 0 | 3 | 1 | 2 | 1 | 0 | 0 | 0 | 3 | 1 | 2 | 1 |
| 3 | 10 | 0 | 2 | 1 | 2 | -1 | 3 | 12 | 0 | 2 | 1 | 2 | -1 |
| 5 | 19 | 2 | 10 | 1 | 2 | -1 | 5 | 18 | 2 | 10 | 1 | 2 | -1 |
| 12 | 50 | 2 | 11 | 1 | 2 | 1 | 12 | 51 | 2 | 11 | 1 | 2 | 1 |
| 10 | 41 | 4 | 18 | 1 | 2 | 1 | 10 | 42 | 4 | 19 | 1 | 2 | 1 |
| 18 | 70 | 4 | 19 | 1 | 2 | -1 | 13 | 54 | 4 | 18 | 1 | 3 | 1 |
| 11 | 45 | 6 | 26 | 1 | 2 | 1 | 11 | 46 | 6 | 28 | 1 | 2 | 1 |
| 2 | 7 | 6 | 27 | 1 | 2 | -1 | 5 | 20 | 6 | 27 | 1 | 2 | 1 |
| 22 | 88 | 8 | 35 | 1 | 2 | -1 | 22 | 90 | 8 | 36 | 1 | 2 | -1 |
| 6 | 26 | 8 | 34 | 1 | 2 | 1 | 6 | 25 | 8 | 35 | 1 | 2 | 1 |
| 24 | 95 | 10 | 43 | 1 | 2 | -1 | 24 | 99 | 10 | 44 | 1 | 2 | -1 |
| 7 | 30 | 10 | 42 | 1 | 2 | 1 | 7 | 30 | 10 | 43 | 1 | 3 | 1 |
| 9 | 37 | 0 | 0 | 0 | 1 | 0 | 8 | 33 | 0 | 0 | 0 | 1 | 0 |
| 14 | 55 | 0 | 1 | 0 | 1 | 0 | 14 | 58 | 0 | 1 | 0 | 1 | 0 |
| 2 | 8 | 2 | 6 | 0 | 1 | 0 | 2 | 10 | 2 | 6 | 0 | 1 | 0 |
| 1 | 3 | 2 | 7 | 0 | 1 | 0 | 1 | 2 | 2 | 7 | 0 | 1 | 0 |
| 12 | 49 | 2 | 8 | 0 | 1 | 0 | 12 | 50 | 2 | 8 | 0 | 1 | 0 |
| 19 | 76 | 2 | 9 | 0 | 1 | 0 | 22 | 91 | 2 | 9 | 0 | 1 | 0 |
| 4 | 17 | 4 | 14 | 0 | 1 | 0 | 4 | 16 | 4 | 14 | 0 | 1 | 0 |
| 10 | 40 | 4 | 15 | 0 | 1 | 0 | 13 | 53 | 4 | 15 | 0 | 1 | 0 |
| 0 | 0 | 4 | 16 | 0 | 1 | 0 | 10 | 40 | 4 | 16 | 0 | 1 | 0 |
| 13 | 53 | 4 | 17 | 0 | 1 | 0 | 7 | 29 | 4 | 17 | 0 | 1 | 0 |
| 11 | 43 | 6 | 22 | 0 | 1 | 0 | 17 | 71 | 6 | 23 | 0 | 1 | 0 |
| 14 | 56 | 6 | 23 | 0 | 1 | 0 | 2 | 8 | 6 | 24 | 0 | 1 | 0 |
| 23 | 92 | 6 | 24 | 0 | 1 | 0 | 23 | 95 | 6 | 25 | 0 | 1 | 0 |
| 5 | 20 | 6 | 25 | 0 | 1 | 0 | 14 | 57 | 6 | 26 | 0 | 1 | 0 |
| 19 | 77 | 8 | 30 | 0 | 1 | 0 | 6 | 22 | 8 | 31 | 0 | 1 | 0 |
| 22 | 89 | 8 | 31 | 0 | 1 | 0 | 19 | 81 | 8 | 32 | 0 | 1 | 0 |
| 16 | 64 | 8 | 32 | 0 | 1 | 0 | 19 | 78 | 8 | 33 | 0 | 1 | 0 |
| 12 | 48 | 8 | 33 | 0 | 1 | 0 | 1 | 3 | 8 | 34 | 0 | 1 | 0 |
| 7 | 28 | 10 | 38 | 0 | 1 | 0 | 7 | 27 | 10 | 39 | 0 | 1 | 0 |
| 10 | 38 | 10 | 39 | 0 | 1 | 0 | 10 | 41 | 10 | 40 | 0 | 1 | 0 |
| 14 | 57 | 10 | 40 | 0 | 1 | 0 | 10 | 39 | 10 | 41 | 0 | 1 | 0 |
| 20 | 81 | 10 | 41 | 0 | 1 | 0 | 20 | 83 | 10 | 42 | 0 | 1 | 0 |
| 8 | 32 | 12 | 46 | 0 | 1 | 0 | 5 | 19 | 12 | 48 | 0 | 1 | 0 |
| 23 | 93 | 12 | 47 | 0 | 1 | 0 | 17 | 70 | 12 | 49 | 0 | 1 | 0 |
| 5 | 21 | 12 | 48 | 0 | 1 | 0 | 12 | 49 | 12 | 50 | 0 | 1 | 0 |

## Appendix A    Tables for residues 2 and 3

Use $n=6q+24+r$. Read each row according to (3).

| r = 2 | | | | | | | r = 3 | | | | | | |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c | y | a | j | t | k | s | c | y | a | j | t | k | s |
| 0 | 1 | 0 | 3 | 1 | 2 | 1 | 0 | 0 | 0 | 2 | 1 | 3 | 1 |
| 3 | 11 | 0 | 2 | 1 | 2 | -1 | 3 | 13 | 0 | 3 | 1 | 2 | -1 |
| 5 | 19 | 2 | 11 | 1 | 2 | -1 | 5 | 21 | 2 | 12 | 1 | 2 | -1 |
| 12 | 53 | 2 | 10 | 1 | 3 | 1 | 12 | 55 | 2 | 11 | 1 | 3 | 1 |
| 10 | 44 | 4 | 20 | 1 | 2 | 1 | 10 | 47 | 4 | 21 | 1 | 2 | 1 |
| 13 | 57 | 4 | 19 | 1 | 3 | 1 | 13 | 60 | 4 | 20 | 1 | 3 | 1 |
| 11 | 49 | 6 | 28 | 1 | 2 | 1 | 11 | 51 | 6 | 30 | 1 | 2 | 1 |
| 5 | 21 | 6 | 29 | 1 | 2 | 1 | 5 | 22 | 6 | 29 | 1 | 3 | 1 |
| 22 | 94 | 8 | 37 | 1 | 2 | -1 | 22 | 97 | 8 | 38 | 1 | 3 | -1 |
| 6 | 26 | 8 | 36 | 1 | 3 | 1 | 6 | 28 | 8 | 39 | 1 | 2 | 1 |
| 0 | 0 | 10 | 46 | 0 | 1 | 0 | 24 | 106 | 10 | 48 | 1 | 2 | -1 |
| 24 | 103 | 10 | 48 | 1 | 1 | -1 | 7 | 32 | 10 | 47 | 1 | 3 | 1 |
| 7 | 30 | 10 | 45 | 1 | 3 | 1 | 17 | 76 | 0 | 0 | 0 | 1 | 0 |
| 8 | 35 | 0 | 0 | 0 | 1 | 0 | 20 | 88 | 0 | 1 | 0 | 1 | 0 |
| 17 | 72 | 0 | 1 | 0 | 1 | 0 | 2 | 11 | 2 | 7 | 0 | 1 | 0 |
| 2 | 9 | 2 | 6 | 0 | 1 | 0 | 1 | 3 | 2 | 8 | 0 | 1 | 0 |
| 6 | 25 | 2 | 7 | 0 | 1 | 0 | 12 | 54 | 2 | 9 | 0 | 1 | 0 |
| 12 | 52 | 2 | 8 | 0 | 1 | 0 | 22 | 98 | 2 | 10 | 0 | 1 | 0 |
| 1 | 3 | 2 | 9 | 0 | 1 | 0 | 4 | 19 | 4 | 16 | 0 | 1 | 0 |
| 10 | 41 | 4 | 15 | 0 | 1 | 0 | 18 | 81 | 4 | 17 | 0 | 1 | 0 |
| 13 | 56 | 4 | 16 | 0 | 1 | 0 | 7 | 31 | 4 | 18 | 0 | 1 | 0 |
| 4 | 17 | 4 | 17 | 0 | 1 | 0 | 4 | 18 | 4 | 19 | 0 | 1 | 0 |
| 1 | 4 | 4 | 18 | 0 | 1 | 0 | 11 | 49 | 6 | 25 | 0 | 1 | 0 |
| 17 | 76 | 6 | 24 | 0 | 1 | 0 | 23 | 104 | 6 | 26 | 0 | 1 | 0 |
| 17 | 74 | 6 | 25 | 0 | 1 | 0 | 14 | 63 | 6 | 27 | 0 | 1 | 0 |
| 15 | 65 | 6 | 26 | 0 | 1 | 0 | 23 | 103 | 6 | 28 | 0 | 1 | 0 |
| 2 | 6 | 6 | 27 | 0 | 1 | 0 | 19 | 86 | 8 | 34 | 0 | 1 | 0 |
| 19 | 83 | 8 | 32 | 0 | 1 | 0 | 15 | 67 | 8 | 35 | 0 | 1 | 0 |
| 19 | 81 | 8 | 33 | 0 | 1 | 0 | 1 | 5 | 8 | 36 | 0 | 1 | 0 |
| 15 | 63 | 8 | 34 | 0 | 1 | 0 | 19 | 85 | 8 | 37 | 0 | 1 | 0 |
| 12 | 51 | 8 | 35 | 0 | 1 | 0 | 7 | 30 | 10 | 43 | 0 | 1 | 0 |
| 10 | 43 | 10 | 41 | 0 | 1 | 0 | 21 | 94 | 10 | 44 | 0 | 1 | 0 |
| 20 | 87 | 10 | 42 | 0 | 1 | 0 | 14 | 64 | 10 | 45 | 0 | 1 | 0 |
| 10 | 42 | 10 | 43 | 0 | 1 | 0 | 17 | 77 | 10 | 46 | 0 | 1 | 0 |
| 14 | 61 | 10 | 44 | 0 | 1 | 0 | 2 | 9 | 12 | 52 | 0 | 1 | 0 |
| 5 | 20 | 12 | 50 | 0 | 1 | 0 | 2 | 7 | 12 | 53 | 0 | 1 | 0 |
| 2 | 8 | 12 | 51 | 0 | 1 | 0 | 9 | 40 | 12 | 54 | 0 | 1 | 0 |
| 16 | 71 | 12 | 52 | 0 | 1 | 0 |  |  |  |  |  |  |  |

## Appendix A    Tables for residues 4 and 5

Use $n=6q+24+r$. Read each row according to (3).

| r = 4 | | | | | | | r = 5 | | | | | | |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c | y | a | j | t | k | s | c | y | a | j | t | k | s |
| 0 | 1 | 0 | 2 | 1 | 3 | 1 | 0 | 1 | 0 | 2 | 1 | 3 | 1 |
| 3 | 14 | 0 | 3 | 1 | 2 | -1 | 3 | 13 | 0 | 3 | 1 | 2 | -1 |
| 5 | 22 | 2 | 12 | 1 | 2 | -1 | 5 | 22 | 2 | 11 | 1 | 3 | -1 |
| 12 | 58 | 2 | 11 | 1 | 3 | 1 | 12 | 59 | 2 | 12 | 1 | 3 | 1 |
| 10 | 47 | 4 | 21 | 1 | 3 | 1 | 10 | 48 | 4 | 21 | 1 | 3 | 1 |
| 13 | 62 | 4 | 20 | 1 | 3 | 1 | 13 | 64 | 4 | 22 | 1 | 3 | 1 |
| 11 | 53 | 6 | 31 | 1 | 2 | 1 | 11 | 54 | 6 | 31 | 1 | 3 | 1 |
| 5 | 23 | 6 | 30 | 1 | 3 | 1 | 5 | 25 | 6 | 32 | 1 | 2 | 1 |
| 22 | 101 | 8 | 40 | 1 | 2 | -1 | 22 | 104 | 8 | 40 | 1 | 3 | -1 |
| 6 | 28 | 8 | 39 | 1 | 3 | 1 | 6 | 29 | 8 | 41 | 1 | 3 | 1 |
| 0 | 0 | 10 | 49 | 0 | 1 | 0 | 24 | 115 | 10 | 50 | 1 | 3 | -1 |
| 24 | 111 | 10 | 51 | 1 | 2 | -1 | 7 | 33 | 10 | 51 | 1 | 3 | 1 |
| 7 | 32 | 10 | 48 | 1 | 3 | 1 | 11 | 52 | 0 | 0 | 0 | 1 | 0 |
| 3 | 15 | 0 | 0 | 0 | 1 | 0 | 22 | 106 | 0 | 1 | 0 | 1 | 0 |
| 20 | 91 | 0 | 1 | 0 | 1 | 0 | 2 | 11 | 2 | 7 | 0 | 1 | 0 |
| 2 | 12 | 2 | 7 | 0 | 1 | 0 | 19 | 91 | 2 | 8 | 0 | 1 | 0 |
| 19 | 89 | 2 | 8 | 0 | 1 | 0 | 6 | 28 | 2 | 9 | 0 | 1 | 0 |
| 12 | 57 | 2 | 9 | 0 | 1 | 0 | 1 | 4 | 2 | 10 | 0 | 1 | 0 |
| 1 | 4 | 2 | 10 | 0 | 1 | 0 | 4 | 19 | 4 | 17 | 0 | 1 | 0 |
| 4 | 20 | 4 | 16 | 0 | 1 | 0 | 3 | 14 | 4 | 18 | 0 | 1 | 0 |
| 13 | 61 | 4 | 17 | 0 | 1 | 0 | 13 | 62 | 4 | 19 | 0 | 1 | 0 |
| 10 | 46 | 4 | 18 | 0 | 1 | 0 | 18 | 86 | 4 | 20 | 0 | 1 | 0 |
| 4 | 19 | 4 | 19 | 0 | 1 | 0 | 11 | 51 | 6 | 27 | 0 | 1 | 0 |
| 14 | 65 | 6 | 26 | 0 | 1 | 0 | 15 | 72 | 6 | 28 | 0 | 1 | 0 |
| 17 | 81 | 6 | 27 | 0 | 1 | 0 | 17 | 82 | 6 | 29 | 0 | 1 | 0 |
| 2 | 9 | 6 | 28 | 0 | 1 | 0 | 2 | 9 | 6 | 30 | 0 | 1 | 0 |
| 23 | 106 | 6 | 29 | 0 | 1 | 0 | 19 | 92 | 8 | 36 | 0 | 1 | 0 |
| 19 | 90 | 8 | 35 | 0 | 1 | 0 | 12 | 57 | 8 | 37 | 0 | 1 | 0 |
| 6 | 26 | 8 | 36 | 0 | 1 | 0 | 19 | 93 | 8 | 38 | 0 | 1 | 0 |
| 22 | 102 | 8 | 37 | 0 | 1 | 0 | 16 | 77 | 8 | 39 | 0 | 1 | 0 |
| 1 | 5 | 8 | 38 | 0 | 1 | 0 | 10 | 47 | 10 | 46 | 0 | 1 | 0 |
| 10 | 45 | 10 | 44 | 0 | 1 | 0 | 7 | 32 | 10 | 47 | 0 | 1 | 0 |
| 7 | 31 | 10 | 45 | 0 | 1 | 0 | 0 | 0 | 10 | 48 | 0 | 1 | 0 |
| 21 | 98 | 10 | 46 | 0 | 1 | 0 | 17 | 80 | 10 | 49 | 0 | 1 | 0 |
| 14 | 67 | 10 | 47 | 0 | 1 | 0 | 2 | 7 | 12 | 56 | 0 | 1 | 0 |
| 15 | 70 | 12 | 54 | 0 | 1 | 0 | 5 | 23 | 12 | 57 | 0 | 1 | 0 |
| 19 | 88 | 12 | 55 | 0 | 1 | 0 | 23 | 112 | 12 | 58 | 0 | 1 | 0 |
| 11 | 51 | 12 | 56 | 0 | 1 | 0 |  |  |  |  |  |  |  |

## Appendix B    Centers for the small cycles

Each row lists $y_0,y_1,\ldots,y_{2n}$ in order. Check the pairs by (2).

| $n$ | $y_0,\ldots,y_{2n}$ |
|---|---|
| 3 | 0 8 1 5 9 11 4 |
| 4 | 0 7 13 10 5 15 8 12 4 |
| 5 | 0 6 10 18 13 8 5 17 14 7 4 |
| 6 | 0 6 11 18 16 22 17 21 2 10 12 19 4 |
| 7 | 0 26 6 19 15 7 9 17 21 14 16 3 5 22 4 |
| 8 | 0 2 4 1 3 24 20 15 19 14 31 7 5 29 6 30 28 |
| 9 | 0 2 4 1 3 10 14 18 24 21 19 8 34 5 9 6 33 7 32 |
| 10 | 0 21 28 38 12 33 13 6 10 36 27 22 3 23 18 9 30 26 7 2 32 |
| 11 | 0 42 13 30 10 26 29 9 40 43 39 36 5 32 6 25 23 11 4 37 33 3 20 |
| 12 | 0 22 40 19 13 32 5 12 6 41 30 18 42 26 1 16 9 43 15 37 23 31 2 11 20 |
| 13 | 0 21 8 15 1 51 25 9 7 18 13 2 29 46 49 23 37 12 6 17 5 11 4 16 20 3 40 |
| 14 | 0 44 15 27 46 20 10 21 39 55 11 33 14 50 24 34 52 1 16 42 12 30 7 29 35 2 9 26 48 |
| 15 | 0 30 14 58 18 57 2 56 59 15 25 9 31 10 39 33 29 22 8 23 7 20 6 17 45 11 4 44 5 3 40 |
| 16 | 0 45 21 23 56 60 9 20 3 7 19 28 22 15 4 63 41 25 40 57 12 26 8 47 11 24 59 34 17 2 6 10 36 |
| 17 | 0 32 39 45 23 54 40 50 5 49 46 6 20 66 8 67 12 18 43 2 24 3 25 15 30 55 65 56 38 16 37 57 41 51 36 |
| 18 | 0 68 56 36 16 19 12 66 69 22 18 5 15 42 35 38 1 9 53 44 10 30 65 60 8 23 48 20 6 17 49 11 4 43 7 3 32 |
| 19 | 0 19 60 51 59 52 13 44 64 14 63 15 5 73 16 7 17 29 57 47 18 66 10 67 37 34 53 70 43 71 6 4 38 74 50 75 65 28 12 |
| 20 | 0 21 77 16 25 73 12 69 33 68 22 13 2 78 44 30 53 34 5 52 29 64 61 49 10 56 9 20 8 23 57 59 6 17 50 11 4 18 15 3 48 |
| 21 | 0 9 25 35 26 34 27 67 17 68 41 69 40 4 49 39 72 62 73 63 22 74 21 42 65 43 8 77 29 7 16 47 15 48 14 75 1 50 23 51 32 30 56 |
| 22 | 0 49 62 10 6 51 24 1 14 2 22 25 21 16 45 19 87 3 5 61 46 83 65 12 4 13 43 17 26 80 9 58 81 30 7 20 76 56 15 8 85 11 37 27 40 |
| 23 | 0 43 52 61 53 60 31 73 54 68 6 67 7 66 62 8 27 89 10 90 11 91 16 24 58 2 71 3 32 4 33 20 41 74 40 75 88 76 51 22 50 77 49 78 56 69 48 |

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
