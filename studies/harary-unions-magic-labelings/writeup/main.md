# Vertex-magic total labelings for unions of cubic Harary graphs

*Technical note accompanying the Lean formalization.*

**Result.** We give an explicit edge-first vertex-magic total labeling of $tH_{3,n}$ whenever $n\equiv4\ (\mathrm{mod}\ 8)$ and $t\geq2$. This proves Conjectures 1 and 2 of Wang [1]. The special case of four vertices per component also settles the odd-copy conjecture of Gómez and Kovář [2] in the vertex-first convention.

**Theorem 1.** Let $k$ be positive and odd. For every $t\geq2$, the disjoint union of $t$ cubic Harary graphs of order $4k$ has an E-super vertex-magic total labeling with constant

$$17tk+2.\qquad (1)$$

|Component | Vertex labels | Edge labels, in the order of Section 2 |
|---|---|---|
| I | 46, 44, 49, 37 | 1, 3, 12, 19, 28, 23 |
| II | 50, 34, 38, 40 | 5, 8, 15, 22, 17, 26 |

**Example.** Two components of the labeling for $t=5$ and $k=1$. Every vertex and its three incident edges sum to 87. In the first component, for example, $46+1+12+28=87$. The consecutive pairs of edges form the three perfect matchings.

The construction has two steps. First we insert three fixed components among two variable families of complete graphs. We then lift the labeling through a partition into squares.

## 1. Two labeling conventions

A vertex-magic total labeling assigns all integers from 1 through $|V|+|E|$ bijectively to the vertices and edges. Each vertex label plus the labels of its incident edges has the same sum. An E-super labeling uses the smallest $|E|$ labels on the edges. A V-super labeling uses the smallest $|V|$ on the vertices.

Write $H_{3,4k}$ for the cycle of length $4k$ with opposite vertices joined in pairs. In particular $H_{3,4}=K_4$. Wang [1, Section 5] asks for an E-super labeling for all parameters in Theorem 1, and separately for $tK_4$. The odd case of the latter in the V-super convention was posed in [2, p. 191]. The even V-super case was known [2].

Use zero-based edge ranks $x$ and vertex ranks $y$, each bijective onto the corresponding initial segment starting at zero. On $tK_4$ require

$$\sum_{e\ni v}x(e)+1=7t+y(v).\qquad (2)$$

Here is how (2) gives the two labelings.

| Kind | Edge label | Vertex label |
|---|---|---|
| E-super | $1+x(e)$ | $10t-y(v)$ |
| V-super | $4t+1+x(e)$ | $4t-y(v)$ |

The two label intervals are disjoint and exhaustive in either row. Adding at a vertex gives $17t+2$ and $23t+2$, respectively. For the Harary graph we use the first row with $t$ replaced by $tk$.

## 2. Two families of copies

Order the vertices in each complete graph by $0,1,2,3$. The edge order is

$$01,\ 23,\ 02,\ 13,\ 03,\ 12.$$

Each vertex sees one entry of each consecutive pair. Write $t=2q+r$ with $r=0$ for even $t$, and $r=3$ for odd $t$. In each of two families we take $q$ copies. Their base rows are

| Family | Edge indices | Vertex indices |
|---|---|---|
| I | 0, 1, 4, 7, 11, 9 | 2, 3, 1, 6 |
| II | 2, 3, 5, 8, 6, 10 | 0, 7, 5, 4 |

Together they exhaust the indices from 0 to 11 on edges and 0 to 7 on vertices. At every vertex, the three incident edge indices sum to 13 plus the vertex index. This can be read off from the eight sums

$$(15,16,14,19),\qquad(13,20,18,17).$$

For even $t$, replace index $a$ by the rank $aq+j$ in copy $j$, where $0\leq j<q$. On the final pair of edges, replace $j$ by $q-1-j$. Each length-$q$ block is filled once. At each vertex the three offsets add to

$$j+j+(q-1-j)=q-1+j.$$

Consequently the left side of (2) is $14q$ plus the vertex rank. This proves the even case and explains the choice of the reversed pair.

## 3. Inserting the three fixed components

Now let $r=3$. Besides the two variable families, use these three fixed rows.

| Row | Edge indices | Vertex indices |
|---|---|---|
| III | 6, 0, 16, 13, 9, 11 | 11, 10, 7, 2 |
| IV | 3, 1, 15, 14, 5, 8 | 3, 5, 4, 0 |
| V | 4, 2, 17, 12, 7, 10 | 8, 6, 9, 1 |

These rows come from Figure 9 of [2] by subtracting 13 from each edge label and subtracting each vertex label from 12. Their incident sums are 20 plus the vertex indices. The problem is to fit these rows into the growing blocks without breaking (2).

Use the following lists of insertion positions, starting at index zero. Their entries are counts of preceding variable blocks.

$$B=(1,2,3,3,4,4,4,5,5,6,7,8,8,10,10,11,12,12),$$

$$D=(2,2,3,4,4,4,5,7,7,8,8,8).$$

A fixed edge of index $b$ receives rank $B_bq+b$. A fixed vertex of index $d$ receives rank $D_dq+d$.

In other words, insert each fixed edge just after the first $B_b$ variable edge blocks, preserving the order of indices at a tie. Do the same for vertices with $D$. The lists are nondecreasing and bounded by the numbers of blocks. Hence on each side the result is a single interval, with no gaps or repeats. This interpretation also works for $q=0$.

## 4. Checking the insertion positions

A variable edge block $a$ now begins at $aq+A_a$, where $A_a$ counts the fixed edges with $B_b\leq a$. Similarly a variable vertex block $c$ begins at $cq+C_c$. Counting in Section 3 gives

$$A=(0,1,2,4,7,9,10,11,13,13,15,16),$$

$$C=(0,0,2,3,6,7,7,9).$$

Within blocks use the offsets of Section 2. To verify (2), the added edge offsets at a variable vertex must sum to $21+C_c$. At a fixed vertex the three edge coefficients of $q$ must sum to $14+D_d$. Here are the checks, in vertex order.

| Row | Sum on three edges | Vertex entries |
|---|---|---|
| I | 23, 24, 21, 28 | 2, 3, 0, 7 |
| II | 21, 30, 28, 27 | 0, 9, 7, 6 |
| III | 22, 22, 21, 17 | 8, 8, 7, 3 |
| IV | 18, 18, 18, 16 | 4, 4, 4, 2 |
| V | 21, 19, 22, 16 | 7, 5, 8, 2 |

The first two rows compare $A$ with $C$, and the last three compare $B$ with $D$. For example, at vertex 0 of row III the edge indices are 6, 16 and 9. Their coefficients sum to $4+12+6=22$.

These finite equalities give (2) for every $q$. They were found by solving integer constraints on the insertion orders. No search is required to use or verify the construction.

## 5. Lifting to Harary graphs

Take an odd $k$ and project the vertices $j$ of each $H_{3,4k}$ to $j\bmod 4$ in the corresponding complete graph. Each vertex sees the two adjacent residues on the rim and the opposite residue on the chord because $2k\equiv2\ (\mathrm{mod}\ 4)$.

The rim edges starting at even vertices and the chords form $k$ disjoint squares, with vertex sets

$$\{2a,2a+1,2a+2k,2a+2k+1\},\qquad 0\leq a<k.$$

On each square the four edges project once each to $01,23,02,13$. The two rim edges leaving its odd vertices project once each to $03,12$. These latter edges form a perfect matching over the graph.

For an edge projecting to rank $x$, use rank $kx+a$ on the rim, using the square of the starting vertex, and rank $kx+k-1-a$ on a chord of square $a$. Every block of $k$ edge ranks is filled once.

For a vertex projecting to rank $y$, use rank $ky+b$, where $b$ is the offset of its incident matching edge. Each vertex of the base graph has one such matching edge and its $k$ lifts use all offsets. Thus the vertex ranks are also bijective.

At any vertex the two edges of the square contribute offsets adding to $k-1$. The sum of all three ranks plus one is therefore

$$k(7t+y-1)+(k-1)+b+1=7tk+(ky+b).$$

This is (2) at the new scale, proving Theorem 1.

## 6. Counting and the exceptional component

**Theorem 2.** For $t=2q$ or $2q+3$, $t\geq2$, each of the two conventions on $tK_4$ admits at least

$$t!\,(q!)^2\qquad (3)$$

different labelings on a fixed labeled graph.

**Proof.** In each variable family independently choose a permutation $p$ of the $q$ copy indices. Replace the first pair of edge offsets by $p(j)$ and the last pair by $q-1-p(j)$. Keep all other entries unchanged. This preserves both bijectivity and the sum at every vertex.

Now permute all $t$ components freely. This permutation can be recovered from the ordered edge labels. Indeed the edge $02$ of each copy has retained its original rank and those ranks are distinct. Undo the component permutation. The edge $01$ in every variable copy then gives $p(j)$ by subtracting the block start. This recovers all the choices, proving (3). We count assignments before identifying graph automorphisms.

**The single copy.** For $K_4$ alone the four vertex labels are consecutive in either convention. Partition them into two pairs with equal sums, pairing the smallest with the largest. Add the magic identities at the vertices of each pair. The four edges between the pairs occur once on each side and cancel. The two remaining edges are each counted twice, so they would have the same label. This contradicts bijectivity.

Thus for positive $t$ the exact existence criterion for $tK_4$ in either convention is $t>1$.

## 7. Scope and formal verification

The incidence table `star` is checked to give one edge per pair in each complete graph and none between copies. `Total` requires a single bijection on vertices and edges. The predicate `Plan` verifies that blocks are ordered and disjoint. The two coordinate identities in `Balance` check the coefficient of $q$ and the constant term in (2).

The Harary model uses a rim edge starting at each vertex and a chord for each index in the first half. The proof of `Magic.Harary.resolved` checks the projection and offsets including the edge from the last vertex to zero.

| Lean theorem | Result | Section |
|---|---|---|
| `Magic.solution` | Wang, Conjecture 2 | 2–4 |
| `completeOdd` | Gómez and Kovář, Conjecture 1 | 3–4 |
| `Harary.resolved` | Wang, Conjecture 1 | 5 |
| `countEven` | Count for even copies | 6 |
| `countOdd` | Count for odd copies | 6 |

A separate program verified both conventions for $2\leq t\leq500$ and 580 Harary parameter pairs.

The case of one larger Harary graph and the family of orders congruent to two modulo four lie outside the theorem.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] T.-M. Wang. On Vertex Magic 3-Regular Graphs with a Perfect Matching. Mathematics 13 (2025), 3969. [DOI](https://doi.org/10.3390/math13243969) · [Conjectures 1–2, p. 10](https://mdpi-res.com/d_attachment/mathematics/mathematics-13-03969/article_deploy/mathematics-13-03969.pdf#page=10).

[2] J. Gómez and P. Kovář. On Super Vertex-Magic Total Labeling of the Disjoint Union of k Copies of K_n. Ars Combinatoria 113 (2014), 175–192. [Journal](https://combinatorialpress.com/ars-articles/volume-113-ars-articles/on-super-vertex-magic-total-labeling-of-the-disjoint-union-of-k-copies-of-k_n/) · [Figure 9 and Conjecture 1, p. 191](https://combinatorialpress.com/article/ars/Volume%20113/volume-113-paper-15.pdf#page=17).
