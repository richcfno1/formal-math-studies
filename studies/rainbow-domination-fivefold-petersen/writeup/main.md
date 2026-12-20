# Two-rainbow domination of generalized Petersen graphs with even step

*Technical note accompanying the Lean formalization.*

**Result.** Erveš and Žerovnik conjectured that their upper bounds for the two-rainbow domination number of $P(5k,k)$ are exact. For even $k\geq4$ we find the minimum in all five residue classes modulo ten. Two classes refute the conjecture. The lower bound rests on the rigidity of any assignment with at most one unit of weight above $4k$.

## 1. The first counterexample

Each vertex carries a subset of two colors. Write 0 for the empty set, 1 and 2 for singletons, and 3 for both colors. Every empty vertex must see both colors among its neighbors. The weight counts all color occurrences.

**Example.** The following assignment has weight 18 on $P(20,4)$. In row $r$ and column $i$ the entry records the outer and inner labels at index $4r+i$, in that order.

| Row | Column 0 | Column 1 | Column 2 | Column 3 |
|---|---|---|---|---|
| 0 | 1,0 | 0,0 | 2,0 | 0,1 |
| 1 | 2,0 | 0,1 | 0,1 | 2,0 |
| 2 | 0,1 | 2,0 | 0,0 | 3,0 |
| 3 | 0,0 | 1,0 | 0,2 | 1,0 |
| 4 | 0,2 | 0,2 | 1,0 | 0,2 |

The last column has weight six and each other column has weight four. The conjectured minimum is 19.

For example, the empty outer vertex in row 0 of the final column sees color 1 along the spoke and color 2 from its left neighbor.

## 2. The graph and the claim

The graph has vertices $u_i,v_i$ indexed modulo $5k$, with edges $u_i u_{i+1}$, $u_i v_i$ and $v_i v_{i+k}$. Let $\gamma(k)$ denote its minimum weight. Theorem 1 of [1] gives exact values in four residue classes and upper and lower bounds in the remaining six. The first paragraph of Section 3 conjectures equality at all the upper endpoints. Theorem 2 of [2] recalls the same bounds.

**Theorem.** For every even $k\geq4$ the values are as follows.

| $k$ mod 10 | Lower [1] | Upper [1] | $\gamma(k)$ | Gap |
|---|---|---|---|---|
| 0 | $4k+1$ | $4k+3$ | $4k+2$ | 1 |
| 2 | $4k$ | $4k$ | $4k$ | 0 |
| 4 | $4k+1$ | $4k+3$ | $4k+2$ | 1 |
| 6 | $4k+1$ | $4k+2$ | $4k+2$ | 0 |
| 8 | $4k$ | $4k$ | $4k$ | 0 |

The last column measures the excess of the published upper bound. In particular $k=10n+4$ and $k=10n+10$ give two infinite families of counterexamples for $n\geq0$.

**Columns.** Write $C_i=(x_i,y_i)$ for the two words of colors on $u_{i+rk}$ and $v_{i+rk}$, in order of increasing $r=0,\ldots,4$. The second word lies on a five-cycle. If $T$ moves the first letter of each word to the end, then

$$C_{i+k}=T C_i.\qquad (1)$$

Thus horizontal neighbors are in the same row of the preceding and following columns. Formula (1) determines how to cross the boundary.

## 3. Charging the light columns

Let $a_i,b_i$ be the weights of $x_i,y_i$ and $w_i=a_i+b_i$. For the inner cycle, at least $5-b_i$ vertices are empty. Each needs two colors. Each inner color serves at most two such demands and each outer color serves at most one. Applying the same count to the outer vertices gives

$$10\leq a_i+4b_i,\quad 10\leq a_{i-1}+a_{i+1}+w_i+a_i.\qquad (2)$$

Hence $w_i\geq3$. Weight three forces $a_i=0$, and $w_i\leq6$ implies $a_i\leq w_i-2$. At weight seven the first inequality gives $a_i\leq6$.

Define $p_i=\max(0,w_i-4)$ and $l_i=\max(0,4-w_i)$. The second quantity is the indicator of a column of weight three. We claim that

$$s_i=p_{i-1}+p_{i+1}-3l_i\geq0.\qquad (3)$$

Indeed, when $l_i=1$ the two adjacent outer weights must sum to at least seven by (2). If the two adjacent excesses summed to at most two, each neighbor would weigh at most six and their combined outer weight would be at most six.

Sum over a full period, denoting the sums of $p,l,s$ by $P,L,S$. Rotation preserves weight. Consequently the total weight $W$ satisfies

$$W=4k+P-L,\quad S=2P-3L\geq0.\qquad (4)$$

In particular $W\geq4k$. We next analyze equality in (3).

## 4. A long run of weight four

Suppose $W\leq4k+1$. Then $P\leq L+1$, so $L\leq2$ by (4). A light column forces $P\geq3$ by (3), as its two neighbors are distinct. Thus if one exists then $P=3$, $L=2$ and every $s_i$ vanishes.

Take such a light column and one of its neighbors $J$. Write $D$ for the neighbor of $J$ on the other side.

**First**, if $J$ is light, its outer weight is zero and (2) requires outer weight at least seven at $D$. Equation (3) with equality at $J$ forces $D$ to weigh seven, hence its outer weight is at most six.

**Second**, if $J$ has weight four, equality at $J$ forces zero excess at $D$. Their outer weights are both at most two. The right side of the outer inequality in (2) at $J$ is then at most eight.

**Third**, if $J$ weighs five, its positive excess forces $D$ to be light by equality at $D$. Both neighbors of $J$ now have zero outer weight, and $J$ has outer weight at most three. Again the right side is at most eight.

Thus both neighbors of a light column would weigh at least six. Their combined excess is at least four, contradicting $P=3$.

We have proved that $L=0$ and $P\leq1$. Move the origin so columns $0$ through $k-2$ all weigh four. The final column weighs at most five. Every triple in the run has all three outer weights equal to two, since (2) at the middle column requires their sum to be at least six and each is at most two. The run has at least three columns.

## 5. The ten possible columns

Each inner word in the run has weight two. The count for the inner cycle in (2) is tight. There are two colored inner vertices, both singletons. They cannot be adjacent, since all four contributions along cycle edges must reach empty vertices. Their common neighbor must get two distinct colors, and the other two empty vertices get the missing colors from the outer word.

Write $Q_0=(12000,00102)$. Obtain $Q_j$ by shifting both words down by $2j$ rows cyclically and interchanging colors for odd $j$. These ten columns are exactly the possibilities, and $TQ_j=Q_{j+2}$.

For $Q_0$ the missing outer colors after using the spokes form the word 00231. The neighbors must supply the two words 00210 and 00021, the outer words of $Q_1$ and $Q_{-1}$. Indeed each available word has two adjacent, differently colored positions. It must cover either rows 2 and 3 or rows 3 and 4, with both pairs needed.

By symmetry the phases in the run are $t+ie$ for a fixed $e\in\{-1,1\}$. Each internal triple determines the next phase from the last two. At either endpoint the outside neighbor must contain every color that would be supplied by the next regular column.

Column $k-1$ must therefore contain the outer words of both

$$Q_{t+(k-1)e}\quad\mathrm{and}\quad Q_{t+2-e}.\qquad (5)$$

The second condition uses (1) at column $k$. For even $k$ these two phases have the same parity. Distinct phases of the same parity have no common color in any row, so their union weighs four. The final outer word weighs at most three. Hence $ke\equiv2$ modulo ten. This excludes $W\leq4k+1$ in classes 0, 4 and 6.

## 6. Closing the construction

Take $C_i=Q_{ie}$ for $0\leq i\leq k-2$, use $C_{k-1}=Z$ from the table and extend by (1). The two special columns are

$$A=(02310,10002),\qquad B=(21210,00201).\qquad (6)$$

| $k$ mod 10 | $e$ | $j=(k-2)e$ mod 10 | $Z$ | Weight |
|---|---|---|---|---|
| 0 | $-1$ | 2 | $A$ | 6 |
| 2 | $1$ | 0 | $Q_1$ | 4 |
| 4 | $1$ | 2 | $A$ | 6 |
| 6 | $1$ | 4 | $B$ | 6 |
| 8 | $-1$ | 4 | $Q_3$ | 4 |

All internal triples are legal by Section 5. For clarity, the remaining tests are the middle columns of

$$(Q_{j-e},Q_j,Z),\quad(Q_j,Z,Q_2),\quad(Z,Q_2,Q_{2+e}).\qquad (7)$$

For $A$ the two flanking columns both equal $Q_2$. The outer word of $A$ contains each color in 00210 and 02100. It meets the missing demands from either direction. Its only empty outer positions are 0 and 4. The spokes there provide 1 and 2, complemented by 2 and 1 from $Q_2$.

For $B$ the flanks are $Q_4,Q_2$. They require 21000 and 00210 from $Q_5$ and $Q_1$, respectively. At position 4 the spoke provides color 1 and $Q_4$ supplies the other. In both $A$ and $B$ all empty inner positions see both colors on their cycle or via the spoke. This proves attainability at the weights stated on page 2.

## 7. Verification and scope

**Graph correspondence.** In Lean the two Boolean entries of `Ink` record membership of each color. The predicate `Dominating` uses two words with period $5k$ and the three neighbors in the definition of the graph. The function `weight` sums both memberships at every vertex. Theorem `columns` proves equivalence with the twisted column model at each exact weight.

**Lower bound.** Theorems `balance` and `regularRun` give (4) and the long run. The kernel checks the inner words of length five and the ordered triples of regular columns. Theorems `follow` and `boundary` then enforce (5) for arbitrary $k$.

**Result.** Theorem `classification` gives every even case of the table. Theorem `Rainbow.counterexample` refutes the unnumbered assertion in [1, Section 3]. The numbered Conjectures 1 and 2 concern a different step, $2k$. We leave those questions and the remaining odd cases outside the present result.

A separate Python program tested all 499 constructions for even steps through 1000 directly on the edge sets.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] R. Erveš and J. Žerovnik. On 2-Rainbow Domination Number of Generalized Petersen Graphs P(5k,k). Symmetry 13 (2021), 809. [DOI](https://doi.org/10.3390/sym13050809) · [Theorem 1, p. 3](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf#page=3) · [Section 3, p. 10](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf#page=10).

[2] S. Brezovnik, D. Rupnik Poklukar and J. Žerovnik. On 2-Rainbow Domination of Generalized Petersen Graphs P(ck,k). Mathematics 11 (2023), 2271. [Theorem 2](https://doi.org/10.3390/math11102271).
