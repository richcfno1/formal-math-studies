# Singleton three-rainbow domination of generalized Petersen graphs

*Technical note accompanying the Lean formalization.*

**Result.** We prove Conjecture 1 of Erveš and Žerovnik for the residue class $k\equiv3\ (\mathrm{mod}\ 6)$. We also prove that five consecutive columns must contain at least three units of excess weight. A construction improves the published upper bound for the smallest graph by one.

**Theorem 1.** For every positive integer $k\equiv3\ (\mathrm{mod}\ 6)$,

$$6k+3\leq\widetilde{\gamma}_{r3}(P(6k,k))\leq6k+6.\qquad (1)$$

For $k=3$ the more precise interval is $[21,22]$. The main obstruction for larger graphs is a mismatch of shifts. Low weight forces a shift by three rows over a period, while the graph identifies columns by a shift of one row.

|Layer | Column 0 | Column 1 | Column 2 |
|---|---|---|---|
| u | 003002 | 220310 | 301203 |
| v | 110230 | 032011 | 011032 |

**Example.** A labeling of $P(18,3)$ of weight 22. The entry at position $r$ of column $i$ labels the vertex of index $i+3r$ on the indicated layer. A zero denotes the empty set. Proposition 9 of [1] gives the interval $[21,23]$.

## 1. The graph and its columns

The vertices are $u_i,v_i$ with indices taken modulo $6k$. The neighbors of $u_i$ are $u_{i-1},u_{i+1},v_i$. Those of $v_i$ are $v_{i-k},v_{i+k},u_i$. A singleton three-rainbow dominating function uses labels $0,1,2,3$. Every zero must have neighbors of all three colors. Thus at a zero the three neighbors form a permutation of the three colors. A colored vertex has no further requirement. The minimum number of nonzero labels is $\widetilde{\gamma}_{r3}$.

We follow Conjecture 1 in Section 3 of [1], which explicitly specifies $P(6k,k)$. The heading of Theorem 2 there displays $P(6k,6)$. The later summary in [2, Theorem 2] uses the family in the conjecture and gives the interval $(6k,6k+6]$ for this residue class.

Write $C_i=(x_i,y_i)$ for the two words of length six whose row $r$ gives the labels of $u_{i+rk},v_{i+rk}$. Row indices are cyclic. Write $T$ for left shift by one row. The columns satisfy

$$C_{i+k}=T C_i.\qquad (2)$$

An inner zero uses its two row neighbors in $y_i$ and the corresponding letter of $x_i$. An outer zero uses the same row of $x_{i-1},x_{i+1},y_i$. Conversely, a sequence satisfying these tests and (2) gives a labeling by taking the zeroth row. Six applications of (2) ensure periodicity.

Write $X_i,Y_i$ for the numbers of colored entries in the two words and $w_i=X_i+Y_i$. Any $k$ consecutive columns account for the total weight exactly once. Indeed, in each of the two layers their six rows of $k$ entries run consecutively through all $6k$ indices.

## 2. Minimum columns and their neighbors

Two adjacent vertices cannot both be empty. Apply this observation to the spokes, the inner six-cycles and consecutive outer words to obtain

$$w_i\geq6,\qquad Y_i\geq3,\qquad X_i+X_{i+1}\geq6.\qquad (3)$$

Call a column light if its weight is six. Two consecutive light columns each have $X_i=Y_i=3$.

If $Y_i=3$, the three inner colors alternate with zeros. They are distinct, since any two flank a zero. The outer letter opposite each inner zero is forced to be the remaining color. Erasing all additional outer colors leaves an ideal column. There are twelve, given by all shifts $T^j$ of the following two columns.

$$A=(030102,102030),\qquad B=(020103,103020).$$

Two consecutive light columns are ideals. Their outer supports are complementary. On the three positions occupied by the first outer word, its colors must differ from the corresponding inner colors of the second. The two permutations with no fixed letter give precisely the shifts $T,T^{-1}$ of the first column.

Thus a pair determines a sequence of ideals

$$P_i=T^{t+ei}D,\qquad D\in\{A,B\},\quad e\in\{-1,1\}.\qquad (4)$$

Every triple of this sequence satisfies both tests. At a light pair matching (4), the outer test on the second column forces three specific letters in the following column. They are exactly the nonzero outer letters in (4). The same reasoning works backwards from the first column.

## 3. What a heavier column can change

Say an outer word contains an ideal if it agrees at all three of its nonzero outer positions. Two agreements give a partial match.

**Lemma 2.** Suppose the preceding ideal pair predicts $P_i$, and $w_i=7$. Then $x_{i+1}$ has at least a partial match with $P_{i+1}$.

**Proof.** We have $X_i\geq3$ by prediction and $X_i\leq4$ by (3). If $X_i=4$, then $Y_i=3$. The three forced outer letters coming from the inner word must be the predicted three. Opposite supports would require six letters. On the same support two prescriptions must agree exactly. The two remaining outer zeros impose the promised two letters on the next column.

If $X_i=3$, then $x_i$ is exactly the prescribed outer word. Two of its three colored positions are opposite inner zeros. The two corresponding pairs of inner neighbors share one letter. Its color is uniquely determined, since the two missing colors are distinct. Hence all three inner colors opposite outer zeros agree with the prediction. All three outer demands pass to the next column.

**Lemma 3.** A word of size at most five contains at most one ideal. A word of size at most four containing an ideal can partially match only that ideal. In a light column a partial match determines a unique ideal, and the outer word is a restriction of that ideal.

**Proof.** Opposite supports are disjoint. On a common support two agreeing colors determine a permutation. For the last assertion, size three forces an ideal by (3) and the inner test. At size two, both available positions are used by the partial match. Smaller sizes admit none.

## 4. Passing a short interval

Suppose a pair of consecutive light columns precedes an interval, and another such pair follows it. Number the last ideal of the left pair by 0 and the first of the right pair by $d$. Each pair predicts a sequence (4), denoted by $P$ and $Q$ respectively. For each of the following intervals the predictions coincide everywhere.

| $d$ | Intervening weights | Where the predictions meet |
|---|---|---|
| 2 | 7 or 8 | column 1 |
| 3 | 7, 7 | columns 1 and 2 |
| 4 | 7, 6, 7 | column 2 |

**One intervening column.** Both sides prescribe three letters there. Its outer size is at most five, so $P_1=Q_1$ by Lemma 3. The outer word has a zero, at which the colors from columns 0 and 2 must be different. Hence $P_0$ and $Q_2$ are the two different neighboring ideals of the common ideal. The directions agree. For instance if $P_1=A$ and $P_0=T^{-1}A$, then $Q_2$ has to be $TA$.

**Two columns.** At column 1, $P$ gives a full prescription and $Q$ gives two letters by Lemma 2 read backwards. Lemma 3 gives equality. Reverse the argument at column 2. Two successive equalities determine the entire sequence.

**Three columns.** The light middle column partially matches both predictions. They coincide there, and its outer word is a restriction of their common outer word. Choose a row where this common word is zero. Columns 1 and 3 both carry prescribed colors in this row. They must differ by the outer test at column 2. As in the first case this identifies the direction.

## 5. A local excess theorem

**Theorem 4.** In every singleton three-rainbow dominating function with $k\equiv3\ (\mathrm{mod}\ 6)$, some five consecutive columns have total weight at least 33. When $k=3$ the window counts repeated columns with multiplicity.

**Proof.** Suppose every five-column sum is at most 32. There must be a consecutive light pair. Otherwise every consecutive pair weighs at least 13. Six consecutive columns then weigh at least 39. Adding the two five-column sums in these six counts their middle four columns twice, giving at least $39+26=65$, a contradiction.

Start at a light pair indexed by 0 and 1, and use its prediction (4). By induction every light pair beginning at an index $i\geq0$ matches this prediction. For the induction step, if column $i-1$ is light, the preceding pair forces the new letter triple.

Otherwise inspect columns $i-1$ through $i-5$ backwards. They contain at most two units above the baseline six. If $i-2$ is heavy, the preceding pair starts at $i-4$. If $i-2$ is light but $i-3$ heavy, it starts at $i-5$. In all other cases it starts at $i-3$. The initial light pair prevents any start before zero. These are exactly the three intervals of Section 4, so the induction follows.

At indices $k,k+1$ the initial pair recurs shifted by one row. Yet (4) shifts it by $ke\equiv3\ (\mathrm{mod}\ 6)$. An ideal has six distinct shifts. This contradicts (2).

The proof uses only the bound for each window. Consequently even a long sequence with many isolated heavier columns cannot change its direction if every such window stays within the bound.

For $k\geq9$, the five columns are distinct within one period. Adding the minimum six per remaining column gives $6k+3$.

## 6. The three-column case

Let $k=3$. We first show that $Y_i=3$ implies

$$w_i+2w_{i-1}\geq21.\qquad (5)$$

Write $P=C_i$, $W=C_{i-1}$ and $V=C_{i+1}$. At any outer zero of $P$ in row $r$, write $a,b$ for the preceding and following outer row colors of $P$ and $c$ for its inner color at $r$. These are distinct by the ideal description. The outer colors $d,e$ of $W,V$ in row $r$ must be $a,b$ in some order.

Consider the three spokes in $W$ at $r-1,r,r+1$. At least one has both ends colored. Otherwise the inner letter at $r$ is zero since $d$ is colored. Both adjacent inner letters are colored and their outer letters are zero.

At the outer zero in row $r+1$ of $W$, the preceding column supplies $e$ by (2), and $P$ supplies $b$. Thus $e=a$, $d=b$, and the inner letter in that row is $c$. The inner zero at $r$ now forces the preceding inner letter to equal $a$. This duplicates the color from $P$ at the outer zero in row $r-1$, a contradiction.

There are $6-X_i$ demands of this kind, all on one parity of rows. A doubly colored spoke meets at most two demands. Thus $6-X_i\leq2(w_{i-1}-6)$, proving (5).

If the total were at most 20, some $Y_i=3$ by summing (3). For $w_i=6$ or 7, (5) forces $w_{i-1}\geq8$ or 7 respectively. In either case $w_{i+1}=6$. For $w_i=8$ the budget already fails by (5).

## 7. Completing the bounds

Continue the hypothetical weight-20 case. If $w_i=6$, then $i,i+1$ form a light pair, violating (5) at $i+1$. If $w_i=7$, then $w_{i-1}=7$. If $X_{i+1}=3$, inequality (5) at $i+1$ would demand $w_i\geq8$. Otherwise $X_{i+1}\leq2$. By (3), $X_{i-1}\geq4$, so $Y_{i-1}=3$. Now (5) at $i-1$ fails because $w_{i-2}=w_{i+1}=6$. This proves the lower bound at $k=3$.

For the upper bound at $k=3$, the opening table specifies the whole labeling. Reading row by row, its two words are

$$u=023020301032010203,\qquad v=100131021200313012.$$

For example $u_0$ is empty and its neighbors $u_{17},u_1,v_0$ have colors 3, 2 and 1. At the empty $v_1$, the neighbors $v_{16},v_4,u_1$ have colors 1, 3 and 2. Checking the remaining zeros gives the three colors at each. There are 22 colored entries.

For $k\geq9$, take columns $T^i A$ for $0\leq i\leq k-3$. Finish with the columns

$$(311121,020301),\qquad(131112,102030).$$

Their outer words are fully colored. They extend the outer words of $TA$ and $A$, respectively, retaining the corresponding inner words. This preserves their inner tests. The ideal run ends at $A$ and resumes at $TA$ after (2), so the two outside tests bordering the inserted pair also hold. The total is $6(k-2)+18=6k+6$.

The bounds establish (1). The argument leaves open which integer in the interval is the exact minimum.

## 8. Verification and scope

**Formal statement.** The type `Ink` is `Fin 4`. The predicate `covered` tests the three colors separately at an empty vertex. Thus the model allows each vertex to carry at most one color. The theorem makes no claim about domination allowing arbitrary subsets of colors.

`Singleton.columns` proves both directions of the conversion between periodic vertex labelings and columns satisfying (2), preserving the total weight. The finite checks for the inner words use an exhaustive list of $4^6$ words. The orientation tests use the twelve ideal columns.

| Lean theorem | Result | Section |
|---|---|---|
| `follow` | propagation through light pairs | 5 |
| `cluster` | local excess theorem | 5 |
| `lower` | uniform lower bound | 5–7 |
| `eighteen` | interval at step three | 7 |
| `Singleton.solution` | Conjecture 1 | 1–7 |

A separate Python script checked the inner words, the labeling in the opening table and the next 100 upper-bound constructions directly on the graphs.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] R. Erveš and J. Žerovnik. On 3-Rainbow Domination Number of Generalized Petersen Graphs P(6k,k). Symmetry 13 (2021), 1860. [DOI](https://doi.org/10.3390/sym13101860) · [Conjecture 1, p. 10](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-01860/article_deploy/symmetry-13-01860.pdf#page=10).

[2] D. Rupnik Poklukar and J. Žerovnik. On Three-Rainbow Dominationof Generalized Petersen Graphs P(ck,k). Symmetry 14 (2022), 2086. [DOI](https://doi.org/10.3390/sym14102086) · [Theorem 2](https://www.mdpi.com/2073-8994/14/10/2086).
