# Checking strong uniquely solvable puzzles is coNP-complete

**Result.** When the number of rows and their width both vary, deciding whether an explicitly listed ternary puzzle is a strong uniquely solvable puzzle (strong USP) is coNP-complete under polynomial-time many-one reductions. The Lean theorem is [`SUSP.strongUSP_coNPComplete`](../lean/USP/Main.lean). The reduction produces a rectangular table of distinct rows on every input.

Anderson, Ji and Xu ask “Is strong-USP verification coNP-complete?” in [§8, p. 30 of the full version of their SAT 2020 work](https://arxiv.org/pdf/2301.00074#page=30). Anderson and Le revisit the question on [p. 2](https://arxiv.org/pdf/2307.06463#page=2) and [p. 18](https://arxiv.org/pdf/2307.06463#page=18) of their 2023 study. The central difficulty is that the matching problems obtained from puzzles have a special form. Hardness of unrestricted three-dimensional matching alone leaves this question open.

The construction below starts with an unrestricted matching instance, gives it a particular cyclic structure, then writes down columns that realize exactly the required triples. The arithmetic argument explains how those triples can also be read from a power of a fixed positive integer tensor. This note documents the Lean formalization and makes no claim of publication priority.

## 1. The decision problem

Write $R$ for the row indices, $C$ for the columns, $r=|R|$ and $k=|C|$. Relabel the letters $1,2,3$ as $0,1,2$. For a table $p$ and an ordered triple $(a,b,c)$ of rows, a column $v$ has one **hit** for each true statement among

$$
p(a,v)=0,\qquad p(b,v)=1,\qquad p(c,v)=2.
$$

The column forbids the triple if it has **exactly two** hits. Zero, one and three hits are allowed. A triple *survives* if no column forbids it. The strong USP condition is

$$
\forall f,g,h\in\operatorname{Sym}(R),\quad
(f=g=h)\quad\lor\quad
\bigl(\exists i\in R,\ v\in C,\ v\text{ forbids }(f(i),g(i),h(i))\bigr).
$$

This is [Anderson and Le, Definitions 1–2, p. 4](https://arxiv.org/pdf/2307.06463#page=4), expressed in [`SUSP.Strong`](../lean/USP/Puzzle.lean). The three permutations may coincide at some rows. Even two globally equal permutations still require a forbidden triple if the third permutation differs.

For example, the one-column puzzle with rows $0$ and $1$ fails. Take $f=g$ equal to the identity and let $h$ swap the rows. The resulting triples $(0,0,1)$ and $(1,1,0)$ each have one hit. For a two-column example with rows $u=00$ and $v=12$, normalize $f$ to the identity by precomposing all three permutations with $f^{-1}$. If $g$ swaps the rows then the first column gives exactly two hits at $u$, regardless of $h$. If only $h$ swaps them then the second column does so at $u$.

### From permutations to matching

Form a three-partite hypergraph with three copies of $R$, with one edge per surviving ordered triple. All $(i,i,i)$ survive since every column gives exactly one hit. The diagonals form a perfect matching, meaning each vertex of each part occurs once. An **alternative** is any other perfect matching. It may contain some diagonal edges.

After normalization, the edges of an alternative are exactly

$$
(i,\sigma(i),\tau(i))\quad (i\in R),\qquad
(\sigma,\tau)\ne(\mathrm{id},\mathrm{id}),
$$

where $\sigma=g\circ f^{-1}$ and $\tau=h\circ f^{-1}$. Conversely, ordering a matching by its first coordinate uniquely determines these two permutations. Thus a puzzle is strong precisely when its surviving triples have no alternative matching. This is the criterion of [Anderson, Ji and Xu, Lemma 4, pp. 7–8](https://arxiv.org/pdf/2301.00074#page=7). Lean uses [`Perfect` and `HasAlt`](../lean/USP/Defs.lean) for matchings as edge sets.

### The language outside well-formed puzzles

The input is a pair $(k,T)$ of a natural number and a list of lists of natural numbers. [`Cert.valid`](../lean/USP/Validity.lean) requires distinct rows, each of length $k$, with every entry less than three. [`Cert.StrongUSP`](../lean/USP/Language.lean) requires validity and the strong condition on the puzzle indexed by the row and column positions. All invalid inputs therefore belong to its complement. The definition allows the empty table. At width zero there can be at most one valid row. These cases satisfy the strong condition since all their row permutations coincide.

## 2. An arithmetic test for the matching count

Consider a fixed $3\times3\times3$ integer tensor $B$. Its entry at $(x,y,z)$ is $2$ if exactly two of $x=0$, $y=1$, $z=2$ hold, and $1$ otherwise. Choose

$$
q=1+\left\lfloor\log_2((r!)^2)\right\rfloor,
\qquad 2^q>(r!)^2.
$$

Repeat each column $q$ times. On each of the three axes of $B^{\otimes kq}$ select the coordinates indexed by these repeated words. The resulting tensor $A$ satisfies

$$
A_{abc}=\prod_{v\in C} B_{p(a,v),p(b,v),p(c,v)}^q
       =2^{q\,d(a,b,c)},
$$

where $d(a,b,c)$ counts the original columns forbidding the triple. All integer entries are positive. Modulo $2^q$, an entry is $1$ exactly for surviving triples and $0$ otherwise.

Now take a sum over permutation pairs, omitting only the identity pair,

$$
F(A)=\sum_{(\sigma,\tau)\ne(\mathrm{id},\mathrm{id})}
       \prod_{i\in R} A_{i,\sigma(i),\tau(i)}.
$$

Every alternative matching contributes one modulo $2^q$ and every other summand contributes zero. Normalizing the first coordinate ensures that each matching is counted once. The count is at most $(r!)^2$, strictly less than $2^q$. The least nonnegative residue of $F(A)$ therefore equals the **exact number** of alternative matchings. In particular,

$$
p\text{ is strong}\quad\Longleftrightarrow\quad 2^q\mid F(A).
$$

This uses two ideas from the [introduction to *Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L101-L191). One restricts tensor powers by acting separately on the three axes. One also combines divisibility with a bound in the ordinary absolute value. Only finite products, sums and integer bounds are needed here.

[`Arithmetic.residue_eq_matching_count` and `arithmetic_iff`](../lean/USP/Arithmetic.lean) first use a local tensor with entries $1$ and $2^q$. [`Arithmetic.fixed_power` and `Arithmetic.fixed_criterion`](../lean/USP/Fixed.lean) implement the same restriction with $B$ by repeating columns. The arithmetic test also tolerates a signed error. Given $2^b(F(A)+2^q m)+e$ with $b\ge 0$, $m,e\in\mathbb Z$ and $2|e|<2^b$, divide by $2^b$ and round to the nearest integer. The result is $F(A)+2^q m$, whose residue recovers the count. This is `Arithmetic.fixed_readBlock`. The reduction itself never evaluates $F$.

## 3. Preparing a linear matching instance

The source language is balanced three-dimensional matching (3DM) as defined in [CSlib Frontier](../lean/CslibFrontier/Computability/Complexity/Problems/ThreeDimensionalMatching.lean). Each part has $s$ vertices numbered from $0$ to $s-1$. The input lists candidate triples. Membership requires all coordinates to lie in range and some selection of triples to cover each vertex exactly once. Repeated candidates have no effect.

On a well-formed input, add vertex $s$ to each part and the single edge $(s,s,s)$ through these new vertices. It is forced in every perfect matching. On an input with an out-of-range coordinate, take the empty edge set on these padded parts. The padded size $t=s+1$ is positive, so the latter instance has no perfect matching. This also handles the boundary $s=0$, for which an empty candidate list is a yes-instance. See [`hasPM_map_inputEdges_iff`](../lean/USP/Input.lean).

The column construction will need **linearity**, meaning that two coordinates in different parts determine at most one edge. To achieve it, allocate six private vertices for *every possible* padded triple $(x,y,z)$, with $a_0,a_1$ in the first part, $b_0,b_1$ in the second, and $c_0,c_1$ in the third. Always include the two edges

$$
(a_0,b_0,c_0),\qquad (a_1,b_1,c_1).
$$

For a triple present in the padded edge set also include

$$
(x,b_0,c_1),\qquad (a_1,y,c_0),\qquad (a_0,b_1,z).
$$

Each of the last three edges meets both of the first two. Choosing any one of the last three precludes both private edges, forcing the other two mixed edges to cover the remaining private vertices. If no mixed edge is chosen, both private edges are forced. The mixed choices therefore encode a perfect matching on the old vertices, and any such matching extends by these rules.

Within these five edges no pair of vertices occurs twice. Across different triples, private vertices are disjoint and each edge uses at most one old vertex. The resulting edge set $E$ is linear and the new size of each part is

$$
n=t+2t^3\ge 3.
$$

See [`linearize_linear` and `linearize_iff`](../lean/USP/Linearize.lean). [`rawEdge_spec`](../lean/USP/Index.lean) proves that the numerical implementation uses the same relation. The two private indices in each part are $a$ and $a+1$ with $a=t+2(z+ty+t^2x)$.

## 4. A prescribed set of surviving triples

Work modulo $n$ on the indices. Introduce $3n$ row names $X_i,Y_i,Z_i$. The desired hypergraph on three copies of the row set has precisely the following edges.

| Kind | Ordered triple | When included |
| --- | --- | --- |
| Diagonal | $(u,u,u)$ | Every row $u$ |
| $D$ | $(X_i,Y_j,Z_k)$ | $(i,j,k)\in E$ |
| $P_i$ | $(Y_i,Z_i,X_i)$ | Every $i$ |
| $Q_i$ | $(Z_i,X_i,Y_{i+1})$ | Every $i$ |

Suppose a perfect matching uses any nondiagonal edge. Every row name in that edge loses the option of using its diagonal. For each such name with index $i$, one of its three copies can then be covered only by $P_i$. For example, the third copy of $X_i$ occurs only in its diagonal and $P_i$.

Once $P_i$ is chosen, the diagonal of $X_i$ is unavailable, so the second copy of $X_i$ forces $Q_i$. This removes the diagonal of $Y_{i+1}$, whose first copy forces $P_{i+1}$. Iterating around the cycle gives all the $P$ and $Q$ edges. The remaining vertices are the first copies of $X$, second copies of $Y$ and third copies of $Z$. Their covering by $D$ edges is a perfect matching in $E$.

Conversely, any perfect matching of $E$ fills precisely those remaining positions. Together with all the $P$ and $Q$ edges it gives an alternative. This proves [`target_iff`](../lean/USP/Matching.lean).

## 5. Writing columns with exactly that support

A letter specifies the slot in which a row gives a hit. For convenience use three marks $D,P,Q$ for the slots a row occupies in the three kinds of nondiagonal edges. The entries in the table below are the actual letters to write.

| Row class | Mark $D$ | Mark $P$ | Mark $Q$ |
| --- | --- | --- | --- |
| $X$ | 0 | 2 | 1 |
| $Y$ | 1 | 0 | 2 |
| $Z$ | 2 | 1 | 0 |

Thus, for instance, the number of hits on $P_i$ is the number of its rows marked $P$. The following three families of columns define [`color`](../lean/USP/Columns.lean).

### Permutations of the classes

Use six columns, one for each bijection from the classes $X,Y,Z$ to the letters. A triple from three distinct classes receives the letters in some order. If two positions hit, the third must also hit. A triple from a single class has exactly one hit. For a triple from exactly two classes, assign the repeated class one of its two slots and the singleton class its own slot. Completing the bijection gives exactly two hits and eliminates this triple.

### Switches between $P$ and $Q$

For each $i$, use four columns.

* Start with every mark $P$. Change $Y_i$ and one of $X_i,Z_i$ to $Q$, once for each choice. Then $P_i$ has one hit and the other $P$ edges have three. The two new $Q$ marks hit distinct edges $Q_{i-1}$ and $Q_i$.
* Start with every mark $Q$. Change $Y_{i+1}$ and one of $X_i,Z_i$ to $P$, once for each choice. Now $Q_i$ has one hit and the other $Q$ edges have three. The new $P$ marks hit distinct edges $P_{i+1}$ and $P_i$.

Here the cycle has length at least two. No switch column has any $D$ hits.

### Selections for $D$

Choose a set $U$ of rows to mark $D$. Use one column for each of the $3n$ singletons. Also use one for each pair of indices $(i,j)$, selecting $X_i,Y_j$ and every $Z_k$ with $(i,j,k)\in E$. By linearity there is at most one such $Z_k$. If an edge of type $D$ contains two selected rows, the selection must come from a pair. When these two rows are $X_i,Y_j$, their completing $Z$ row is selected by definition. When one is the selected $Z$ row, the two rows already lie in a selected edge and linearity forces the third row to be its remaining member. No $D$ edge has exactly two hits.

Complete the column independently at each index $i$ according to the following rules.

* An unselected $Y_i$ gets $P$.
* If either $X_i$ or $Z_i$ is selected, give the unselected member of this pair, if any, the mark $Q$.
* If neither is selected, give $X_i$ the mark $P$. Give $Z_i$ the mark $Q$ when $Y_i$ is selected and $P$ otherwise.

The $Y$ rows never have mark $Q$, and at most one of $X_i,Z_i$ has that mark. Thus $Q_i$ has at most one hit. If no row at $i$ is selected, $P_i$ has three hits. Otherwise it has at most one. This completes the proof that every required edge survives.

### Excluding every unwanted triple

After the six permutation columns it remains to consider triples from three classes or from one class.

* For $(X_i,Y_j,Z_k)$ with $(i,j,k)\notin E$, the pair selection $(i,j)$ hits the first two positions only.
* For $(Y_i,Z_j,X_k)$ with indices not all equal, start with all $P$ and switch $Y_i$ together with $Z_i$ if $j\ne i$, or with $X_i$ otherwise. Exactly the first position loses its hit.
* For $(Z_i,X_j,Y_k)$ put $u=k-1$ modulo $n$. Unless $i=j=u$, start with all $Q$ and switch $Y_k$ together with $Z_u$ if $i\ne u$, or with $X_u$ otherwise. Exactly the last position loses its hit.

The other three orders of distinct classes are eliminated by the following switches, independently of index coincidences.

| Triple | Change of marks | Rows changed | Positions that hit |
| --- | --- | --- | --- |
| $(X_i,Z_j,Y_k)$ | $P\to Q$ | $Y_k,X_k$ | second and third |
| $(Y_i,X_j,Z_k)$ | $Q\to P$ | $Y_i,Z_{i-1}$ | first and second |
| $(Z_i,Y_j,X_k)$ | $P\to Q$ | $Y_i,Z_i$ | first and third |

In a single class, the three slots require the three different marks. Call the corresponding rows $u_D,u_P,u_Q$. If $u_P\ne u_Q$, start with all $P$ and switch $u_Q$ to $Q$ together with a partner in another class. The $P$ and $Q$ positions hit and the $D$ position misses. If $u_P=u_Q\ne u_D$, select $u_D$ alone. Its position hits and the common row hits exactly one of the other two positions. This leaves only the diagonals.

This establishes [`support`](../lean/USP/Support.lean). Rows from different classes are separated by a permutation column. Two rows of one class are separated by selecting one of them alone, proving [`color_injective`](../lean/USP/Columns.lean). Combining the support calculation with the matching and arithmetic criteria gives [`extraction`](../lean/USP/Core.lean),

$$
\operatorname{Strong}(\operatorname{color}(E))
\quad\Longleftrightarrow\quad
E\text{ has no perfect matching}.
$$

## 6. Size, verification and the direction of the reduction

[`write_spec` and `colList_len`](../lean/USP/Table.lean) connect the abstract columns to the list written by the compiler. There are $3n$ rows. The width is

$$
6+4n+3n+n^2=n^2+7n+6.
$$

Since $t=s+1$ and $n=t+2t^3$, the number of entries is $O((s+1)^9)$. The CSlib encoding uses unary $s$. A scan of the candidate list and arithmetic on indices suffice to compute each edge test. The formal polynomial-time proofs [`rawEdge_time`](../lean/USP/IndexTime.lean) and [`compile_time`](../lean/USP/Time.lean) concern the actual compiler in the multitape Turing machine model. [`strong_reduction`](../lean/USP/Reduction.lean) and [`compile_correct`](../lean/USP/Hardness.lean) establish correctness through the list encodings.

For the upper bound, a valid table fails the strong condition precisely when there is a list of triples of words satisfying three checks.

1. Each coordinate projection is a permutation of the input list.
2. Every triple survives all columns.
3. At least one triple is nondiagonal.

[`Cert.certificate_iff`](../lean/USP/Certificate.lean) proves both directions. [`Cert.polytime_check`](../lean/USP/Membership.lean) verifies these tests in polynomial time. In the chosen encoding, framing a word of bit length $L$ costs $2L+1$ bits. A pair frames its first component and appends its second, and lists frame each element. Hence the length of a list of right-associated triples equals twice the encoded length of its first projection, twice that of its second, plus that of its third. On acceptance these projections are permutations of the input list, so the witness length is exactly five times the encoded length of that list, excluding the separate width field.

Write $L$ for `Cert.StrongUSP`. The raw checker defines `Cert.nonStrong` by existence of a witness. For the total language, [`Cert.bad`](../lean/USP/Validity.lean) accepts either invalidity or such a witness. On an invalid table the empty witness suffices. [`Cert.bad_mem_NP`](../lean/USP/Validity.lean) proves membership in NP, and [`Cert.StrongUSP_eq`](../lean/USP/Language.lean) proves $L=\mathrm{bad}^{\mathrm c}$ by decoding every valid table and recovering its rows in order.

For every 3DM input $I$, [`compiled_valid`, `compile_bad` and `compile_strong`](../lean/USP/Main.lean) give a valid output and the equivalences

$$
I\in\mathrm{3DM}
\quad\Longleftrightarrow\quad
\operatorname{compilePuzzle}(I)\in\mathrm{bad}
\quad\Longleftrightarrow\quad
\operatorname{compilePuzzle}(I)\notin L.
$$

[CSlib Frontier's `ThreeDM_npHard`](https://github.com/cslib-community/cslib-frontier/blob/722de7971fc0399b10b6e2e3da0d8f2591144197/CslibFrontier/Computability/Complexity/Problems/ThreeDimensionalMatching.lean#L879-L885) supplies the source hardness theorem. Consequently [`bad_complete`](../lean/USP/Main.lean) proves the complement NP-complete. Taking complements gives **coNP-completeness of strong USP verification**.

Finally, [`Arithmetic.zeroBlock_eq` and `Arithmetic.zeroBlock_coNPComplete`](../lean/USP/Fixed.lean) give the same classification for divisibility of $F(A)$ by $2^q$ when the input is the valid table describing the restriction, with $q$ determined by the row count. Both languages reject invalid tables. The result concerns recognition of given puzzles. It leaves the extremal size of strong USPs and the matrix multiplication exponent open.
