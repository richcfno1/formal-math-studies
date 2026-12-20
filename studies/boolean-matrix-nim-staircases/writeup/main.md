# Pairing strategies in the Boolean matrix deletion game

*Technical note accompanying the Lean formalization.*

**Result.** A move deletes a nonzero row or column from a Boolean matrix. We prove the conjecture of Curran, Locke and Low that every even upper triangular staircase has Grundy value zero. Among fixed pairings within rows and within columns, the winning response on this board is unique. For arbitrary matrices we characterize which pairings work against all plays by a local test on two-by-two submatrices. On Ferrers boards we obtain an equivalent structural criterion based on even classes of lines. The results are formalized in Lean 4.

## 1. The staircase conjecture

Each row and each column is called a line. A legal move deletes a single line containing a one. Players alternate and the last move wins. A line of zeros can be discarded freely since no subsequent deletion can restore a one to it. We keep such lines in the bookkeeping for the strategy.

The Grundy value $G(S)$ of a remaining set of lines $S$ is the least nonnegative integer absent from the values after legal moves. In particular, it is zero exactly when no move goes to another zero. The all-zero board has value zero.

Let $U_n$ be the square matrix with entry one at $(i,j)$ exactly when $i\leq j$. We use the original ordering, with indices starting at zero.

**Theorem 1.** For every even $n\geq2$, $G(U_n)=0$.

Pair rows $0,1$ together, then $2,3$, and so on. Pair columns the same way. Reply to each deletion with the deletion of its partner. At the start of each round the remaining lines form complete pairs. A row pair and column pair cut out one of the three blocks

| Below diagonal | On diagonal | Above diagonal |
|---|---|---|
| $00\ /\ 00$ | $11\ /\ 01$ | $11\ /\ 11$ |

Here a slash separates rows. Every nonempty block has a one in each line. Thus a legal move leaves its mate legal in that very block. After the reply the invariant is restored. Induction on the line count proves Conjecture 1 of [1].

## 2. A local test with a converse

Keep the initial line labels throughout. Write $x\sim y$ if $x$ and $y$ are a row and a column meeting in a one. A line in $S$ is live if it has a neighbor in $S$. Let $p$ be a fixed-point-free involution of the initial lines, matching rows to rows and columns to columns. We require a partner even for a line that starts empty. Say that $p$ works if after every history of complete legal rounds, including the empty history, each legal move $x$ has the legal reply $p(x)$.

**Theorem 2.** A pairing works exactly when each block cut out by one row pair and one column pair is empty or has a one in each of its four lines. Equivalently, for every ordered pair of adjacent lines,

$$x\sim y\quad\Longrightarrow\quad p(x)\sim y\ \ \mathrm{or}\ \ p(x)\sim p(y).\qquad (1)$$

The test allows seven nonempty two-by-two matrices. There are two permutation matrices, four matrices with exactly three ones and the all-ones matrix. In particular, interchanging the partners need not preserve the matrix.

**Sufficiency.** At the beginning of each round, $S$ is a union of complete pairs. If $x$ is live, choose a neighbor $y$ in $S$. By (1) its mate has a neighbor among $y,p(y)$, both of which remain after deleting $x$. This proves that the reply is legal. Since each round shortens the list, the second player wins.

**Necessity.** Suppose $p$ works and fix $x\sim y$. Among complete-round histories keeping $x,y$ present, choose one with the fewest remaining lines. Their partners also remain. If the first player now takes $x$, the reply must be live, so there is some surviving $z$ with $p(x)\sim z$.

If $z$ lies outside the pair of $y$, play $z$ instead of $x$ from the chosen history. It is live by the same edge. The prescribed response $p(z)$ is legal by hypothesis. These two moves are on the side opposite $x$ and miss both $y$ and $p(y)$. Hence a strictly smaller complete-round board still contains $x,y$, a contradiction. This proves (1).

This argument only uses histories reachable by legal play. No assumption about the reachability of arbitrary subsets of pairs is needed.

## 3. Uniqueness on the staircase

**Theorem 3.** A fixed pairing within the two sides works on $U_n$ if and only if $n$ is even and every pair consists of the consecutive indices $2j,2j+1$ on its side.

Write $R(i)$ and $C(j)$ for the row and column partner indices. Applying (1) to a column $j$ and a row $i\leq j$ gives

$$i\leq C(j)\quad\mathrm{or}\quad R(i)\leq C(j).\qquad (2)$$

Suppose the first $r$ indices on both sides have been paired consecutively, where $r$ is even. This holds with $r=0$. If $r<n$, the column partner $c=C(r)$ must exceed $r$ because all smaller indices are already used. Now $C(c)=r$. Apply (2) to the column $c$ and every row $i$ with $r<i\leq c$. Only the second alternative is possible. Since no smaller partner is free, we get

$$R(i)=r\qquad(r<i\leq c).$$

The row involution is injective, so $c=r+1$. Both rows and both columns in the next pair are now forced. Repeating proves that $n$ is even and the pairing is unique. Theorem 1 supplies the converse. For odd order the absence of such a pairing gives no general conclusion about the Grundy value.

## 4. A criterion without specifying partners

A Ferrers board has line neighborhoods nested by inclusion on each side. This formulation permits arbitrary permutations of the two sides. Partition its lines into classes, each containing only rows or only columns. Two classes touch if at least one entry between them is one. Call a line **full** if it meets every line of every class touched by its class.

**Theorem 4.** A Ferrers board admits a working pairing within its sides exactly when it admits a partition into even classes with at least half the lines full in every class. For an arbitrary Boolean matrix the stated condition is sufficient.

Fullness is measured across all touched classes simultaneously. Being full in one particular rectangle of the partition may give too few edges in another rectangle. Empty classes can be omitted.

## 5. Proof of the class criterion

**Constructing partners.** Within each class, pair each line that is not full with a distinct full line. The remaining full lines are even in number, so pair them arbitrarily. For any edge $x\sim y$, either $y$ or $p(y)$ is full and therefore meets every line of the class of $x$, including $p(x)$. This gives (1). It proves sufficiency on any board.

**Constructing classes.** Suppose now that a pairing works. Label a line by its side and the set of opposite pairs it touches. Group equal labels. By (1), each line and its mate have the same label, so these classes are unions of pairs.

Suppose classes $A,B$ touch at $a\sim b$ with $a\in A$, $b\in B$. Choose $x\in A$ and $y\in B$. The label of $x$ shows it meets $b$ or $p(b)$. Call that neighbor $z$. Its label is the label of $b$ and hence of $y$. Since $z$ touches the pair of $x$, so does $y$. We have shown

$$y\sim x\quad\mathrm{or}\quad y\sim p(x)\qquad(x\in A,\ y\in B).$$

On a Ferrers board the neighborhoods of $x$ and $p(x)$ are comparable. The larger contains their union, hence all lines of every class touched by $A$. At least one line of each pair is therefore full. This proves necessity and completes Theorem 4.

**Example.** Consider the Ferrers board with row lengths $(4,4,3,3)$ and all ones placed on the left. A single class on each side suffices. The first two rows are full, as are the first three columns. Pair rows across the halves and pair consecutive columns.

| Row pair | Columns $0,1$ | Columns $2,3$ |
|---|---|---|
| $0,2$ | $11\ /\ 11$ | $11\ /\ 10$ |
| $1,3$ | $11\ /\ 11$ | $11\ /\ 10$ |

Pairing consecutive rows and consecutive columns instead would give the block $10\ /\ 10$ at the bottom right. Its empty column violates (1). The forced adjacent response from Theorem 3 is specific to the staircase.

## 6. Formalization and checks

The development uses Lean and Mathlib. Lines are Boolean-tagged natural indices. The definition `cell` interprets a matrix entry as an undirected edge, and `Live` requires both endpoints to remain. Thus every move erases one nonzero row or one nonzero column. The value `gr` is defined recursively as the minimum excluded value of the finite set of legal option values, with the number of remaining lines as the termination measure.

A line of zeros is never a legal move. The theorem `Same.value` proves equality of Grundy values whenever two remaining sets induce the same edges. In particular `trim_value` justifies the automatic removal of empty lines in Remark 1 of [1]. Keeping their labels in a response history preserves exactly the same playable moves.

The theorem `MatrixNim.conjecture_one` gives the unbounded journal assertion on the matrix with predicate $i\leq j$. Theorems `local_iff`, `unique_defense` and `ferrers_criterion` give Theorems 2–4. The last result encodes class labels by a side and a finite set of lines. Any finite partition can use its own classes as the set component. The proof of necessity uses unions of touched pairs instead.

An independent Python program recomputed the values for $U_1$ through $U_{10}$ as

$$1,\ 0,\ 1,\ 0,\ 1,\ 0,\ 2,\ 0,\ 2,\ 0.$$

It also tested a fixed pairing on all 65,536 four-by-four matrices by direct play, obtaining 4,096 working boards. The count agrees with the eight choices per block from Theorem 2. Exhaustive checks on Ferrers shapes, with empty lines retained, gave the following counts. A shape in an $n$ by $n$ box is a weakly decreasing list of $n$ lengths in $0,\ldots,n$.

| Box size | Shapes | With a pairing |
|---|---|---|
| $2$ | 6 | 3 |
| $4$ | 70 | 18 |
| $6$ | 924 | 128 |

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### Reference

[1] S. J. Curran, S. C. Locke and R. M. Low. [A Variant of Nim Played on Boolean Matrices](https://math.colgate.edu/~integers/xg4/xg4.pdf#page=4). INTEGERS 23 (2023), #G4. Rules and Remark 1 on p. 3, Conjecture 1 on p. 4. [DOI](https://doi.org/10.5281/zenodo.8174520).
