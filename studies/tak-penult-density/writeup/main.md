# The minimum density of penults in Impartial Tak

*Technical note accompanying the Lean formalization.*

**Result.** In Impartial Tak, every move from a penult gives the other player an immediate win. We prove that the minimum density of tokens in a penult tends to $1/3$, resolving Conjecture 3 of Alexeev, Ellis, Richter and Thanatipanonda. The lower bound counts the empty squares adjacent to occupied components that touch the boundary. A separate construction extends alternating rows to a penult. Lean verifies both bounds, including a correction term for occupied boundary squares.

## 1. The game and the result

Players take turns placing identical tokens on vacant squares of an $n\times n$ board. The first player to form an occupied path from left to right or from top to bottom wins. Consecutive cells must share an edge. A position with no options is terminal. A nonterminal position with a terminal option is an **ult**. A nonterminal position whose every option is an ult is a **penult** [1, pp. 2–3].

Let $L(n)$ be the least number of tokens in a penult. Conjecture 3 of [1, p. 12] asks for constants $a,b$ with $L(n)\geq n^2/3+an+b$. The authors' weighted cross argument gives $7(n-4)^2/26$ for $n\geq5$ [1, Proposition 14].

**Theorem 1.** If $n\geq 2$ and a penult contains $t$ tokens, of which $r$ are on the boundary, then

$$ 3t\ \geq\ (n-2)^2+2r. \qquad (1) $$

In particular $a=-4/3$ and $b=4/3$ suffice for every board admitting a penult. We also give a direct construction proving

$$ L(n)\leq n\lceil n/3\rceil+6n\quad (n\geq 4),\qquad \lim_{n\to\infty}\frac{L(n)}{n^2}=\frac{1}{3}. \qquad (2) $$

The construction is useful for checking the limit independently. The snake diagrams in [1, Proposition 7] give a smaller linear error in the upper estimate.

## 2. Which empty cells can affect a win?

We work first on a finite undirected graph with vertex set $V$. Fix a boundary $B\subseteq V$ and a family of goal pairs in $B$. A win is an occupied path joining any goal pair. Assume the full graph has such a path. For the square grid the boundary contains every edge square and the goals pair any two cells on opposite sides.

Call an occupied set $T$ **safe** if it has no win and still has none after any one placement. Since the full board wins, a position is terminal exactly when it contains a win. A penult is safe. Moreover, for each empty vertex $x$ there is another empty vertex $y$ such that $T\cup\{x,y\}$ wins. We will also use the converse construction. Any safe set extends to a penult by choosing a safe superset of maximum cardinality. Each further placement leaves a nonterminal position that fails safety and hence has an immediate winning move.

On a square board of side at least two the empty set is safe. Consequently penults exist and the minimum is attained. For $n=1$ the only move from the empty board wins, so there is no penult. Although [1, p. 9] starts the notation at one, the minimum then has no ordinary value. We use the natural-number infimum convention $L(1)=0$ when a total function is wanted. With $b=0$ the claimed inequality includes this convention.

For $Y\subseteq T$, define $C(Y)=B\cup N(Y)$, where $N(Y)$ consists of all neighbors of vertices of $Y$. Say $Y$ is closed in $T$ if $T\cap C(Y)\subseteq Y$. The occupied components touching the boundary form such a set.

**Lemma 2.** If $T$ is a penult and $Y$ is closed in $T$, then every empty vertex belongs to $C(Y)$.

**Proof.** Fix an empty $x$ and the reply $y$ above. Take a simple winning path after both placements. Safety forces the path to contain both $x$ and $y$. Start at the end from which $x$ occurs first. All vertices before $x$ belong to $T$. Starting at the boundary and using closure step by step, all of them belong to $Y$. Thus $x$ is either a boundary vertex or adjacent to $Y$.

## 3. Counting from the boundary

**Theorem 3.** Suppose every vertex outside $B$ has at most $d+1$ neighbors, with $d\geq1$, and every vertex in $B$ has at most $c$ neighbors outside $B$. For any penult $T$, with $r=|T\cap B|$, one has

$$ |V|+dr\leq |B|+d|T|+cr. \qquad (3) $$

**Proof.** Start with $Y=\varnothing$ and $C(Y)=B$. Repeatedly add to $Y$ an occupied vertex $x\in C(Y)$ that is still outside $Y$. Throughout this process $Y\subseteq C(Y)$ since the cover can only grow.

If $x$ is on the boundary, all new vertices of $C(Y)$ are among its at most $c$ neighbors outside the boundary. Otherwise some neighbor of $x$ already belongs to $Y$. That neighbor is already covered, so $x$ brings in at most $d$ new vertices. The process stops with a closed set $Y$ containing all $r$ occupied boundary vertices. Summing the increments gives

$$ |C(Y)|\leq |B|+cr+d(|Y|-r). \qquad (4) $$

By Lemma 2, only occupied vertices outside $Y$ can remain uncovered. Hence

$$ |V|\leq |C(Y)|+|T|-|Y|\leq |B|+cr+d(|T|-r), $$

which proves (3). This last step allows occupied components that never reach the boundary.

**Proof of (1).** In a square grid, an interior vertex has four neighbors. A boundary vertex has at most one neighbor off the boundary, including at corners. The boundary contains $4n-4$ cells. Substituting $d=3$, $c=1$ in (3) gives

$$ n^2+3r\leq 4n-4+3t+r. $$

Moving the boundary terms proves (1). Taking a smallest penult gives $3L(n)\geq n^2-4n+4$. The count uses the fact that a path can start from either end. Local conditions around an isolated token alone would give no control on how many of its neighbors another token already covers.

## 4. Extending alternating rows

Use coordinates $0\leq x,y<n$ and assume $n\geq4$. On rows $y\equiv0\pmod{6}$ occupy all cells with $x\leq n-3$. On rows $y\equiv3\pmod{6}$ occupy those with $x\geq2$. Leave all remaining cells empty. Call the resulting position $S$.

**Safety.** A path in $S$ lies in one row. After adding a single cell, a connected component still meets at most one occupied row of $S$, since consecutive occupied rows differ by three. The component is either a singleton or contained within one step of a single row segment. Its vertical span is at most two. It misses at least one of the left and right sides because the row segment stops two cells short of one side. Neither type of crossing is possible.

**Forced vacancies.** Extend $S$ to a maximal safe set $T$. In any two consecutive occupied rows $y,y+3$ of $S$, fix $2\leq x\leq n-3$. Both $(x,y+1)$ and $(x,y+2)$ must stay empty. If one were occupied, adding the other would join the two row segments, which reach opposite sides. If both were occupied there would already be a win.

| Seed and a bridge | A penult extension |
| --- | --- |
| `XXXXXXXX..` | `XXXXXXXX..` |
| `....o.....` | `XX......X.` |
| `....o.....` | `X........X` |
| `..XXXXXXXX` | `..XXXXXXXX` |
| `..........` | `X.......XX` |
| `..........` | `XX.......X` |
| `XXXXXXXX..` | `XXXXXXXX..` |
| `..........` | `XX......X.` |
| `..........` | `X........X` |
| `..XXXXXXXX` | `..XXXXXXXX` |

In the seed on the left, `o` marks the two cells at $x=4$ that must stay vacant between rows 0 and 3. On the right, greedily adding safe tokens in row order gives a 48-token penult on the same $10\times10$ board. Each `X` marks an occupied cell.

## 5. Density and verification

Every occupied cell of $T$ from Section 4 belongs to one of three regions. It lies in the first or last two columns, in the last two rows, or in a row whose index is divisible by three. Indeed, every other cell is in a forbidden pair between consecutive occupied rows of $S$. Counting the regions separately gives

$$ L(n)\leq |T|\leq 4n+2n+n\lceil n/3\rceil\leq (n^2+20n)/3. $$

Together with (1) this yields, for $n\geq4$,

$$ \frac{1}{3}-\frac{4}{3n}\leq\frac{L(n)}{n^2}\leq\frac{1}{3}+\frac{20}{3n}. $$

The squeeze theorem gives (2). This argument leaves the best linear term and the complete set of attainable penult sizes undetermined.

**Formalization.** The Lean definition of a path permits repeated vertices. A shortest walk between any joined endpoints has no repetition. The formal version of Lemma 2 works directly with walks. If $x$ were uncovered, following the walk from either end could only reach $y$ before $x$. The two prefixes concatenate at $y$, giving a win with $y$ alone. The graph proof chooses a largest $Y$ satisfying $Y\subseteq T\cap C(Y)$ and (4) with $|Y\cap B|$ in place of $r$, then proves closure by a one-vertex extension.

| Module | Declarations in `Penults` |
| --- | --- |
| Game | `Penult.safe`, `extend` |
| Cover | `Penult.dominates`, `graph_bound` |
| Grid | `lower`, `exists_penult` |
| Stripes | `seed_safe`, `bridge`, `seed_extension` |
| Density | `sharpened`, `conjecture3`, `density` |

A separate exhaustive search through side four found 0, 1, 6 and 378 penults on labelled boards.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### Reference

[1] B. Alexeev, P. Ellis, M. Richter and T. A. Thanatipanonda. [The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games](https://doi.org/10.5281/zenodo.15283760). INTEGERS 25 (2025), #G1. [Definitions](https://math.colgate.edu/~integers/zg1/zg1.pdf#page=2) · [Conjecture 3](https://math.colgate.edu/~integers/zg1/zg1.pdf#page=12).
