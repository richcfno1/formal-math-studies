# Why a size-increasing injection can fail

## Which matching is required?

For a finite union-closed family $\mathcal F$ on $X$ containing a nonempty set, let $\mathcal F_x$ consist of its members containing $x$ and $\mathcal F_{\bar x}$ of those omitting $x$. [Kalai's question as formulated by Gowers](https://gowers.wordpress.com/2016/02/22/func4-further-variants/) asks whether some $x$ admits an injection $f:\mathcal F_{\bar x}\to\mathcal F_x$ with $|A|<|f(A)|$ for every $A$ in the domain. A set may lose elements in the matching. Only its cardinality must increase.

We give a family on 36 points in which each point fails. The key is to arrange failure at **two different sizes**. Most points fail the basic frequency test. The remaining points fail when we restrict the matching to the largest inputs.

Write $\mathcal G$ for the family of complements. The map $S\mapsto X\setminus f(X\setminus S)$ would inject members of $\mathcal G$ containing $x$ into strictly smaller members omitting $x$. Restricting the domain gives the necessary condition

$$
\#\{S\in\mathcal G:x\in S,\ |S|\le k\}
\le
\#\{T\in\mathcal G:x\notin T,\ |T|<k\}
\tag{1}
$$

for every $k$. In the original family this pairs inputs of size at least $r=|X|-k$ with targets of size at least $r+1$. We only use necessity. In [KalaiMatching.lean](../lean/KalaiMatching.lean), `obstruct` proves the contrapositive for any finite ground type.

## A family of boards

Let $I=\{0,1,2,3,4,5\}$ and $X=I\times I$. A board $S$ is a subset of $X$. A cell is selected when it belongs to $S$. Impose two rules.

- **P.** If row $i$ contains all five off-diagonal cells, it also contains $(i,i)$.
- **Q.** If $(i,i)$ and $(j,j)$ are selected, then $(i,j)$ is selected. This holds for each ordered pair of indices.

Let $\mathcal H$ consist of the boards satisfying both rules. Define

$$
\mathcal G=\mathcal H\cup\{S\subseteq X: S\text{ satisfies P and }|S|\le 6\},
\qquad
\mathcal F=\{X\setminus S:S\in\mathcal G\}.
$$

In [KalaiBoards.lean](../lean/KalaiBoards.lean), `Loose` means P and `Strict` means P together with Q. The names `big` and `allBoards` denote $\mathcal H$ and $\mathcal G$, respectively. A strict board can have any permitted size, including zero.

Each rule is preserved by intersection. If its premise holds in the intersection it holds in both operands, so both contain the required cell. Two strict boards therefore intersect in a strict board. If either board in $\mathcal G$ has at most six cells, their intersection has at most six cells and satisfies P. Thus $\mathcal G$ is intersection-closed (`inter`) and $\mathcal F$ is union-closed (`dual`). Both contain the empty board and the full board.

## Diagonal cells

Take $x=(i,i)$ and $k=6$. For each $T$ on the right of (1), insert $x$. This changes no off-diagonal cell, so P still holds. The result has size at most six, hence belongs to the left side even if it violates Q. Deleting $x$ recovers $T$.

This injection in the reverse direction misses the board consisting of the full row $i$. Its only possible preimage would be that row without $(i,i)$, in violation of P. Hence the left side of (1) is strictly larger (`diag`). The freedom to drop Q for small boards is exactly what permits this argument.

## Off-diagonal cells

Fix $x=(i,j)$ with $i\ne j$. At $k=36$ the right side of (1) counts all boards in $\mathcal G$ omitting $x$, since such a board has at most 35 cells. We first show that $x$ occurs in a strict majority of $\mathcal H$ and then bound the effect of the extra boards.

Fix the set $D=\{a:(a,a)\in S\}$ of occupied diagonal indices and put $w=|D|$. For a strict board the rows can now be chosen independently.

- If $a\in D$, row $a$ contains all columns in $D$ by Q and has $2^{6-w}$ choices.
- If $a\notin D$, its columns form any proper subset of $I\setminus\{a\}$ by P. This gives $2^5-1=31$ choices.

Write $b_a(D)$ for these row counts. Multiplying and summing gives

$$
|\mathcal H|=\sum_{D\subseteq I}\prod_{a\in I}b_a(D)
=\sum_{w=0}^{6}\binom{6}{w}2^{w(6-w)}31^{6-w}
=10\,239\,377\,346.
$$

To omit $x$, only row $i$ changes. If $i$ is outside $D$, omitting column $j$ leaves four optional cells and automatically prevents a full off-diagonal row. If both indices are in $D$, Q forces $x$. Otherwise $i\in D$ and $j\notin D$, so there is one fewer optional cell. The new factor is

$$
c_{ij}(D)=
\begin{cases}
16 & i\notin D,\\
0 & i,j\in D,\\
2^{5-w} & i\in D,\ j\notin D.
\end{cases}
$$

Thus the number of strict boards omitting $x$ is

$$
M=\sum_{D\subseteq I}c_{ij}(D)\prod_{a\in I\setminus\{i\}}b_a(D)
=5\,099\,040\,720.
$$

[KalaiCounting.lean](../lean/KalaiCounting.lean) proves the board-to-rows bijection with an arbitrary allowed set of columns in each row (`split_rows` and `row_product`). It specializes to all columns or to all except $j$ in row $i$. The interval count uses the inclusion of mandatory columns in the allowed columns. In particular, $w\le6$ always, and $w\le5$ in the last case of $c_{ij}$. Neither subtraction in the exponents can underflow.

Lean computes both sums over the 64 subsets of $I$ with `decide +kernel`. Simultaneously permuting the rows and columns reduces the second computation to $(0,1)$ (`permute`). This proves `bigCard` and `missingCard` without enumerating $2^{36}$ boards.

The excess of strict boards containing $x$ over those omitting it is

$$
|\mathcal H|-2M=41\,295\,906.
$$

Every additional board has at most six cells. Even if all additional boards omitted $x$, the excess would decrease by at most

$$
\sum_{s=0}^6\binom{36}{s}=2\,391\,496.
$$

The remaining excess is positive (`smallBound` and `offDiag`). This violates (1) for all thirty off-diagonal cells.

## Returning to the injection

[Main.lean](../lean/Main.lean) defines `exampleFamily` by complementation. The two cases prove `no_larger` for every cell. The intermediate predicate `Larger` uses a total function with injectivity required only on the specified domain. Any embedding of the actual subfamilies extends to such a function by using the empty set elsewhere (`extend_map`). This yields `Kalai.kalai_false` for the exact embedding predicate `HasInjection`.

[Audit.lean](../lean/Audit.lean) rephrases the statement using a function on the two subtypes and `Function.Injective`. It also checks three small boards to distinguish P from Q.

## Optional numerical check

The [independent script](../scripts/check.py) enumerates row masks satisfying the rules. For each fixed diagonal it multiplies six polynomials whose coefficients count rows by size. It uses the P counts for sizes through six and the joint P and Q counts for larger sizes. The table gives the resulting counts in $\mathcal F$.

| Point | $r$ | Inputs omitting the point of size at least $r$ | Targets containing it of size at least $r+1$ |
| --- | ---: | ---: | ---: |
| Diagonal | 30 | 384,163 | 384,162 |
| Off-diagonal | 0 | 5,140,406,353 | 5,099,541,550 |

The exact full-family counts in this table are auxiliary. The Lean proof needs only the strict inequalities, which it derives independently.
