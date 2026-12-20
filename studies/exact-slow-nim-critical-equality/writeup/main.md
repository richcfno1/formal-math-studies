# Critical positions in exact slow Nim can exceed the predicted weight

**Related counterexample.** The companion study `four-move-slow-nim-remoteness` uses eleven piles with k = 4 and m = 18. Both examples disprove the same strict upper bound. All the proof dependencies for the present example are included here.

*Technical note accompanying the Lean formalization.*

**Result.** We disprove Conjecture 1 of Gurvich, Martynov, Maximchuk and Vyalyi on the weight of a critical position in exact slow Nim. A position on fourteen piles has Smith remoteness ten for nine-pile moves. Its weight is 99, and every strictly smaller position has a different remoteness. A truncation lemma proves the other two inequalities of the conjecture for all parameters. Lean verifies the comparison with Smith's original deletion process, a delaying strategy and a finite certificate for all the required positions.

## 1. Definition and result

A position $x$ is a vector of $n$ nonnegative pile sizes. A move selects exactly $k$ distinct positive piles and removes one token from each, with $0<k<n$. The player unable to move loses. Write $w(x)=\sum_i x_i$. The Smith remoteness $R(x)$ counts moves to termination when a winner wins as quickly as possible and a loser resists as long as possible. It is even at losing positions.

Use the product order. Thus $y<x$ means $y_i\leq x_i$ for all $i$ with at least one strict inequality. A position is **m-critical** if $R(x)=m$ and $R(y)\neq m$ whenever $y<x$ [1, p. 5]. The authors classify such positions for $n=k+1$. Their Conjecture 1 on p. 18 predicts, for arbitrary $0<k<n$,

$$ km\leq w(x)<k(m+1),\qquad \max_i x_i\leq m. \qquad (1) $$

**Theorem 1.** The lower bound on $w(x)$ and the bound on each pile in (1) always hold. The strict upper bound fails. With $n=14$ and $k=9$, the following position is 10-critical.

$$ X=(5,5,5,5,7,7,7,7,7,7,7,10,10,10). \qquad (2) $$

Its weight is $4\cdot5+7\cdot7+3\cdot10=99=9(10+1)$. The failure occurs at the first excluded integer weight for these parameters.

## 2. Remoteness and large piles

Let $F$ be the set of remotenesses of the children of $x$. Set $R(x)=0$ when $F$ is empty. Otherwise, if $F$ contains an even value, use one plus its smallest even value. If all its values are odd, use one plus its maximum. This recursion terminates because every move reduces weight by $k$.

**Lemma 2.** This recursion gives the deletion labels of [1, p. 4].

**Proof.** Initially all vertices remain. Suppose the surviving vertices in round $j$ are those with $R\geq2j$. The terminals in this induced graph have $R=2j$. Indeed every child of a vertex with this even label has a smaller odd label, and a vertex with larger label has a child with label exactly one less. A remaining vertex with a move to such a terminal has odd label at most $2j+1$, hence exactly $2j+1$. Conversely each vertex with that label has a child with label $2j$. Deleting the two classes proves the induction.

Following moves that decrease $R$ by one gives a play of length $R(x)$, proving $kR(x)\leq w(x)$.

**Lemma 3.** Suppose $R(x)=m$. If, at each coordinate, either $x_i=y_i$ or both $x_i>m$ and $y_i\geq m$, then $R(y)=m$.

**Proof.** Induct on $m$. Each move on $y$ is also available on $x$, and for $m>0$ the converse holds. After a common move, any child label on the $x$ side below $m$ transfers to the other side by induction. In reverse, a label below $m-1$ transfers, since the altered coordinates of the $y$ child are at least $m-1$.

For even $m$, all options on the $x$ side have smaller odd labels. The same is true on the $y$ side. If $m>0$, a child labelled $m-1$ is available on both sides. If $m=0$, both positions are terminal. For odd $m$, transferring the child labelled $m-1$ makes $R(y)$ odd and at most $m$. A smaller odd value would give a child with even label below $m-1$, which transfers back and contradicts $R(x)=m$.

Reducing a pile larger than $m$ to $m$ would preserve remoteness. This proves the pile bound in (1) by criticality.

## 3. Certifying an even upper bound

We use sets $T_m$ at the six even depths $0,2,\ldots,10$. Their rows are multisets of fourteen nonnegative sizes. A row at level $m$ asserts that every ordering of the displayed sizes has even remoteness at most $m$. Write $C_a(x)$ for coordinatewise truncation at height $a$.

At level zero the rows are terminal. At level $m\geq2$, every move from a row must have a legal reply producing $z$ with $C_{m-1}(z)$ in $T_{m-2}$. Induction and Lemma 3 show that $R(z)$ is even and at most $m-2$. Indeed each changed pile of the truncated position has size $m-1$, strictly above its remoteness. The position just before the reply thus has odd remoteness at most $m-1$. The row assertion follows.

| Level | Rows | Replies |
| --- | --- | --- |
| 0 | 7 | 0 |
| 2 | 83 | 344 |
| 4 | 427 | 5045 |
| 6 | 505 | 13564 |
| 8 | 178 | 6472 |
| 10 | 1 | 17 |

The supplied certificate contains (2) at level ten. For example, take four fives and five sevens on the first move. In the child select two fours, two sixes, two sevens and three tens. The resulting row at depth eight is

$$ (3,3,4,4,5,5,6,6,6,6,6,9,9,9). $$

To list all rows, run `python -B scripts/check.py --strategy-out strategy.txt` from the study directory. Each indented entry lists the position after the first move, the nine pile sizes selected in reply, and the truncated target row. For equal sizes, select the stated number of distinct occurrences. Section 4 gives the checks justifying all 25442 replies without an assumption about the program that found them.

## 4. Checking a row

For fourteen labelled piles define the key $z$ and the selection code $u$ of an index set $D$ by

$$ z=\sum_i16^{x_i},\qquad u=\sum_{i\in D}16^{x_i}. \qquad (3) $$

Every digit is at most fourteen. Thus the base-16 digit $f_h(z)$ counts piles of height $h$, including zeros. The residue $u\bmod 15$ is exactly $|D|$, since each term contributes one and there are fewer than fifteen terms.

**All first moves.** Rows at depth $m$ are capped at $m+1\leq11$. Starting at $h=11$ with $q=9$ choices still required, let $b_h=(z\bmod 16^h)\bmod 15$. This counts piles of height below $h$. Enumerate all integer choices $d$ of piles of height $h$ satisfying

$$ \max(0,q-b_h)\leq d\leq\min(q,f_h(z)). $$

Continue one level lower with $q-d$ required. Stop successfully when none are required, and reject a positive quota at height zero. Every legal labelled choice occurs by its counts, since all selected piles below $h$ are among the $b_h$ available ones.

**One reply.** The checker verifies the selected counts against the child digits, excludes height zero and requires residue nine modulo fifteen. One can choose the requested number of indices within each height independently. Their union then has size nine. A move with selection code $u$ changes the key to

$$ z-u+u/16=(16z-15u)/16. $$

To truncate the result at $a$, replace its key $v$ by

$$ v\bmod 16^a+16^a\left(14-((v\bmod 16^a)\bmod 15)\right). $$

The second term replaces all piles of height at least $a$. A successful lookup of this key in the preceding tree supplies a verified row. The kernel proves coverage of first moves, existence of labelled replies and both arithmetic formulas.

## 5. Delaying play and excluding smaller positions

**Exact value.** Section 3 gives $R(X)$ even and at most ten. On turns one, three and five let the first player select all four original fives, all three tens and two different original sevens each time, using six distinct sevens in total. All piles are still positive at the start of each of these turns. The second player always chooses a move decreasing remoteness by one. From an even label every move decreases it to an odd label, so these three pairs of moves decrease remoteness by at least six.

After six moves every original seven has at least $7-1-3=3$ tokens, and every original ten has at least four. Therefore at least nine piles still have at least three tokens. Any play lasts at least three further moves. The remaining remoteness is even, so it is at least four. This proves $R(X)=10$.

**Criticality.** If $Y<X$ and $R(Y)=10$, then $90\leq w(Y)\leq98$. To enumerate the possible keys define

$$ F_h(i)=\max\{Y_i,\min(X_i,h)\},\qquad 0\leq h\leq10. $$

Starting at $F_{10}=X$, each step from $F_h$ to $F_{h-1}$ decreases some piles of current height $h$ by one, reaching $F_0=Y$. The total number of individual decreases is $99-w(Y)$. For each budget from one through nine the checker descends from height ten, trying all counts up to the lesser of the current multiplicity and remaining budget. It retains every result exhausting the budget. This covers all labelled smaller vectors in the indicated range.

For each of the resulting 1636 entries the checker verifies either a move to a position recognized at depth eight after truncation at nine, or direct recognition there. The former gives odd remoteness, the latter even remoteness at most eight. In the direct case the only vectors up to permutation are

$$ (3,5,5,5,6,6,6,6,6,6,6,10,10,10), $$

$$ (4,5,5,5,5,6,6,6,6,6,6,10,10,10). $$

Thus no smaller position has remoteness ten, completing Theorem 1.

## 6. Verification and scope

The game in Lean is played on functions from `Fin n` to the natural numbers. A move uses a finite set of indices. The definition `CriticalAt` compares against every smaller vector, including decreases of several entries and zero coordinates. The key computation enters only in the proof of the finite certificate.

| Formal result | Declaration in `Critical` |
| --- | --- |
| Deletion labels | `smith` |
| Truncation lemma | `preserve` |
| Delaying play | `delayed` |
| Coverage and legality | `first_complete`, `key_legal` |
| Smaller vectors | `starts_complete`, `exclude` |
| Exact remoteness | `witness_value` |
| Criticality | `counterexample` |
| Negative answer | `conjecture1_false` |
| Other two bounds | `remaining_bounds` |

Lean checks the stored rows and replies by kernel reduction.

**Separate computation.** A Python recursion with no truncation visits 763384 distinct multisets in the census of (2) and its relevant smaller vectors. It gives remoteness nine in 1634 smaller cases and eight in the two displayed cases. The Lean proof uses the weaker conclusions in Section 5, which already exclude ten in every case. The program also reconstructs the certificate for comparison with the supplied files.

The counterexample concerns the generalization in Section 4 of [1]. The classification in Theorem 1 of [1] assumes $n=k+1$ and remains unaffected.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### Reference

[1] V. Gurvich, D. Martynov, V. Maximchuk and M. Vyalyi. [On Remoteness Functions of Exact Slow k-NIM with k + 1 Piles](https://doi.org/10.5281/zenodo.13909093). INTEGERS 24 (2024), #G1. [Rules](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=2) · [Smith labels](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=4) · [Criticality](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=5) · [Conjecture 1](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18).
