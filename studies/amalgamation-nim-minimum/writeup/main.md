# A smallest counterexample in Amalgamation Nim

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Locke and Handley predicted a first-player win from certain positions with heaps of size at most four. We give a second-player strategy for twelve heaps with 28 coins. We also show that this is the unique counterexample of minimum total size. Lean verifies the strategy against the unrestricted rules and proves a winning move exists for each of the other 910 eligible starts up to that size.

## 1   The conjecture and the exception

A position is a finite multiset of positive heap sizes. One move either removes a positive number of coins from a heap, discarding it if it becomes empty, or replaces two nonempty heaps by their sum. The last player to move wins. Distinct heaps of the same size can be merged. Any heap created by a merge is available on the next turn, even when it exceeds four.

Write $N$ for positions winning for the player to move, $P$ for those losing. We follow [1, p. 2] and list sizes in square brackets. In angle brackets, the entries count heaps of each size. Thus $H(a,b,c,d)=\langle a,b,c,d\rangle$ contains $a$ heaps of size one, $b$ of size two, $c$ of size three and $d$ of size four.

**Conjecture 10 [1, p. 9].** If $a+c$ is even and at least one of the four nonnegative integers $a,b,c,d$ is odd, then $H(a,b,c,d)$ belongs to $N$.

**Theorem 1.** Among positions satisfying these hypotheses with $a+2b+3c+4d\leq 28$, exactly one belongs to $P$. It is

$$ H_*=\langle 3,3,5,1\rangle=[1,1,1,2,2,2,3,3,3,3,3,4]. \qquad (1) $$

Indeed $3+5=8$ and all four multiplicities are odd. The sum of heap sizes is $3+6+15+4=28$. In particular the conjecture fails, and every counterexample has at least 28 coins.

## 2   A finite strategy for an unrestricted game

Write $H\to J$ for one move, $w(H)$ for the total number of coins and $h(H)$ for the number of nonempty heaps. The rank $\rho(H)=w(H)+h(H)$ strictly decreases. A cut decreases $w$ and never increases $h$. A merge preserves $w$ and decreases $h$ by one. Hence the outcome clauses are well founded.

$$ N(H)\Longleftrightarrow \exists J\, (H\to J\ \wedge\ P(J)), \qquad P(H)\Longleftrightarrow \neg N(H). \qquad (2) $$

**Lemma 2.** Suppose a set $R$ has the following property. For every $H\in R$ and every move $H\to J$, some $K\in R$ satisfies $J\to K$. Then every member of $R$ is a $P$-position. Any position with a move into $R$ is an $N$-position.

**Proof.** Use strong induction on $\rho(H)$. If $H$ has no move, (2) gives $P(H)$. Otherwise the reply $K$ has smaller rank and so is losing by induction. Every $J$ is therefore winning, proving $P(H)$. The last assertion follows from (2).

**Certificate.** The certificate in `lean/Strategy.lean` contains 759 rows indexed from zero. The option `--show-table` of `scripts/check.py` displays them in readable form. Each row gives a position, then for each opponent move a reply and the index of the resulting row. There are 11148 replies. Row 0 is empty. For instance row 1 is $[1,1]$. After a deletion the reply removes the remaining heap. After a merge the reply removes the new heap of size two.

Row 197 contains (1). The facing table gives its complete first round. For example, after removing a unit, the second player can merge another unit with the four. This produces row 336. If the opponent again removes a unit, row 336 prescribes merging a two and a three to reach row 403. A player can follow the row indices throughout the game.

The table illustrates why a check confined to the four initial sizes would be insufficient. Even the first round can end with a heap of size seven. Section 4 verifies every legal first move and the legality of each chosen reply.

## 3   All openings from the exceptional position

In the first two columns, $x\to y$ reduces a heap of size $x$ to $y$ and $x+y$ merges heaps of sizes $x$ and $y$. The last two columns identify the position after the reply, with heaps in increasing order allowing ties.

| Opening | Reply | Row | Resulting heaps |
| --- | --- | --- | --- |
| $1\to 0$ | $1+4$ | 336 | $[1,2,2,2,3,3,3,3,3,5]$ |
| $1+1$ | $1+3$ | 263 | $[2,2,2,2,3,3,3,3,4,4]$ |
| $1+2$ | $2+2$ | 265 | $[1,1,3,3,3,3,3,3,4,4]$ |
| $1+3$ | $1+1$ | 263 | $[2,2,2,2,3,3,3,3,4,4]$ |
| $1+4$ | $1\to 0$ | 336 | $[1,2,2,2,3,3,3,3,3,5]$ |
| $2\to 0$ | $1+3$ | 261 | $[1,1,2,2,3,3,3,3,4,4]$ |
| $2\to 1$ | $2\to 0$ | 194 | $[1,1,1,1,2,3,3,3,3,3,4]$ |
| $2+2$ | $1+2$ | 265 | $[1,1,3,3,3,3,3,3,4,4]$ |
| $2+3$ | $1+4$ | 404 | $[1,1,2,2,3,3,3,3,5,5]$ |
| $2+4$ | $2\to 0$ | 459 | $[1,1,1,2,3,3,3,3,3,6]$ |
| $3\to 0$ | $3+4$ | 564 | $[1,1,1,2,2,2,3,3,3,7]$ |
| $3\to 1$ | $4\to 2$ | 123 | $[1,1,1,1,2,2,2,2,3,3,3,3]$ |
| $3\to 2$ | $4\to 1$ | 123 | $[1,1,1,1,2,2,2,2,3,3,3,3]$ |
| $3+3$ | $1+1$ | 468 | $[1,2,2,2,2,3,3,3,4,6]$ |
| $3+4$ | $3\to 0$ | 564 | $[1,1,1,2,2,2,3,3,3,7]$ |
| $4\to 0$ | $1+2$ | 137 | $[1,1,2,2,3,3,3,3,3,3]$ |
| $4\to 1$ | $2+2$ | 194 | $[1,1,1,1,2,3,3,3,3,3,4]$ |
| $4\to 2$ | $3\to 1$ | 123 | $[1,1,1,1,2,2,2,2,3,3,3,3]$ |
| $4\to 3$ | $2\to 1$ | 138 | $[1,1,1,1,2,2,3,3,3,3,3,3]$ |

There are $1+2+3+4=10$ cuts, six merges using unequal sizes and three using equal sizes. A merge of two fours is unavailable. Interchanging two heaps of equal size has no effect on any option of a multiset.

## 4   How the kernel checks the moves

For a position $H$ with fewer than 32 heaps, put

$$ C(H)=\sum_{x\in H}32^x,\qquad f(z,x)=\lfloor z/32^x\rfloor\bmod 32. \qquad (3) $$

Every eligible start considered here has at most 28 heaps. The heap count cannot increase. The digit $f(C(H),x)$ therefore counts occurrences of $x$ exactly. To see this, the sum $l$ of terms from smaller heaps satisfies $32l\leq h(H)32^x$, so $l<32^x$. The terms from larger heaps vanish modulo 32 after division, and the remaining count is below 32.

For $z=C(H)$ and an occupied size $x$, put $u=z-32^x$. The legal options have codes

$$ u+\mathbf{1}_{y>0}32^y\quad (0\leq y<x),\qquad u-32^y+32^{x+y}\quad (y>0,\ f(u,y)>0). \qquad (4) $$

The second test counts the remaining heaps after taking out one occurrence of $x$. In particular it enforces distinct occurrences for a merge of equal sizes.

**Coverage.** The kernel checks $z<32^{15}$ at each losing row. Every occupied size there is at most 14 since $32^x\leq z$. The function `firsts` scans these occupied sizes in order. For each $x$ it lists all cuts, then all possible merges with $y\geq x$. The symmetry of addition covers the opposite order. The theorem `first_complete` puts the code of every genuine successor in this list.

**Replies.** An integer $64x+y$ encodes a cut when $y<x$, and otherwise a merge. The function `play` tests the availability conditions in (4) and requires $x>0$. The theorem `play_sound` constructs a legal multiset move for every successful test. It uses the digit formula even at a position immediately after an opponent merge, where heights may exceed 14. No bound on the height of the resulting heap appears in the rules.

## 5   Closure and minimum size

The rows form a binary search tree keyed by (3). In each row, replies are stored as consecutive base-4096 digits, least significant first. The function `covered` takes each successor code in turn, applies the next reply and checks that the resulting key can be found in the tree. A missing reply, a failed move test or a failed lookup prevents certification.

The theorem `checked` verifies these tests by kernel reduction. Let $R$ consist of positions with fewer than 32 heaps whose keys are found. Each successful lookup reaches a checked row. Coverage and reply soundness now give the hypothesis of Lemma 2, since no reply increases heap count. The kernel finds the key of (1) in this tree. This proves the losing half of Theorem 1.

To prove uniqueness, enumerate in order $d,c,b,a$. Choose $d$ from 0 to 7. Then choose $c,b,a$ from zero up to the respective bounds

$$ \left\lfloor\frac{28-4d}{3}\right\rfloor,\qquad \left\lfloor\frac{28-4d-3c}{2}\right\rfloor,\qquad 28-4d-3c-2b. $$

Retain the conjecture's hypotheses and omit $(3,3,5,1)$. These loops include every other eligible start. The kernel checks a move into $R$ for each of the 910 entries. Lemma 2 proves they are winning, finishing Theorem 1.

**Audit.** In namespace `Amalgamation`, `conjecture10_false` refutes the universal statement. Theorems `classify` and `minimum` give the sharp bound. An independent Python recursion evaluated 18459 states and regenerated the certificate.

### References

[1] S. C. Locke and B. Handley. [Amalgamation Nim](https://doi.org/10.5281/zenodo.10842684). INTEGERS 21 (2021), #G2. [Rules](https://math.colgate.edu/~integers/vg2/vg2.pdf#page=2) · [Conjecture 10](https://math.colgate.edu/~integers/vg2/vg2.pdf#page=9).

[2] LuminaBench. [Eventual periodicity in three-heap Amalgamation Nim](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/amalgamation-nim-row-periodicity). 5 December 2026. This solves a separate question on p. 13 of [1] with only three heaps.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. Use the optional flag `--show-table` to display the responses. The computation is separate from the [formal verification](../README.md).
