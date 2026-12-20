# Losing positions in Minnie for any number of heaps

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove the conjecture of Mullen and Nowakowski that the first player wins in Minnie if the two smallest heaps contain at least four and six tokens, respectively. We determine the unique winning reduction of a chosen smallest heap by two parity tests. We then classify all losing positions, including those with several small heaps. The classification uses only the multiset of sizes and involves no recursion through positions. All results are verified in Lean 4.

## 1   The question and an explicit winning move

A position is a finite multiset of positive integers. On each turn, remove from a single heap any positive number of tokens at most the current minimum heap size. Delete a heap that becomes empty. The player who makes the last move wins.

Write $a:X$ for the multiset obtained by adjoining size $a$ to $X$. Use $T(X)$ for the sum of the sizes and write $X\geq a$ if all its entries are at least $a$. Define

$$F(X)=\sum_{x\in X}\lfloor x/2\rfloor.$$

Let $B(X)$ hold when the assertion that $F(X)$ is odd has the same truth value as the assertion that all sizes in $X$ are even.

**Theorem 1.** Suppose $a\geq4$, $X$ is nonempty, $X\geq a$ and $X\geq6$. In $a:X$ reduce the chosen heap of size $a$ to

$$r(X)=1\text{ for odd }T(X),\quad 2\text{ for even }T(X)\text{ with }B(X),\quad 3\text{ otherwise.}$$

This move wins and is the only winning move on that heap. In particular it proves Conjecture 1 of [1], where the previous analysis covered up to three heaps.

The tail $X=(7,7)$ gives $F(X)=6$ and $B(X)$ is true, so reduce to two. With $X=(7,9)$ the answer is three. Both bounds on the two smallest heaps are sharp. The positions $(3,8)$ and $(5,5,11)$ are losing, as we show below.

## 2   A simultaneous induction

Call a position $P$ if the player to move loses and $N$ if that player wins. A position is $N$ exactly when some legal option is $P$. The empty position is $P$. All our inductions are well founded since every move decreases $T$.

A central observation is that lowering any size by two, discarding zero if necessary, preserves the parity of $T$ and the truth of “all sizes are even” but decreases $F$ by one. Therefore it reverses $B$. Lowering by four preserves $B$.

We prove the following statements together by strong induction on the total number of tokens in the position being classified. In each $a:X$ the displayed $a$ is a smallest heap.

**A. Unit heaps.** If $T(X)$ is even, then $1:X$ is $N$. If $T(X)$ is odd and $X$ is $N$, then $1:X$ is $P$.

**B. Odd tails.** If $a\geq2$ and $T(X)$ is odd, then $a:X$ is $N$.

**C. An auxiliary family.** The position consisting of a three and any number of fours is $N$.

**D. A heap of two.** For $T(X)$ even, $2:X$ is $P$ exactly when $3\notin X$ and $B(X)$ holds.

**E. A heap of three.** If $X\geq6$ is $N$, $T(X)$ is even and $B(X)$ fails, then $3:X$ is $P$.

**F. Large heaps.** If $a\geq4$ and $X\geq6$, then $a:X$ is $N$.

**G. An auxiliary tail.** If $X\geq2$, $3\notin X$, $T(X)$ is even and $B(X)$ holds, then $X$ itself is $N$.

We first prove A–F using only assertions about smaller totals. We then prove G using some results at the current total. This order is important because proving D for $2:X$ requires G for $X$.

## 3   The smallest heap is one

Suppose $T(X)$ is even. If $X$ is empty we can take the single token. Otherwise it suffices to lower an entry of $X$ by one so that the resulting multiset $Y$ is $N$. Indeed $T(Y)$ is odd, so A at a smaller total says that $1:Y$ is $P$.

Let $m$ be the minimum of $X$. If $m$ is odd and at least three, lower it to $m-1$. The new minimum is even and at least two. Since $T(Y)$ is odd, the sum after excluding this minimum is odd. Thus B at a smaller total gives $N$ for $Y$.

Now $m$ is one or even. When some entry is larger than $m$, lower that entry and retain the original minimum. If $m=1$, A applies to $Y$ because the tail beyond that one has even sum. If $m$ is even, B applies as before.

It remains to consider $X$ constant. When all entries are ones, there are at least two, and removing one leaves an odd number of ones. This is $N$ by A. When all are twos, lowering one gives a unit heap with even tail, again $N$. With all fours use C on the resulting three and the remaining fours. With $m\geq6$ use F on $m-1$ and the remaining heaps. All these uses involve smaller totals.

For the second half of A, suppose $T(X)$ is odd and $X$ is $N$. Removing the displayed unit gives $X$. Any other move gives $1:Y$ with $T(Y)$ even, hence $N$ by A at a smaller total. Therefore $1:X$ is $P$.

**Proofs of B and C.** For B, remove the displayed heap if $X$ is $P$. If $X$ is $N$, reduce that heap to one and use A. For C the lone three is winning. Otherwise reduce any four to one. The remaining tail consists of a three with one fewer four, so it is $N$ by C at smaller total and has odd sum. The move wins by A.

These arguments also show that $1:X$ is $P$ precisely when $T(X)$ is odd and $X$ is $N$. Necessity of the latter condition follows by taking the unit heap.

## 4   Heaps of two and three

**Proof of D.** Let $T(X)$ be even. First suppose $3\notin X$ and $B(X)$ holds. Deleting the displayed two leaves $X$, which is $N$ by G at a smaller total. Lowering it to one gives $N$ by A.

A decrease of one in $X$ leaves an odd tail. If its minimum is at least two, B applies. If a new unit has appeared, the total is now odd, so A applies. A decrease of two in $X$ leaves an even tail with minimum at least two if nonempty, since $X$ had no three. It reverses $B(X)$, so D at a smaller total gives $N$. All moves have been covered.

Conversely, if $X$ contains a three, reduce that three to one. The tail after removing the new unit has a two and odd total, so it is $N$ by B. The resulting position is $P$ by A. If $X$ is empty, take the two.

Assume then that $X$ is nonempty, contains no three and fails $B$. Some entry differs from five. Indeed a nonempty collection of fives has even $F$ and is not all even, so it satisfies $B$. Decrease an entry different from five by two. The new tail has no three, remains at least two wherever nonempty, and now satisfies $B$. The move wins by D at smaller total.

**Proof of E.** Consider $3:X$ with $X\geq6$ a winning position of even sum and with $B(X)$ false. Deleting the three gives $N$ by assumption. Lowering it to one or two gives $N$ by A or D.

Decreasing any other heap by one or three makes the tail odd and leaves all its sizes at least three. Use B. Decreasing by two leaves a tail of even sum with every size at least four and with $B$ true. In that position the player can lower the three to two and win by D. Thus all options of $3:X$ are $N$, which is E.

The exclusion of the size three in D is essential. Its reduction to one provides a separate winning move even when the parity test alone would predict a loss.

## 5   Closing the induction and proving Theorem 1

**Proof of F.** If $X$ is $P$, take the whole smallest heap. Otherwise $X$ is $N$. If $T(X)$ is odd, reduce the smallest heap to one and apply A. For even $T(X)$ reduce to two when $B(X)$ holds and to three when it fails. Assertions D and E, respectively, make these winning moves. Each of the new positions has smaller total.

**Proof of G.** The empty multiset fails $B$, since $F$ is zero and the condition on every entry is vacuous. Take a smallest size $m$ of $X$ and write $X=m:Y$. The hypotheses exclude one and three.

If $m=2$, the even tail $Y$ fails $B$ because removing a two reverses that test. Use D for $X$ itself. If $m=4$, the even tail $Y$ satisfies $B$. Reducing the four to two gives a losing position by D at smaller total. For $m=5$ the sum of $Y$ is odd, so use B on $X$. Finally for $m\geq6$ use F on $X$. In these last cases B and F are already available at the current total. This closes the simultaneous induction.

**Proof of Theorem 1.** The nonempty tail $X\geq6$ is itself $N$ by F. The second part of the proof of F therefore gives precisely the claimed reduction. Any two different reductions of the same smallest heap lead to comparable positions. From the larger remaining heap one can legally move to the smaller one, including zero, because all other heaps are at least as large. Both positions cannot be $P$. This proves uniqueness on the chosen heap.

## 6   Beyond the two thresholds

We proceed to determine every losing position. The conclusions for one and two are already exact by A, B and D. Larger heaps require separate work only when the minimum is three, four or five. For clarity, in what follows a multiset consisting entirely of fours includes the empty multiset. All displayed first heaps are still smallest.

## 7   The complete test for a three

**Lemma 2.** The position $3:X$ is $P$ precisely when $T(X)$ is even and either of the following holds.

**I.** The tail contains a three and satisfies $B$.

**II.** The tail contains neither three nor five, has an entry other than four and fails $B$.

**Proof.** Induct on $T(X)$. An odd tail is settled by B of Section 2. With even tail, if $3\notin X$ and $B(X)$ holds, reduce the three to two by D. An all-four tail gives $N$ by C.

If $B(X)$ fails and $3\in X$, some entry is at least five. Otherwise all sizes are three or four with an even number of threes, which makes $F$ even and $B$ true. Decrease such an entry by two. This leaves a three and makes $B$ true. If instead $3\notin X$ but $5\in X$, decrease a five to three with the same effect. By induction both moves reach case I.

Now suppose I or II holds. We first check that $X$ itself is $N$. In I this follows by B since removing one three leaves odd sum. In II, if a four occurs, lower it to three. Removing the four from the tail preserves II, so the new position is $P$ by induction. If there is no four, $X$ is nonempty with all sizes at least six, so F applies. Hence deleting the displayed three loses. Lowering it to one or two also loses by A and D.

It remains to reduce an entry $y\geq4$ in $X$. A new unit can arise only from a four. Deleting that unit leaves a $P$ position by induction because dropping a four preserves I or II. A new two also gives $N$ since another three remains. For a new size at least three, an odd decrease gives an odd tail, hence $N$. A decrease by two reverses $B$. Case I retains a three, and II acquires no three because there was no five. The induction hypothesis gives $N$ in each case. Thus the test is exact.

For example, $3:(8)$ satisfies II. It is a losing position with the second heap arbitrarily replaceable by any multiple of four at least eight.

## 8   Fours and the exceptional fives

**Lemma 3.** A position with smallest heap four is $P$ exactly when all heaps are fours and their number is even.

**Proof.** In a collection of fours, any reduction to one, two or three leaves $N$ by A, D or C, respectively. The tail has even sum and fails $B$. Hence deleting a four is the only move that could win. Starting from the empty position proves the parity rule.

For $4:X$ with $X$ not all fours, an odd tail gives $N$ by B. For an even tail containing five, reduce a five to one. The remaining tail beyond this unit contains the displayed four and has odd sum. Since removing a four keeps this sum odd, B gives $N$ for that tail and A makes the move winning. With no five, lower the four to two if $B(X)$ holds, and otherwise to three. Use D or Lemma 2, case II.

**A further parity for fives.** Call $X$ regular if every entry is five or at least eight. For these sizes define

$$s(y)=\lfloor y/4\rfloor-2+\mathbf{1}_{y\equiv1\ (\mathrm{mod}\ 4)},\qquad D(X)=\sum_{y\in X}s(y).$$

In particular $s(5)=s(8)=s(10)=s(11)=0$, $s(9)=1$. For regular $y$, $s(y+4)=s(y)+1$.

**Lemma 4.** The position $5:X$ is $P$ precisely when all five conditions hold. The tail has even sum, fails $B$, contains a five, is regular and has even $D(X)$.

**Proof of necessity.** Induct on $T(X)$ for both directions. Odd tails give $N$ by B. An even tail satisfying $B$ permits reduction to two by D. A tail without five gives $N$ by F.

If there is a six, lower it to one. The multiset left by deleting that six from $X$ satisfies $B$ because its half sum loses three and its odd entries are unchanged. Thus the displayed five in the tail beyond the new unit can win by moving to two. This tail has odd sum, so A makes the initial reduction to one winning.

## 9   Finishing the test for fives

If there is a seven, reduce it to two. The new tail beyond the two is obtained from $X$ by exchanging a seven for the displayed five. This preserves even sum and reverses $B$, so D gives a losing position.

We may therefore assume regularity. If $D(X)$ is odd, some entry is nine or at least twelve. Decrease that entry by four. The result stays regular, keeps a five, preserves the parity of $T$ and the value of $B$, and reverses the parity of $D$. By induction the new position is $P$.

**Proof of sufficiency.** Suppose all conditions of Lemma 4 hold. Removing the displayed five gives $N$ by B, since $X$ itself contains a five and has even sum. Reducing the displayed five to any of one, two, three or four gives $N$ by A, D of Section 2, Lemma 2 or Lemma 3, respectively. Any other five is interchangeable with it.

Let a size $y\geq8$ be decreased to $b$. If $b=3$ then $y=8$, and the tail beyond the three has odd sum. If $b=4$, the displayed five rules out the all-four exception. Both cases are $N$.

Suppose $b\geq5$. An odd decrease leaves an odd tail. A decrease of two reverses $B$. A decrease of four either creates a six or seven or reverses the parity of $D$ while preserving regularity. In every case the resulting tail fails the test in Lemma 4, so induction gives $N$. This completes the proof.

For $(5,5,11)$ the tail $(5,11)$ has even sum, $F=7$ and $D=0$. All five conditions hold. Replacing eleven by fifteen changes $D$ to one, turning a loss into a win.

## 10   A direct classification

For a nonempty position with minimum at least two, use D of Section 2 together with the odd-tail rule, and Lemmas 2–4. Minimum at least six gives $N$. Call the resulting collection of losing positions $K$, which excludes the empty multiset and positions with units.

## 11   The full result and its verification

**Theorem 5.** A position is $P$ exactly when it is empty, belongs to $K$, or is $1:X$ with $T(X)$ odd and $X\notin K$.

**Proof.** Only the last case needs checking. For $T(X)$ odd, $X$ is nonempty. If $X$ contains a unit, its own tail beyond that unit has even sum and A makes $X$ winning. Otherwise the exact test is membership in $K$. Hence for such $X$, being $N$ is equivalent to exclusion from $K$. Apply A and the fact that deleting the unit is legal.

The classification determines the outcome using counts, membership and parity tests on the original multiset. It also permits finding a winning option by testing legal moves. It does not determine Sprague–Grundy values at winning positions.

**Formal verification.** The Lean 4 proof uses multisets of natural numbers and defines winning recursively by decrease of the total number of tokens. The original conjecture is `Minnie.conjecture1`. The statement directly requires the two smallest sizes to exceed three and five.

| Mathematical result | Declaration in `Minnie` |
| --- | --- |
| Joint induction | `classify` |
| Explicit winning move | `winning_move` |
| Uniqueness on one heap | `unique_reduction` |
| Unit and two tests | `one_iff`, `two_iff` |
| Three to five | `three_iff`, `four_iff`, `five_iff` |
| Full classification | `all_heaps` |

An independent recursion agreed with Theorem 5 on all 497420 multisets with at most nine heaps and sizes at most thirteen. Of these, 50039 also met Theorem 1 and passed the check of the unique winning reduction on a chosen minimum heap.

### Reference

[1] T. Mullen and R. Nowakowski. The self-referential impartial game Minnie. INTEGERS 20 (2020), #G8. [Journal volume](https://math.colgate.edu/~integers/vol20.html) · [Rules, p. 2](https://math.colgate.edu/~integers/ug8/ug8.pdf#page=2) · [Conjecture 1, p. 10](https://math.colgate.edu/~integers/ug8/ug8.pdf#page=10).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
