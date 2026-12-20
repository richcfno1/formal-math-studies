# A sharp counterexample on rare letters in crucial words for abelian powers

> Technical note for the Lean formalization. The main statement is [`Crucial.refutation`](../lean/Crucial.lean). This study has not undergone journal peer review.

**Result.** We disprove Conjecture 2 of Avgustinovich, Glen, Halldórsson and Kitaev. A word of length 188 over four letters avoids abelian seventh powers, and every right extension creates one. Three letters other than the one with the longest minimal completion occur fewer than 49 times each. A comparison of partial block counts proves that seven is the first possible exponent and 188 is the shortest length at that exponent, even if we drop internal avoidance. The conjectured frequency restriction holds again at eight. Lean 4 checks both the example and the bounds.

## 1   The frequency conjecture

An abelian $k$th power consists of $k$ consecutive blocks of the same positive width with identical letter counts. A word $W$ on $n$ letters uses all $n$. Call it weakly crucial if $Wx$ ends in an abelian $k$th power for every letter $x$. It is crucial if it is also free of such powers as contiguous factors.

Write $p_x$ for the smallest width of a completing power. The associated suffix of $W$ has length $kp_x-1$. Distinct letters have different widths. Otherwise, appending either letter to the same suffix makes every count divisible by $k$, which is impossible for $k\geq2$. Relabel in order of increasing $p_x$. We call a letter rare if it occurs fewer than $k^2$ times in $W$.

**Conjecture 2 [1, p. 607].** Among the first $n-1$ letters in this order, at most two are rare. The paper discusses both ordinary and weak cruciality.

**Theorem 1.** The conjecture fails for $k=7$ and $n=4$. For $2\leq k\leq8$, every failure has $k=7$ and length at least 188. Both conclusions hold for each notion of cruciality.

The exponent and length are minimized in that order. The separate Conjecture 1 in [1] asks for the shortest crucial word on a large alphabet. Our example concerns the distribution of counts in arbitrary crucial words and leaves that question open.

## 2   A word of length 188

Read the following four lines from left to right and concatenate them, with no separators. Each line contributes 47 letters.

`44344444421213313423243441244344444231442321342`

`31341424344441343242113433221244444434134413443`

`41323441224422443142334142443213444124342344243`

`13142432444433241421434443122144324431312443424`

The counts are $(28,35,42,83)$. The table gives the complete set of successful widths for each appended letter and the common Parikh vector of the seven blocks in the resulting suffix. The coordinates follow the order $1,2,3,4$.

| Letter | Widths | Counts per block |
|---|---|---|
| 1 | 5 | $(1,1,1,2)$ |
| 2 | 14 | $(2,3,3,6)$ |
| 3 | 26 | $(4,5,6,11)$ |
| 4 | 27 | $(4,5,6,12)$ |

**Verification.** For the extension by $x$, test each width $q$ from 1 through 27 at start $189-7q$, using zero-based indexing. For each internal factor, use every width $1\leq q\leq26$ and every start from 0 through $188-7q$. A test succeeds exactly when each of the last six blocks has the counts of the first. All

$$\sum_{q=1}^{26}(189-7q)=2457$$

internal tests fail. Only the four indicated extensions succeed. In particular, the power for the final letter covers the entire extension. All three other counts are strictly below $7^2$. This proves the negative part of Theorem 1.

The Lean theorem `Crucial.journal` states the result in forward reading order. The certificate checks the reversed word, using the fact that reversal reverses both the blocks and the letters in each block. The lemma `Run.rev` verifies the exact change of start. The independent script [`enumerate.py`](../scripts/enumerate.py) instead sorts the blocks directly in forward order.

## 3   Four completions viewed from the right

We prove a lower bound under weaker hypotheses. Choose any four distinct letters in a word, listed in increasing order of four successful widths $p_1<p_2<p_3<p_4$. Assume the first three are rare. These widths need not be minimal, and other letters may occur freely. In a conjectured exception one takes three rare letters and the final letter.

Let $M_{ij}$ count letter $j$ per block for completion $i$. Let $F_j(u)$ count letter $j$ in the last $u$ positions of $W$. For every $1\leq t\leq k$ the last $t$ blocks include the newly appended letter exactly once as an added position. Hence

$$F_j(tp_i-1)=tM_{ij}-[i=j].\qquad (1)$$

The brackets denote the indicator of equality. This subtraction of one applies to each partial completion, even when several blocks are taken.

**Lemma 2.** Each column is nondecreasing, with a strict increase in its own row, starting from an implicit zero. Each of the first three columns has final entry less than $k$.

**Proof.** The diagonal entry is positive because the appended letter lies in the power. For $i<h$, monotonicity in (1) at $t=k$ gives

$$kM_{ij}-[i=j]\leq kM_{hj}-[h=j].$$

Since $k\geq2$, an integer drop is impossible. Equality of the two entries is impossible if $h=j$. For $j<4$, the suffix of length $kp_4-1$ contains $kM_{4j}$ copies of $j$, fewer than $k^2$ by hypothesis. This proves the bounds.

**Lemma 3.** For any two rows and partial block numbers, the vector of differences

$$D_j=tM_{ij}-[i=j]-sM_{hj}+[h=j]\qquad (2)$$

has no strictly positive and strictly negative coordinates together.

**Proof.** The sign is constrained by the order of the two suffix lengths in (1). Allowing ties in individual coordinates is essential. Deleting unobserved coordinates preserves the constraint, even when they account for most of the word.

## 4   The unique triple of rare columns

For each $j=1,2,3$ list all quadruples $0\leq a\leq b\leq c\leq d<k$ with the strict step of Lemma 2 at $j$. Subtract one from the entries starting at that step. This bijection with weakly increasing quadruples on $0,\ldots,k-2$ gives $\binom{k+2}{4}$ choices per column.

For each candidate compute two sets of events $(i,h,t,s)$, taking $1\leq i<h\leq4$ and $1\leq s<t\leq k$. Put an event in the first set for $D_j>0$, in the second for $D_j<0$. A pair survives if neither positive set meets the negative set of the other. We only need these necessary tests. First retain pairs for columns 1 and 2, then add every column 3 compatible with both.

| Exponent | Choices per column | Pairs / triples |
|---|---|---|
| 2 | 1 | 1 / 0 |
| 3 | 5 | 5 / 0 |
| 4 | 15 | 10 / 0 |
| 5 | 35 | 18 / 0 |
| 6 | 70 | 37 / 0 |
| 7 | 126 | 50 / 1 |
| 8 | 210 | 87 / 0 |

The unique triple, at $k=7$, has columns

$$A=(1,2,4,4),\quad B=(1,3,5,5),\quad C=(1,3,6,6).\qquad (3)$$

For reproducibility, [`Crucial/Finite.lean`](../lean/Crucial/Finite.lean) checks that every survivor has exponent seven and exactly the entries (3). The Boolean test packs the two event sets as natural numbers and intersects them by bitwise AND. The proof `Chain.good` derives passage of the test from (1) for any actual word. All finite implications are evaluated by the Lean kernel. The intermediate counts in the table are independently computed by the Python script using explicit sets. The explicit witness establishes that the surviving triple is realizable.

## 5   The terminal column and the sharp bound

Write the fourth column as $(a,b,c,d)$. By Lemma 2, $c<d$. Four comparisons with the known columns in (3) suffice. Compare seven blocks of row 2 with four of row 3. In coordinate $A$ we have $14<16$, so $7b\leq4c$. Next compare three blocks of row 4 with six of row 2. Coordinate $B$ gives $15<17$, so $3d-1\leq6b$.

Five blocks of row 1 against one of row 4 give $5<6$ in $C$. Six blocks of row 1 against one of row 4 give $5>4$ in $A$. Consequently

$$7b\leq4(d-1),\quad d\leq2b,\quad 5a\leq d-1\leq6a.\qquad (4)$$

The first two bounds imply $d\geq8$. Then $a\geq2$, whence $d\geq11$ and $b\geq6$. Substituting back gives $d\geq12$. At equality the fourth column is forced to be $(2,6,11,12)$.

The four letters alone account for at least

$$7(4+5+6+12)-1=188$$

positions by (1) at the longest selected completion. This proves Theorem 1.

**Constructing the witness.** With all four columns fixed at equality, form the 28 vectors on the right of (1) and sort them by coordinate sum. They are nested coordinatewise. Starting at zero, realize each successive difference as a multiset of letters, concatenate these pieces and reverse the result. The prefix sums enforce all four completions. Within each piece we chose an order that passes the internal power tests. The script checks every multiset difference against the displayed word.

**Formal scope.** Theorems `Crucial.refutation` and `Crucial.minimum` give the disproof and the sharp pair. The stronger comparisons in §3 do not require an avoidance assumption.

### Reference

[1] S. Avgustinovich, A. Glen, B. V. Halldórsson and S. Kitaev. [On shortest crucial words avoiding abelian powers](https://doi.org/10.1016/j.dam.2009.11.010). Discrete Applied Mathematics 158 (2010), 605–607. [Conjecture 2 on the final page](https://bioinformatics.ru.is/papers/DAM_CrucialWords.pdf#page=4).
