# Maximum sorting time for the monotone stack

**Overview.** A stack may contain increasing pairs or decreasing pairs, but never both types at once. Apply its greedy sorting map repeatedly to a permutation of length $n\geq3$. We prove that the maximum time to reach the identity is $2n-3$ for odd $n$ and $2n-4$ for even $n$. This resolves Conjecture 4.1 of Mi, Xu and Yang. The proof counts entries that are extreme relative to everything to their right. When a pass starts at a global extreme, a contraction preserves every subsequent test for monotonicity. The equality conditions in the resulting bound account for the parity effect.

## 1   Sorting time

Read the stack from top to bottom. A candidate entry is pushed precisely when the new stack contains at most one of the two patterns $12,21$ as subsequences. On failure, pop the top into the output and retry the same entry. On exhaustion, pop the whole stack. Denote this map by $t$. On distinct entries admissibility means strict monotonicity in either direction. A stack of size one can acquire either orientation at the next push.

For a permutation $p$ of $1,\ldots,n$, let $m_t(p)$ be the least nonnegative $j$ for which $t^j(p)$ is increasing.

**Theorem 1.**  For every $n\geq3$, with $\epsilon_n=1$ for even $n$ and $\epsilon_n=0$ for odd $n$,

$$\max_{p\in S_n}m_t(p)=2n-3-\epsilon_n.\qquad (1)$$

[Mi, Xu and Yang](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A22.pdf#page=4) established eventual sorting and gave families attaining the proposed times. The missing upper bound is the main result here. We also give a self-contained proof of attainment.

## 2   Extremes read from the right

We use words of distinct integers, with concatenation denoted by juxtaposition. A letter is **extreme** in a word if it is the minimum or the maximum. A **record** is a letter extreme in the suffix beginning at that letter. This counts both right-to-left maxima and minima, counting the final letter just once. Let $R(p)$ be the number of records. For length $n\geq2$,

$$2\leq R(p)\leq n.$$

Indeed the final two letters are always records. The first input stays at the stack bottom until the final unloading since a second entry is always admissible. In particular $t(p)$ ends with the first letter of $p$.

**Lemma 2.**  Every record of $p$ is a record of $t(p)$. When the first letter is not extreme in $p$, the record count increases by at least one.

**Proof.**  The first letter finishes last and is therefore a record after a pass. Now take a later record $b$. By negating the letters we may suppose the first letter is greater than $b$. At the instant $b$ is pushed, everything under it is greater than $b$, since the stack is monotone and its bottom is greater.

If all remaining inputs are greater than $b$, every letter that can follow it in the output is greater as well. If all are smaller, $b$ stays in the stack. Indeed a new entry smaller than $b$ can pop entries above $b$, yet it always fits once $b$ is exposed. At final unloading only larger entries can follow $b$. This proves both assertions.

Swapping the two orders by negation is legitimate throughout. It preserves every push and pop, with signs changed, and swaps the two possible terminal orientations.

## 3   Contracting a pair of extreme values

Write $M(p)$ for the first time the word is monotone, allowing either direction. A monotone word reverses in one pass. Thus once finiteness is proved,

$$M(p)\leq m_t(p)\leq M(p)+1.\qquad (2)$$

**Lemma 3.**  Suppose $q$ has length at least two and maximum $y$. Add a new maximum $x$ in one of the following ways.

| Position in $q$ | Expanded word |
|---|---|
| $u y v$, $v$ nonempty | $u x y v$ |
| $u y$ | $u y x$ |

At every subsequent time, including time zero, the larger and smaller words are increasing together and decreasing together.

**Proof.**  At time zero the smaller word is a subsequence. In the first case it can be monotone only when decreasing and $u$ is empty. In the second it can be monotone only when increasing. Expansion preserves that orientation.

We verify that one pass preserves the relation in the table. First suppose $u$ is nonempty. Just before $x$ or $y$ enters, the stack consists of letters smaller than both. The prefix popped to admit either is identical. At least the bottom entry remains. For adjacent input $xy$, pushing $y$ now forces $x$ out and leaves exactly the stack obtained with $y$ alone. Since all later inputs are below $y$, that letter pops next. For final input $yx$, both push, and unloading again yields $xy$ followed by the residual stack.

The output is therefore in the first row of the table, with nonempty suffix after $y$. If instead $u$ is empty, the first row applies and the larger input begins $xy$. The bottom $x$ never interferes while processing the smaller entries above $y$. The result is the second row. Induction proves the lemma.

## 4   A decreasing integer bound

Consider a nonmonotone word of length $n\geq3$. We use two ways of passing to a smaller problem.

**First letter internal.**  Use $q=t(p)$. By Lemma 2, $R(q)\geq R(p)+1$. The new word has the same length and its last letter is internal.

**First letter extreme.**  Write $p=a u$ and $t(p)=q a$. Then $q$ is a permutation of $u$. If $a$ is the maximum, $q$ ends at its own maximum $y$. In fact when $y$ is pushed, only $a$ can remain below it. Every later input is smaller than $y$, so $y$ remains until unloading. Negation gives the corresponding assertion for the minimum.

By Lemma 3, the discarded letter affects neither future test for monotonicity. In this case $R(q)\geq R(p)-1$, because removing the last letter loses at most one record. In both cases one original pass is charged, giving $M(p)=1+M(q)$ once the latter time is known.

Define the integer

$$F(p)=2n-R(p).$$

For either reduction $F(q)\leq F(p)-1$. The reduced length stays at least two. Terminal words have $F\geq n\geq2$. Induction on $F$ proves finite termination and

$$M(p)+2\leq F(p)=2n-R(p)\leq 2n-2.\qquad (3)$$

Call a word **tight** when equality holds in the first inequality. For a tight word of length at least three the reduction must lose exactly one unit of $F$, and its successor must again be tight. No monotone word of length at least three is tight.

## 5   Two constraints on the ends

The next observations describe what is forced when two successive reduced words start at extremes. In a pass whose first output is $z$, the input prefix through $z$ was pushed without any earlier pop. Hence it is monotone. Also, if $z$ is the last input, the output suffix beginning at $z$ is monotone, since it comes from final unloading.

**Lemma 4.**  Let $p=a u$ have extreme first letter, $|p|\geq3$, and $t(p)=q a$. Suppose $q$ starts with an extreme.

(i) If $p$ ends with an extreme, $p$ is monotone.

(ii) If $p=t(s)$ where $s$ is nonmonotone and ends with an extreme, $q$ is monotone.

**Proof.**  Assume by symmetry that $a$ is the maximum. As $q$ has length at least two and ends at its maximum, its first letter must be its minimum, say $z$. This is also the minimum of $p$ and the first output of $t(p)$.

In (i) the last input is $z$. The first observation gives monotonicity of the entire input. In (ii) the last input of $s$ cannot be $a$, since $a$ was the first output and $s$ was nonmonotone. Thus the last input of $s$ is $z$. In $p$, the prefix through $z$ is decreasing and the suffix beginning at $z$ is increasing.

Such a word sorts in one pass. Through $z$ the stack becomes increasing from top to bottom, with the maximum at bottom. The remaining input is increasing. The machine merges these two increasing lists by popping the smaller available top, or pushing a smaller next input that will be popped before any larger one. The maximum stays at bottom. Thus $t(p)$ and its prefix $q$ are increasing, as required.

## 6   When only two records remain

**Lemma 5.**  Let $p=a u$ have length at least four and extreme first letter. Write $t(p)=q a$. If $R(q)=2$, then $p$ ends with an extreme.

**Proof.**  Suppose $a$ is the maximum. The last letter of $q$ is its maximum $y$. The minimum $z$ of $q$ is a record. The final two letters are records, so $q$ must end with $zy$. Thus the full output ends in $zya$.

Suppose $z$ is not the last input, and write $p=a U z V$ with $V$ nonempty. The stack just before receiving $z$ is increasing from top to bottom. Its bottom is $a$. Consequently $z$ pushes without causing a pop. The next input forces it out immediately, since the stack has at least two entries at this point and that input exceeds $z$.

All entries in the stack just before $z$ and all of $V$ must therefore follow $z$ in the output. When $U$ is nonempty, its last input has just been pushed, so this accounts for at least three letters. When $U$ is empty, $|V|\geq2$ and the bottom $a$ again gives at least three. This contradicts the suffix $zya$. Negation finishes the other case.

**Example.**  The word $1324$ begins with a minimum. Its image is $3421$ and the reduction is $342$, which has exactly two records. The original last letter is indeed the maximum. The reduced words in this example are

$$1324\ \longrightarrow\ 342\ \longrightarrow\ 423\ \longrightarrow\ 23.$$

The monotone orientation is already increasing after three passes. The maximum first hitting time at length four is four.

## 7   Equality and parity

**Lemma 6.**  Every tight word $p$ of length at least three satisfies the following necessary conditions.

**Even length.**  There are exactly three records, and both the first and the last letters are extreme in $p$.

**Odd length.**  There are at most four records. If the last letter is extreme there are just two records. If there are four records, every predecessor $s$ with $t(s)=p$ and extreme last letter is monotone.

**Proof.**  Induct on $F$. The word is nonmonotone. Its reduced successor $q$ is tight, by §4.

If the first letter is internal, $q$ has the same length, ends with an internal letter, and has one more record. The even case is excluded by induction. In the odd case $R(p)\leq3$. If $p$ ends with an extreme and $R(p)=3$, then $R(q)=4$. The predecessor assertion for $q$ would make $p$ monotone. Hence all required conditions hold.

Now let the first letter $a$ be extreme. We have $t(p)=q a$, $R(p)=R(q)+1$, and $q$ ends with an extreme. For even $n$ the odd successor has length at least three, so $R(q)=2$. Lemma 5 supplies the remaining end condition.

For odd $n$, either $q$ has length two, or it satisfies the even clause by induction. In either case $R(q)\leq3$ and $q$ starts with an extreme. By Lemma 4(i) the last letter of $p$ is internal. If $R(p)=4$, then $q$ has three records and hence length at least three. It is tight and nonmonotone. The predecessor assertion follows from Lemma 4(ii).

For even $n$, equality $M(p)=2n-4$ in (3) would force tightness and two records, contradicting the even clause. Combining (2) and (3) proves the upper bound of (1).

## 8   Attainment in odd lengths

Write $U^*$ for the reverse of $U$. Take $a<b<c<d$ and an increasing nonempty word $U$ with all letters strictly between $b$ and $c$. The following four reductions give the induction step.

$$bUcad\ \longrightarrow\ cU^*adb\ \longrightarrow\ aUdbc$$

$$aUdbc\ \longrightarrow\ dU^*cb\ \longrightarrow\ Ubc$$

In the first pass the increasing prefix through $c$ is pushed. The input $a$ flushes the stack down to $b$, and $d$ pops $a$. In the second pass the decreasing prefix through $a$ is pushed. The input $d$ flushes down to $c$, and $b$ pops $d$.

The third pass starts with the increasing prefix through $d$. The input $b$ flushes down to $a$, then $c$ pushes. The output ends in $cba$ and the final $a$ is contracted. In the fourth pass the decreasing prefix $dU^*$ is pushed. The input $c$ flushes down to $d$ and $b$ pushes. The output is $Ubcd$ and we contract $d$.

None of the four starting words is monotone. The first two start with an internal letter. The third has an ascent and a descent, and so does the fourth because $U$ is nonempty. Lemma 3 preserves both orientations during contraction. Thus the time to monotonicity increases by four when the length increases by two, with the same first monotone orientation.

At length three, $bac$ goes to $acb$ and then $cba$. Induction gives the odd witness $2,3,\ldots,n-1,1,n$. It first becomes decreasing after $2n-4$ passes and reaches the identity one pass later.

## 9   Even lengths and computation

For even $n\geq4$, take $d=n$, $c=n-1$, $a=1$ and let $U$ list the integers from $2$ to $n-2$ in increasing order. Use the input

$$p=dUca.$$

Above the initial maximum, each successive input through $c$ pops its predecessor in $U$. The minimum $a$ then pushes. The output is $Uacd$, so contraction gives $Uac$, the odd witness on $n-1$ letters. The even witness is nonmonotone. Consequently its sorting time is

$$1+(2(n-1)-3)=2n-4.$$

These odd and even families are specializations of the lower-bound constructions in Lemmas 4.6 and 4.7 of the original paper. Our independent verification uses the precise contraction relation, including its restriction when the smaller word ends at the extreme. This completes the proof of Theorem 1.

**Finite check.**  The separate Python program tests candidate stacks by scanning all pairs. It examines every permutation for $3\leq n\leq9$, verifies record persistence and (3), and tests the two extremal families through $n=35$. Some counts are shown below. The last column counts maximizers of $m_t$.

| Length | Maximum time | Maximizers |
|---|---|---|
| 5 | 7 | 2 |
| 6 | 8 | 15 |
| 7 | 11 | 14 |
| 8 | 12 | 199 |
| 9 | 15 | 132 |

The example at length six has the full orbit

$$623451\to234156\to431652\to136524\to653421$$

$$\to312456\to126543\to654321\to123456.$$

## 10   Formal statement and literature

The Lean development represents a word as a list of integers. `Admissible` rules out the simultaneous occurrence of increasing and decreasing pairs by the list subsequence relation. `Machine` has the three rules of the paper's algorithm. `machine_iff` proves that the graph of this relation on distinct inputs is exactly the computed pass. `StackRule` quantifies over any function with this behavior.

The identity list is $1,\ldots,n$. The definition `Sn` requires exactly a permutation of this list. `FirstHit` uses function iteration and rules out all smaller natural times, including zero when the first hit is positive. `total_bound` proves existence and the bound for every input. `attained` supplies equality. The theorem `MonoStack.journal` asserts that the set of first hitting times has the greatest element in (1) for every function satisfying the stack rule. Its instance for the defined map is `conjecture_4_1`.

The intermediate time in `upper_mono` is for either monotone orientation. The formal proof makes the transition to the identity separately. All 15 proof modules were checked with warnings fatal, followed by kernel replay and an audit of axiom dependencies of 181 theorems. The finite checks have no role in the proof.

### Sources and scope of the search

J. Mi, J. Xu and J. Yang, [Partially Restricted Stacks as Functions](https://doi.org/10.54550/ECA2025V5S3R22), Enumerative Combinatorics and Applications 5:3 (2025), S2R22. See pp. 1–3 for the rule, [p. 4](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A22.pdf#page=4) for Theorem 4.2 and Conjecture 4.1, and p. 5 for the two lower bounds.

The [Trureturing entry for this paper](https://the-omega-institute.github.io/trureturing-mdbook/Library/Words/mixuyang2025partialstacks.html) concerns Conjecture 5.2 about the composite map $s\circ t$. That separate statement is outside our theorem.

Searches through 19 December 2026 by title, DOI, authors, forbidden patterns and maximal sorting time, with citation checks in Crossref and [OpenAlex](https://openalex.org/W6969488267), located no earlier solution of Conjecture 4.1. Index coverage is incomplete and priority is uncertain.
