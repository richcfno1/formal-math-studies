# Extremal pattern avoidance on every finite alphabet

> Technical note for the Lean formalization. The main statement is [`Patterns.journal`](../lean/Patterns.lean). This study has not undergone journal peer review.

**Result.** We construct infinitely many patterns of avoidability index three that admit extremal avoiding words on every finite nonempty alphabet. For each pattern, the nonchalant algorithm starting at the least letter visits precisely the nonempty prefixes of one such word and stops. This disproves Conjectures 15 and 16 of Grytczuk, Kordulewski and Pawlik. We give exact terminal lengths under two conventions for occurrences and verify the results in Lean 4.

## 1   Patterns and the two conjectures

A pattern is a nonempty finite string of variables. An occurrence in a word is a contiguous factor obtained by substituting one nonempty word for each variable, consistently at every appearance. Under the **strict** convention in [1, p. 11], distinct variables must receive distinct words. We also use the **unrestricted** convention, which permits equal images of distinct variables as in [4, Definition 1.1].

A word avoids a pattern if it contains no occurrence. The avoidability index $\mu(P)$ is the least alphabet size permitting arbitrarily long words avoiding $P$, when such a size exists. A word over a fixed alphabet is extremal for $P$ if it avoids $P$ and every single-letter insertion creates an occurrence, including at either end.

Conjecture 15 of [1] rules out extremal words for an avoidable pattern on $\mu(P)+1$ letters. Conjecture 16 predicts an infinite, convergent nonchalant sequence for every alphabet size at least $\mu(P)$. The sequence starts with the least letter and always uses the rightmost insertion preserving avoidance, breaking ties by the least possible letter.

For any $q\geq1$ take the pattern

$$ P_q=XYYZ_1Z_2\cdots Z_qX, \qquad (1) $$

where the $q+2$ variables are pairwise distinct. The outer copies of $X$ constrain occurrences in a sorted word. The central square $YY$ permits a simple source of arbitrarily long avoiding words.

## 2   Exact terminal lengths

Let $a_0<a_1<\cdots<a_{n-1}$ be the letters of the alphabet. Under the strict and unrestricted conventions, respectively, put

$$ L_{\mathrm{s}}(q)=\frac{(q+2)(q+3)}{2}+2,\qquad L_{\mathrm{u}}(q)=q+3. \qquad (2) $$

Write $L=L(q)$ for the value in force. Define

$$ W_{q,n}=a_0^L a_1^L\cdots a_{n-1}^L. \qquad (3) $$

**Theorem.** Under either convention, $\mu(P_q)=3$ for every $q\geq1$. For every $n\geq1$, the word in (3) is extremal for $P_q$. Starting with $a_0$, the nonchalant algorithm reaches this word after exactly $nL-1$ insertions and then stops.

For example, under the journal convention the pattern $XYYZX$ has an extremal word $0^8 1^8 2^8 3^8$ on four letters. On three letters the greedy run ends at $0^8 1^8 2^8$. These two cases suffice to refute the conjectures.

**Lemma 1.** The shortest unary realization of $P_q$ has length $L+1$.

**Proof.** Under strict substitution the lengths of the images must be distinct positive integers, since the alphabet has one letter. Their sum is at least $1+\cdots+(q+2)$. The extra copies of $X$ and $Y$ add at least three. This bound is attained by giving $X,Y$ lengths 1 and 2 and giving $Z_i$ length $i+2$. For unrestricted substitution take all lengths equal to one. The total is then $q+4$, the length of the pattern itself.

**Corollary.** The word $W_{q,n}$ avoids $P_q$. Indeed, in any sorted occurrence the two copies of the nonempty word assigned to $X$ force that word to be constant. Its last letter cannot exceed its first letter at the next copy. Everything in between is then the same letter. No run of (3) is long enough by Lemma 1.

## 3   The avoidability index

Every realization of (1) contains a nonempty square. Thus arbitrarily long ternary squarefree words witness $\mu(P_q)\leq3$. For completeness, the Lean proof constructs them using Leech’s cyclic substitution [2] with first image `0121021201210`. The other two images are obtained by adding one and two modulo three.

We prove the reverse inequality over any alphabet with at most two letters. Set

$$ B=L+1,\qquad D=\sum_{i=1}^{q}(i+2). \qquad (4) $$

Suppose a word of length at least $2B+D+3$ avoids $P_q$. Every length-$B$ window must contain two different letters by Lemma 1. The first such window therefore contains an adjacent change $ab$. There are at least three letters after this pair. Within the five letters beginning with that pair, we find a factor of the form $xYY$ with $x$ a letter, $1\leq |Y|\leq2$ and $Y\ne x$.

To see this, a third letter $b$ gives $abb$. Otherwise the prefix is $aba$. If the fourth letter is $a$, use $baa$. In the case $abab$, a fifth letter $b$ gives $abb$ again. The only remaining case is $ababa=a(ba)(ba)$.

At least $D+B$ letters remain after the selected factor. Skip $D$ letters. The next $B$ letters contain $x$ because both alphabet symbols must occur there. The word between $xYY$ and this later $x$ has length at least $D$. Split it into $q$ pieces. Take the first $q-1$ lengths to be $3,4,\ldots,q+1$ and put all remaining letters into the last piece, of length at least $q+2$. When $q=1$ the whole intervening word is one piece.

These pieces are pairwise distinct by length and each is longer than either $x$ or $Y$. Using them as the successive $Z_i$ produces even a strict occurrence. This contradiction proves the lower bound for both conventions. Together with the ternary construction it gives $\mu(P_q)=3$.

## 4   Three ways an insertion creates the pattern

Let $\delta$ be 2 under strict substitution and 1 under unrestricted substitution. Let $d_i=i+2$ in the strict case and $d_i=1$ otherwise. Define

$$ C=1+2\delta+\sum_{i=1}^{q-1}d_i,\qquad L=C+d_q. \qquad (5) $$

In particular $L-1\geq C$. We use three factors that each force an occurrence of $P_q$.

**I. A long run.** A factor $a^{L+1}$ suffices by Lemma 1.

**II. A later return.** Consider a factor $a^C U a$ where $U$ contains at least one letter different from $a$. Take $X=a$, $Y=a^\delta$ and $Z_i=a^{d_i}$ for $i<q$. Assign $U$ to $Z_q$. The first $C$ letters are used exactly. In the strict case all the unary images have different lengths, and $U$ cannot equal any of them.

**III. An early insertion.** Suppose $a\ne b$ and $V$ contains no $a$. Consider the factor

$$ a\, b\, b\, V\, a^L. \qquad (6) $$

Take $X=a$, $Y=b$ and $Z_1=Vaa$. For $2\leq i\leq q$ take $Z_i=a^{d_{i-1}}$. End with the last copy of $X$. The number of letters taken from the final run is

$$ 2+\sum_{i=1}^{q-1} d_i+1\leq L. $$

In the strict case $Z_1$ differs from both single letters by length. If $V$ is empty, $Z_1$ has length two and all later $Z_i$ have length at least three. If $V$ is nonempty, $Z_1$ contains a letter different from $a$, whereas all later images are unary in $a$. Thus the required distinctness holds in every case.

The separate use of II and III accounts for the asymmetry of the pattern. The square immediately follows the first copy of $X$, so reversing the word would change the problem.

## 5   Extremality at every gap

Insert a letter $a$ anywhere in (3). There is exactly one full run $a^L$ of that letter in the original word.

If the insertion is inside this run or at one of its endpoints, case I applies. If it is strictly to the right of the run, take its first $C$ copies of $a$. The part between these and the new $a$ includes a different letter. Case II applies.

It remains to consider an insertion strictly to the left of the run. Let $b$ be the old letter immediately after the gap, so $b\ne a$. If at least two copies of $b$ remain in that run, the new word contains (6) with $V$ free of $a$. Apply III. Otherwise exactly one copy of $b$ remains. The new word then contains $b^{L-1}ab$. Its suffix $b^C ab$ is an instance of II with $a,b$ interchanged. These cases include the two exterior gaps. This proves extremality.

## 6   The exact greedy run

Consider any proper nonempty prefix of (3). Appending the next letter $a$ succeeds because the result remains a prefix. The gap at the end is therefore the rightmost possible one. Every letter $b<a$ has already had its full run.

If this prefix ends in $b^L$, appending $b$ produces a forbidden long run. Otherwise at least one different letter appears between the run and the appended $b$, so II forbids that choice. It follows that the greedy rule must append exactly $a$.

Starting with $a_0$, induction gives all nonempty prefixes in order of length. Since (3) is extremal, the run ends there. This completes the theorem.

| Convention | $q=1$, $n=3$ | $q=1$, $n=4$ |
|---|---|---|
| Strict | 23 steps | 31 steps |
| Unrestricted | 11 steps | 15 steps |

The table counts insertions after the initial single letter. Adding one gives the length of the final word in each case.

## 7   Formalization and scope

In Lean the pattern is a list of natural numbers and a substitution maps variable names to lists of letters. The predicate `Admits` checks nonemptiness on the variables that actually appear. With its Boolean parameter set to true, it also requires injectivity on that set. The lemma `contains_pat` proves that the resulting occurrence predicate for (1) agrees with the factorization used in the proofs.

The theorem `Patterns.obstruction_family` combines the exact index, extremality, terminal length and number of steps. The parameter $t$ in that theorem means $q-1$. The definition of a step compares all decompositions into a left and a right factor. It maximizes the left length before comparing letters. The proof of uniqueness excludes every infinite run, so the convergence clause in Conjecture 16 cannot restore the statement.

The development uses Lean 4.37.1 and its standard library. The independent script [`check.py`](../scripts/check.py) enumerates possible occurrences by the lengths of their images for $1\leq q\leq3$ and $1\leq n\leq4$. It checks all greedy choices and all final insertions under both conventions. The general proof has no bounds on $q$ or $n$ beyond positivity.

The earlier Conjecture 13 of [3] asks about finiteness of the set of extremal words for some alphabet size depending on the pattern. Our construction gives at least one word for each size. It leaves that separate finiteness question open here. The patterns enumerated in [4] have another form and are unavoidable.

### References

[1] J. Grytczuk, H. Kordulewski and B. Pawlik. [Squarefree Extensions of Words](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf). J. Integer Seq. 24 (2021), 21.8.7. [Pattern convention](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=11) and [Conjectures 15 and 16](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=12).

[2] J. Leech. [A problem on strings of beads](https://doi.org/10.2307/3610126). Math. Gaz. 41 (1957), no. 338.

[3] J. Grytczuk, H. Kordulewski and A. Niewiadomski. [Extremal Square-free Words](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p48/pdf/#page=8). Electron. J. Combin. 27 (2020), P1.48, Conjecture 13.

[4] N. Ter-Saakov and E. Zhang. [Extremal Pattern-Avoiding Words](https://arxiv.org/abs/2009.10186). Preprint, arXiv:2009.10186 (2020).
