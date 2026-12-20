# The logarithmic gap in tangram avoidance

> Technical note for the Lean formalization. The main statement is [`Tangrams.problem1_false`](../lean/Tangrams.lean). This study has not undergone journal peer review.

**Result.** A tangram is a nonempty word in which each letter occurs an even number of times. Its cut number is the smallest number of cuts that allow the pieces to be rearranged into two equal words. Let $t(k)$ be the minimum alphabet size permitting arbitrarily long words with no factor of cut number at most $k$. We answer Problem 1 of Dębski et al. [1] in the negative. For every real $C$ and every sufficiently large $k$, each admissible alphabet has more than $\log_2 k+C$ letters. The proof pairs blocks before splitting the leftovers into individual letters.

## 1   The size of the gap

All logarithms here have base two. For positive integers $k$ put $m=\lfloor\log k\rfloor$ and, when $m>0$, put $h=\lfloor\log m\rfloor$. Call an alphabet size admissible at $k$ if it supports the arbitrarily long words specified above.

**Theorem 1.** If $k\geq 2^{256}$ and $q$ is admissible at $k$, then

$$q\geq m+h-\lfloor\log(h+2)\rfloor-2. \qquad (1)$$

In particular the difference $t(k)-\log k$ tends to positive infinity. We give a direct bound for each prescribed gap and verify both claims in Lean 4. The proofs apply to every admissible size and require no input about the existence of a minimum.

Problem 1 of [1, §5] asks whether one constant bounds the gap from above for all positive $k$. For the small parameter $k=4$, Ochem and Pierron [2] proved $t(4)=4$. Our proof concerns the growth of the gap as $k$ increases.

We also prove an interleaving lemma. Applied to two published existence theorems in [1], it gives $t(k)\leq\log k+\log\log k+O(1)$. Thus the second term has coefficient one. The use of those external theorems is confined to the upper estimate.

## 2   Finding a short tangram

A factor $u$ of $w$ satisfies $w=xuy$, allowing either surrounding word to be empty. A cut divides a word at a gap between consecutive letters. A successful cutting has nonempty pieces $p_1,\ldots,p_j$ in their original order. Some permutation of the pieces is a list $L$ followed by a list $R$, both nonempty, whose concatenations are identical. No piece may be reversed. The two lists need not have the same length.

Write $\mu(u)$ for the least number $j-1$ of cuts, with value infinity if there is no successful cutting. Equal concatenations imply even letter multiplicities. Conversely, a nonempty word with even letter multiplicities can be cut into letters and rearranged into two identical lists.

**Lemma 2.** Each word on $q$ letters of length at least $2^q$ has a tangram factor of length at most $2^q$.

**Proof.** Record, after each of the first $2^q$ steps, the parity of the number of occurrences of each letter. Include the initial vector of zeros. There are $2^q+1$ vectors and only $2^q$ possible values. Equal vectors at steps $i<j$ yield the factor strictly after step $i$ up to and including step $j$. For each letter the difference of its two counts is even. This is the parity argument of [1, Proposition 1]. $\square$

## 3   Spending fewer cuts

The letter-by-letter construction gives $\mu(u)\leq |u|-1$. At the scale of Lemma 2 we can save a factor that grows with the alphabet size. We will leave most full blocks uncut.

**Lemma 3.** For each tangram $u$ of length at most $n$ on $q$ letters, and each positive integer $b$, a successful cutting exists with at most

$$B(q,n,b)=\lfloor n/b\rfloor+(q^b+1)b \qquad (2)$$

pieces. Consequently $\mu(u)+1\leq B(q,n,b)$.

## 3.1   Pairing and recutting

**Proof of Lemma 3.** Divide $u$ from the left into full blocks of length $b$ and a final segment of length less than $b$. For each block type, make as many disjoint pairs of identical occurrences as possible. At most one occurrence of each type remains unpaired. There are at most $q^b$ such occurrences.

Keep each member of a pair as one piece. Cut the unpaired blocks and the final segment into letters. An empty final segment contributes no piece. Every pair removed an even number of occurrences of each letter from consideration. The letters exposed by the remaining cuts can therefore be paired by value.

List one piece from each pair in any order, then list its mates in the same order. This permutation makes two identical words. All pieces were obtained by cuts in the original word. In particular an occurrence left over from an odd multiplicity may be recut even though identical occurrences remain whole.

The whole pieces number at most $\lfloor n/b\rfloor$. At most $bq^b+b-1$ single letters were obtained by recutting. Their sum is bounded by (2). $\square$

**Example.** Take $u=\mathrm{ababcabcbcac}$ and $b=2$. Its blocks are $\mathrm{ab},\mathrm{ab},\mathrm{ca},\mathrm{bc},\mathrm{bc},\mathrm{ac}$. The two types that occur once have opposite letter order. Recutting their occurrences gives

$$\mathrm{ab}\mid\mathrm{ab}\mid\mathrm{c}\mid\mathrm{a}\mid\mathrm{bc}\mid\mathrm{bc}\mid\mathrm{a}\mid\mathrm{c}.$$

Each copy can be assembled as $\mathrm{ab}\mid\mathrm{bc}\mid\mathrm{c}\mid\mathrm{a}$. The method supplies a valid cutting without having to find the minimum.

**Corollary 4.** If $B(q,2^q,b)\leq k+1$ for some $b\geq1$, then $q$ is inadmissible at $k$. Indeed every word of length at least $2^q$ has a forbidden factor by Lemmas 2 and 3.

## 4   A bound on each dyadic interval

**Lemma 5.** Suppose $2^m\leq k$, $m<2^{h+1}$ and $r$ is a nonnegative integer satisfying

$$(h+2)2^{r+2}\leq m. \qquad (3)$$

Every size $q$ admissible at $k$ satisfies $q>m+r$.

**Proof.** Suppose $q\leq m+r$. Set $s=h+2$ and $b=2^{r+1}$. Since $r+3\leq sb$ and $2sb\leq m$, we have $q\leq2m<2^s$. In (2) the first term is at most $2^{m-1}$. The second term satisfies

$$(q^b+1)b\leq 2^{sb+1}2^{r+1}\leq 2^{m-1}.$$

The last inequality uses $sb+r+3\leq m$. The budget is at most $2^m\leq k$, contradicting Corollary 4. $\square$

**Proof of Theorem 1.** Put $u=\lfloor\log(h+2)\rfloor$. If $h\geq u+3$ choose $r=h-u-3$. Then

$$(h+2)2^{r+2}<2^{u+1}2^{h-u-1}=2^h\leq m.$$

Lemma 5 now yields (1). In the alternative case $h<u+3$, use $r=0$. Indeed $4(h+2)\leq2^h$ for $h\geq8$, first by direct comparison at eight and then by induction. Thus $q>m$, which suffices. $\square$

For example, throughout $2^{256}\leq k<2^{257}$ we have $m=256$, $h=8$ and $u=3$. With $r=2$, $b=8$ the budget rules out $q\leq258$. Thus (1) gives $q\geq259$ on that entire interval.

**Explicit divergence.** For each integer $r\geq0$, the inequality $(h+2)2^{r+2}\leq2^h$ holds for $h\geq2r+8$. At the initial value it reduces to $2r+10\leq2^{r+6}$, and the right side doubles at each subsequent step in $h$. Given $C$, take any natural $r>C$. For every $k\geq2^{2^{2r+8}}$, Lemma 5 gives $q\geq m+r+1>\log k+C$.

## 5   Combining two length ranges

For context we compare (1) with an upper bound. This section is independent of the disproof.

**Lemma 6.** Fix $k$ and $s$. Suppose arbitrarily long words on $a$ letters have the property that all factors of cut number at most $k$ have length less than $s$. Suppose also that arbitrarily long words on $b$ letters have the property that all such factors have length at least $s$. Then $a+b$ is admissible at $k$.

**Proof.** Choose words of equal length by taking prefixes, rename the alphabets disjointly and alternate the two sequences of letters. Consider a forbidden factor in the result. Its length is positive and even because it can be rearranged into two equal words. Hence its two projections onto the source alphabets are nonempty contiguous factors of equal length.

Each projection inherits the cutting. Project each piece, discard those that become empty and use the same permutation of the surviving pieces. Projection commutes with concatenation, so the two resulting words are equal. Both contain letters because the entire projection is nonempty. The number of cuts has not increased. The common projected length is therefore both less than $s$ and at least $s$, a contradiction. $\square$

**Corollary 7.** For $k\geq3$ take $s=\lceil k\log k\rceil$ and $b=\lceil\log s\rceil$. Lemma 4 of [1] supplies the first hypothesis with $a=1024$. By Lemma 5 of [1] the second alphabet admits arbitrarily long words with no tangram shorter than $2^b\geq s$. Thus

$$t(k)\leq1024+\lceil\log\lceil k\log k\rceil\rceil.$$

Dividing this estimate and (1), after subtracting $\log k$, by $\log\log k$ gives

$$\lim_{k\to\infty}\frac{t(k)-\log k}{\log\log k}=1.$$

These bounds leave a discrepancy of order at most $\log\log\log k$.

## 6   Formal statement and scope

In [`Cuts.lean`](../lean/Cuts.lean) a word on $q$ letters is a list over `Fin q`. The relation `HasCuts` requires the ordered concatenation, nonempty pieces, at most $k+1$ pieces, a permutation and two nonempty groups with equal concatenations. `Free` quantifies over all decompositions $w=xuy$. The relation `Threshold k q` records admissibility and minimality. The real logarithm is the ratio of natural logarithms.

| Lean declaration | Mathematical content |
| --- | --- |
| `even_factor` | Lemma 2 |
| `short_cuts` | Lemma 3 |
| `obstruction` | Corollary 4 |
| `gap_test` | Lemma 5 |
| `three_logs` | Theorem 1 |
| `divergence` | Eventual lower bound for all sizes |
| `interleave` | Lemma 6 |

The declaration `Tangrams.problem1_false` proves the negation of the published proposition. The stronger `no_eventual_upper` allows an arbitrary finite exceptional set and any admissible size. The formal proof has no dependence on Section 5. Corollary 7 and the displayed limit are ordinary mathematical consequences using [1]. The formalization of Section 5 ends at Lemma 6.

Independent tests reconstruct 34,302 successful cuttings, including every input of length $2^q$ on $q=1,2,3$ letters at five widths.

### References

[1] M. Dębski, J. Grytczuk, B. Pawlik, J. Przybyło and M. Śleszyńska-Nowak. [Words Avoiding Tangrams](https://doi.org/10.1007/s00026-024-00736-9). Annals of Combinatorics 29 (2025), 905–920. See §1, §3 and §5, Problem 1.

[2] P. Ochem and T. Pierron. [4-tangrams are 4-avoidable](https://doi.org/10.46298/dmtcs.15310). Discrete Mathematics & Theoretical Computer Science 27(3) (2025).
