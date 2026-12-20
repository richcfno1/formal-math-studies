# The shortest overlap-free binary words with a prescribed number of periods

**Overview.** Gabric, Rampersad and Shallit constructed short binary words with many periods and no overlaps. We prove their conjecture that the construction is optimal for every prescribed number $p\geq 3$ of nontrivial periods. The minimum length is $(34\cdot 4^{p-3}+2)/3$. Even if we allow the entire word to be an overlap and ask only for at least $p$ periods, the shortest words are exactly the proposed word and its complement. The proof tracks two letters at each end through a desubstitution. A table of eighteen transitions gives both the sharp bound and the equality cases. The proofs have been checked in Lean 4.

## 1   The extremal problem

Write $P(w)$ for the number of integers $d$ with $0<d<n=|w|$ such that $w_i=w_{i+d}$ for $0\leq i<n-d$. Equivalently, we count nonempty proper borders, prefixes that are also suffixes. Their lengths are $n-d$. A binary word is overlap-free if it contains no factor $axaxa$, where $a$ is one letter and $x$ can be empty.

Let $\mu(0)=01$ and $\mu(1)=10$. Form $\gamma(w)$ by deleting the first and last letters of $\mu^2(w)$. The words of [1, §6] are

$$A_3=001001100100,\qquad A_{p+1}=\gamma(A_p). \qquad (1)$$

The authors obtained an upper bound on the minimum length by this construction and conjectured its optimality [1, Remark 22 in the author copy]. The sequence starts with lengths $12,46,182,726$. We give a lower bound with the matching constant and determine all minimizers.

**Theorem 1.** Let $p\geq 3$. If a binary word $w$ has only overlap-free proper factors and $P(w)\geq p$, then

$$|w|\ \geq\ L_p=\frac{34\cdot 4^{p-3}+2}{3}=\frac{17}{6}4^{p-2}+\frac{2}{3}. \qquad (2)$$

Equality holds precisely for $A_p$ and its bitwise complement. Both are overlap-free and both have exactly $p$ nontrivial periods.

## 2   A stronger bound using the ends

Call a word admissible if all its proper factors are overlap-free. This slightly larger class makes it possible to pass to shorter words. For instance, $01010$ has an overlap spanning the whole word. Expanding it by $\mu$ and removing one letter at each end gives $11001100$, a square with no overlap. A reverse step could therefore lose overlap-freeness.

For a word of length at least two let $e$ record whether the two end letters agree. Let $r$ count the ends at which the outermost pair consists of equal letters. Thus $r$ is the sum of the indicators of $w_0=w_1$ and $w_{n-2}=w_{n-1}$. We use the following five states, with weight $z$ and offset $c$.

| State | Ends | $r$ | $(z,c)$ |
|---|---|---|---|
| A | same | $1,2$ | $(1,64)$ |
| B | same | $0$ | $(1,192)$ |
| C | different | $0$ | $(2,128)$ |
| D | different | $1$ | $(4,112)$ |
| E | different | $2$ | $(8,192)$ |

**Proposition 2.** For every admissible word $w$ of length $n\geq 6$ in state $(z,c)$,

$$17\cdot 4^{P(w)}z+c\ \leq\ 96n. \qquad (3)$$

The least weight is $1$ and the least offset is $64$. They occur together only in state A. Dropping the extra terms gives (2), since $17\cdot 4^p+64=96L_p$. The restriction $n\geq 6$ poses no problem. At smaller lengths an admissible word has at most two periods, as checked in §6.

Why keep these particular data? Passing from a shorter word $v$ to a trimmed $\mu(v)$ roughly doubles the length, while even a single new period multiplies $4^{P}$ by four. Such a gain must be paid for by a change of state. The weight bounds this multiplicative effect. The offset compensates for the letters removed at the ends. Section 5 gives a way to derive the table from local constraints.

## 3   Recognizing the blocks

Suppose $w$ is admissible, $n\geq 12$, and some border has length at least six. Call $i$ a double if $w_i=w_{i+1}$. Every five consecutive letters contain a double, since a binary alternating word of length five is an overlap.

**Lemma 3.** All doubles start at indices of one parity.

**Proof.** Consecutive doubles are at distance at most four by the five-letter observation. Distance one would give a triple. At distance three the five letters must be $00100$ or its complement, since triples are forbidden. If these letters are internal, the two flanking letters are forced, giving $1001001$ or its complement, a proper overlap.

If the five letters form a prefix, copy them to the start of the suffix matching the long border. There is now a letter on the left because the border is proper, and on the right because the border has length at least six. A suffix is handled by copying to the matching prefix. This rules out distance three also at the ends. Thus every successive gap is even.

**Lemma 4.** There are a word $v$ of length $m$ and $a,b\in\{0,1\}$ such that $w$ is obtained from $\mu(v)$ by deleting $a$ letters at the left and $b$ at the right. We have

$$n+a+b=2m,\qquad w_i=\mu(v)_{i+a}\quad(0\leq i<n). \qquad (4)$$

Moreover, $v$ is admissible.

**Proof.** Choose $a$ so that all doubles start at odd indices after adding $a$ to their positions. Choose $b$ to make the padded length even. For each padding letter use the complement of its neighbor. Every pair beginning at an even index is now $01$ or $10$, which gives (4).

A proper overlap of period $d>0$ in $v$ expands to a factor of length $4d+2$ and period $2d$. At least two letters of the expansion lie outside that factor on one side, so trimming can remove at most one of its letters. A factor of length $4d+1$ and period $2d$ survives and is proper in $w$. This contradicts admissibility.

## 4   The exact change in the period count

Use (4) under the hypotheses of §3. An even shift preserves the parity of a position. Consequently, for $2d<n$,

$$2d\text{ is a period of } w\quad\Longleftrightarrow\quad d\text{ is a period of } v. \qquad (5)$$

Indeed, at positions $i$ and $i+2d$ in $w$, the comparison is between the letters of $v$ at $j=\lfloor(i+a)/2\rfloor$ and $j+d$, either both complemented or both unchanged. Conversely, any comparison in $v$ can be made in $w$ at $i=\max(0,2j-a)$. This still lies in range when $j+d=m-1$ and $b=1$.

Only $d=m-1$ can be lost to the cutoff $2d<n$, and only for $a=b=1$. Such a period exists exactly when the end letters of $v$ agree. Write $F=1$ in that event with both trims, and $F=0$ otherwise.

An odd period of $w$ cannot have a corresponding border of length at least five. The first five letters contain a double and copying it by an odd shift would contradict Lemma 3. All odd periods can therefore be read from two short pieces of $w$. Write $G$ for the number of $j$ satisfying

$$1\leq j\leq 4,\qquad j+a+b\ \text{odd},\qquad w[0:j]=w[n-j:n]. \qquad (6)$$

Here $w[i:j]$ includes $i$ and excludes $j$. The parity test is equivalent to $n-j$ odd by (4). We have proved the exact identity

$$P(w)=P(v)+\delta,\qquad \delta=G-F. \qquad (7)$$

For example, consider an input $v$ beginning in $011$ and ending in $001$. Its state is C. With $a=b=1$ the retained word begins in $1101$ and ends in $1011$. Length one passes (6) and length three fails. There is no loss, so $\delta=1$ and the output state is A. This is one of the transitions that produce equality.

## 5   The local calculation

Let $(z,c)$ and $(y,h)$ be the states of $v$ and $w$ respectively. Put

$$t=a+b,\qquad u=\log_2(y/z)+2\delta,\qquad s=2c-h-96t. \qquad (8)$$

To reproduce the table, let $U,V$ independently range over the six nonconstant binary triples. For each $a,b$, take $v=UV$ and trim $\mu(v)$ as in (4). Compute $\delta$ by (6) and (7) using the end letters for $F$. This works for any actual $m\geq 6$ because at least five letters of each expanded triple survive at its own end. No realizability assumption on $UV$ is needed. The final column counts the choices.

| Step | $t$ | $\delta$ | $u$ | $s$ | Count |
|---|---|---|---|---|---|
| $\mathrm{A}\to\mathrm{C}$ | 0 | 0 | 1 | 0 | 10 |
| $\mathrm{A}\to\mathrm{A}$ | 1 | 0 | 0 | $-32$ | 8 |
| $\mathrm{A}\to\mathrm{B}$ | 1 | 0 | 0 | $-160$ | 12 |
| $\mathrm{A}\to\mathrm{C}$ | 2 | $-1$ | $-1$ | $-192$ | 2 |
| $\mathrm{A}\to\mathrm{D}$ | 2 | $-1$ | 0 | $-176$ | 8 |
| $\mathrm{B}\to\mathrm{C}$ | 0 | 0 | 1 | 256 | 8 |
| $\mathrm{B}\to\mathrm{A}$ | 1 | 0 | 0 | 224 | 16 |
| $\mathrm{B}\to\mathrm{E}$ | 2 | $-1$ | 1 | 0 | 8 |
| $\mathrm{C}\to\mathrm{B}$ | 0 | 1 | 1 | 64 | 8 |
| $\mathrm{C}\to\mathrm{D}$ | 1 | 0 | 1 | 48 | 16 |
| $\mathrm{C}\to\mathrm{A}$ | 2 | 1 | 1 | 0 | 8 |
| $\mathrm{D}\to\mathrm{B}$ | 0 | 1 | 0 | 32 | 8 |
| $\mathrm{D}\to\mathrm{D}$ | 1 | 0 | 0 | 16 | 8 |
| $\mathrm{D}\to\mathrm{C}$ | 1 | 1 | 1 | 0 | 8 |
| $\mathrm{D}\to\mathrm{A}$ | 2 | 1 | 0 | $-32$ | 8 |
| $\mathrm{E}\to\mathrm{B}$ | 0 | 2 | 1 | 192 | 2 |
| $\mathrm{E}\to\mathrm{C}$ | 1 | 1 | 0 | 160 | 4 |
| $\mathrm{E}\to\mathrm{B}$ | 2 | 2 | 1 | 0 | 2 |

In particular, $u\leq 1$, and $u=1$ forces $s\geq 0$. To find the weights, start all 36 input pairs with exponent $e=\log_2 z=0$. For each transition from $q$ to $r$, raise $e_q$ to at least $e_r+2\delta-1$. Two simultaneous updates suffice. For edges with $u=1$, start all offsets at $64$ and raise $c_q$ to at least $\lceil(c_r+96t)/2\rceil$. Eight updates yield §2. These searches are dispensable once the two tables are given.

## 6   Proof of the weighted inequality

We spell out two finite checks. Both use direct comparisons of letters. For an index $i$ and shift $d>0$ with $i+2d<n$, there is an overlap exactly when

$$w_{i+j}=w_{i+d+j}\quad\text{for all }0\leq j\leq d. \qquad (9)$$

For each binary word of length less than twelve, discard it if (9) holds for a proper factor. Count the nonempty proper borders of each remaining word. Lengths below six have at most two. The other results are as follows, where $M$ is the largest left side in (3).

| $n$ | Admissible | Max. $P$ | $M$ |
|---|---|---|---|
| 6 | 20 | 2 | 464 |
| 7 | 30 | 2 | 464 |
| 8 | 30 | 2 | 736 |
| 9 | 40 | 2 | 464 |
| 10 | 44 | 2 | 736 |
| 11 | 48 | 2 | 672 |

Next take the fourteen overlap-free words of length five, using (9) with all factors. For each ordered pair $U,V$ compute $j$ as the number of $k=1,\ldots,5$ for which the prefix of $U$ of length $k$ equals the suffix of $V$ of that length. With $(z,c)$ from $UV$, the maximum of $17\cdot 4^j z+c$ over the 196 pairs is $1152=96\cdot 12$. This proves (3) for $n\geq12$ when there is no border of length at least six, strictly for $n>12$.

**Induction.** Otherwise use §§3–5. We have $6\leq m<n$. Write $X=17\cdot 4^{P(v)}z$ and $Y=17\cdot 4^{P(w)}y$. Then $Y=2^u X$, and by induction $X+c\leq 96m$. If $u\leq 0$ then

$$Y+h\leq 96m+192\leq 48n+288<96n.$$

If $u=1$ then $Y+h=2(X+c)-96t-s\leq 96n$. Equality requires both $X+c=96m$ and $s=0$. This proves Proposition 2.

## 7   Attainment and rigidity

We first verify the construction independently of the upper bound in [1]. The seed has the three periods $7,10,11$ and passes (9) with no overlaps. The morphism $\mu$ preserves overlap-freeness. Indeed, an overlap of even period $2d$ starting at $i$ in $\mu(v)$ gives one of period $d$ starting at $\lfloor i/2\rfloor$ in $v$ by sampling alternate positions. For odd period $d$, each adjacent pair in the first $d+1$ letters coincides with the pair $d$ positions later. One of those pairs starts at an even position, so its two letters differ. Those $d+1$ letters alternate, which contradicts equality at distance $d$.

Thus every $A_p$ is overlap-free. If the input has the same letter at both ends, $\mu^2$ has that letter at both ends and trimming exposes its complement at both ends. Equation (5), which only needs (4), applies twice and carries each period $d$ to $4d$. The matching end letters supply a further period $4|A_p|-3$, which is odd. Therefore $P(A_p)\geq p$. Its length is $L_p$ by $L_3=12$ and $L_{p+1}=4L_p-2$. The lower bound for $p+1$ excludes any extra period.

**Equality in (2).** It forces $P(w)=p$, state A and equality in (3). At $p=3$ the test (9) on all 4096 strings of length twelve leaves 60 admissible words, precisely the seed and its complement among them having three periods.

Let $p>3$. The case with only short borders in §6 is strict, so (4) applies. We need $u=1$ and $s=0$. The only such entry into A in §5 is from C with both ends trimmed. Hence $m=(L_p+2)/2=2L_{p-1}$ and the shorter word is tight in (3).

Apply the same argument once more, since $m>12$. The length $m$ is even, so now $t$ is even. Among tight entries into C this leaves only the untrimmed step from A. Thus $w=\gamma(v')$ for a tight admissible $v'$ of length $L_{p-1}$ in state A. Substitution into (3) at equality gives $P(v')=p-1$. Induction applies, and $\gamma$ commutes with complementation. Both possible words indeed attain the bound. This completes the proof of Theorem 1.

## 8   Scope and verification

The distinction between an overlap and a proper overlap matters at small lengths. An admissible word with two periods can have length three, as $000$ illustrates. The minimum is five for overlap-free words with two periods [1]. The two extremal problems agree for all $p\geq3$ by Theorem 1.

The period equal to the word length is excluded throughout. In the convention that counts it, put $k=p+1$. Thus the conjectural formula recorded for [3] is $(17/6)4^{k-3}+2/3$ for $k\geq4$. For instance $A_4$ has length 46 with nontrivial periods $28,40,44,45$, corresponding to the fifth entry.

**Formal statement.** The companion Lean 4 development uses a Boolean sequence and a length. Only indices smaller than that length enter the period and overlap predicates. Any finite binary word can be extended arbitrarily to a sequence. In `Journal.lean`, `Borders.free_iff` identifies (9) with the literal three equal letters and two copies of the intervening block. Theorem `Borders.journal` proves the exact-count conjecture. Theorems `Borders.full` and `Borders.exact_class` give the stronger inequality and classification.

The checks of short words, five-letter ends, triples and the seed case are proved by kernel computation. The remaining arguments include the unrestricted induction, the morphism, and both equality steps. All thirteen proof modules were replayed using Lean 4.37.1. A separate Python check generated the admissible words by extending overlap-free prefixes and testing new suffixes. Through length 182 it found 169,674 admissible words of positive length, including 169,360 overlap-free words. No data from that calculation enter the formal proof.

### References

[1] D. Gabric, N. Rampersad and J. Shallit. [An inequality for the number of periods in a word](https://doi.org/10.1142/S0129054121410094). International Journal of Foundations of Computer Science 32 (2021), 597–614. The numbering used here is from the [author copy, §6, pp. 15–16](https://socs.uoguelph.ca/~dgabric/papers/PeriodInequality.pdf#page=15). The [earlier preprint](https://arxiv.org/pdf/2005.11718#page=15) states the conjecture in Remark 21.

[2] J. Shallit. [Talk on the number of periods](https://cs.uwaterloo.ca/~shallit/Talks/pintalk.pdf#page=33), slides 33–36, including open problem 1.

[3] OEIS Foundation. [Sequence A334811](https://oeis.org/A334811). The [sequence file](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A334/A334811.seq) uses the convention including the trivial period.
