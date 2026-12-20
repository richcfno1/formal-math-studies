# Arbitrarily long S-crucial square-free permutations

> Technical note for the Lean formalization. The main statement is [`Super.journal`](../lean/Super.lean). This study has not undergone journal peer review.

**Result.** We construct a square-free permutation of every length $n\geq77$ with $n\equiv5\pmod{8}$ such that insertion of any new rank in any gap produces a square. This proves Conjecture 10 of Gent, Kitaev, Konovalov, Linton and Nightingale. Each end has sixteen entries. It forces a square for every insertion in the first three gaps at that end. The middle contains a smaller square-free permutation on every fourth position. A single comparison at each end rules out long squares across the boundary. Lean 4 verifies the construction and its quantifiers over all insertions.

## 1   The conjecture

Two sequences of distinct integers have the same pattern if they have the same length and induce the same strict order on their positions. We number positions and ranks from zero. A square of width $p\geq2$ starting at $s$ consists of two consecutive blocks of width $p$ with the same pattern. A permutation is square-free if it contains no square.

Gap $r$ in a permutation of length $n$ lies after exactly $r$ entries, with $0\leq r\leq n$. An extension in this gap is any permutation of length $n+1$ whose deletion at position $r$ restores the original pattern. A square-free permutation is S-crucial if every such extension contains a square.

**Theorem 1.** For each $n\geq77$ congruent to 5 modulo 8, an S-crucial permutation of length $n$ exists.

This implies the arbitrarily long existence conjecture in [1, §4]. There is a subtle distinction between the definition and a proposed simplification in [1]. Valyuzhenich [2, §5] showed that the four gaps $0,1,n-1,n$ alone do not suffice. His family covers those gaps. He also showed that the example of length 17 in [1] admits a square-free extension. We use the full definition, explicitly treating gaps 2 and $n-2$. No minimal length is asserted.

## 2   Comparisons at distance two

Write $f_i=[w_i<w_{i+1}]$, with brackets denoting truth values. Absence of squares of width two is equivalent to

$$f_{i+2}=1-f_i \qquad (0\leq i<n-3).\qquad (1)$$

Thus the signs repeat with period four wherever defined. We use three consequences of this periodicity.

**Lemma 2.** In any sequence satisfying (1), a square of width $p\geq2$ has $4\mid p$.

**Proof.** Width two is excluded. For $p\geq3$, equality of the patterns gives equality of the two consecutive signs at $s,s+1$ with those at $s+p,s+p+1$. A shift by 2 modulo 4 negates the first sign. A shift by 1 sends the pair $(a,b)$ to $(b,1-a)$, while a shift by 3 sends it to $(1-b,a)$. Neither can equal the original pair. Hence only a multiple of four is possible.

**Lemma 3.** If $w$ is square-free, every extension in a gap $3\leq r\leq n-3$ has a square of width two.

**Proof.** Suppose the extension also satisfies (1), and let its signs be $g_i$. Then $g_i=f_i$ for $i\leq r-2$ and $g_{i+1}=f_i$ for $i\geq r$ in range. Period four gives

$$f_{r-3}=g_{r-3}=g_{r+1}=f_r,\qquad f_{r-2}=g_{r-2}=g_{r+2}=f_{r+1}.$$

Since $f_{r-3}=f_{r+1}$, this contradicts $f_{r-2}\ne f_r$.

**Lemma 4.** Suppose (1) holds and one parity subsequence, taken in order, is square-free. Then the entire sequence is square-free.

**Proof.** Lemma 2 makes an alleged width $p$ divisible by four. Restrict both blocks to the chosen parity. They give consecutive blocks of width $p/2\geq2$, still with the same pattern, in the subsequence. This is impossible.

## 3   The middle and the two ends

For $m>0$ take a square-free permutation $V$ of length $\lfloor(m+1)/4\rfloor$. Its ranks start at zero. Let $L_i$ be periodic of period eight, starting with

$$3,\ 4,\ 2,\ 0,\ 1,\ 4,\ 2,\ 0.$$

For $0\leq i<m$ define $C_i=mL_i+b_i$. Take $b_i=V_{\lfloor i/4\rfloor}$ when $i\equiv2\pmod{4}$ and $b_i=m-1-i$ otherwise. Thus $0\leq C_i<5m$. The level $L_i$ decides comparisons between levels. Within a level entries decrease with the index, except on level two where $V$ decides. The entries are distinct.

**Lemma 5.** The sequence $C$ is square-free. A suitable $V$ exists for each $m$.

**Proof.** On the even positions of $C$ the level sequence repeats $3,2,1,2$. Its signs repeat down, down, up, up, and its odd subsequence has pattern $V$. By Lemma 4 the even positions are square-free. The signs of $C$ itself repeat up, down, down, up. Apply Lemma 4 again. Starting with length zero, this construction gives a square-free sequence at every length by strong induction, since $\lfloor(m+1)/4\rfloor<m$. Replace entries by their ranks after each step.

Now let $m=n-32\geq45$ with $m\equiv5\pmod{8}$. Use the fixed permutation

$$A=(0,14,13,2,4,12,5,1,11,15,10,6,7,9,8,3).\qquad (2)$$

Set $H=5m+31$. Form a sequence $W$ of length $n$ by concatenating

$$A,\qquad (16+C_i)_{i=0}^{m-1},\qquad (H-A_{15-i})_{i=0}^{15}.\qquad (3)$$

The three parts have disjoint, increasing ranges. The reverse complement $W^*_i=H-W_{n-1-i}$ starts with the same $A$. Its middle has the same comparison rules, since $L_{m-1-i}+L_i=4$. The recursive level may have a different internal order. None of our boundary tests compares two entries from that level.

## 4   Excluding squares across the boundaries

We first exclude any square starting at $s<16$ for which $p=2$ or $4\mid p$, both in $W$ and in $W^*$. If $s+p\geq20$, the first block contains positions 15 and 19. The entry at 15 is smaller. Since $p\geq5$ and $2p\leq m+32$, the two positions $15+p,19+p$ lie inside the middle. Indeed $19+p<16+m$ for $m\geq45$. Their middle indices $p-1,p+3$ both lie on level zero, which decreases. This gives the opposite comparison in the second block.

If $s+p<20$, only 56 cases remain. The following table gives a witness for each case, using the rules of §3. The first number on each line is $p$. Subsequent two-digit codes are in order of increasing $s$, starting at zero. Code $ab$ means that offsets $a,b$ have opposite comparisons in the two blocks.

`2    01 01 01 01 01 01 01 01 01 01 01 01 01 01 01 01`

`4    03 13 02 13 02 13 02 13 02 03 02 13 02 03 02 13`

`8    02 07 06 25 14 03 27 16 05 07 03 25`

`12   03 03 02 04 02 04 02 04`

`16   02 08 03 08`

For example, at $p=8,s=2$ compare offsets 0 and 6. Positions 2 and 8 contain 13 and 11, whereas position 10 contains 10 and position 16 lies above the entire first part. This also illustrates why the numerical order inside the recursive level need not be known. The lemma `short_table` checks all cases with both comparison pairs specified.

A square meeting the final part becomes one starting before 16 in $W^*$ by reversing both blocks and complementing their values. A square wholly in the middle is impossible by Lemma 5. The preceding arguments therefore exclude width two everywhere. This gives (1), so Lemma 2 restricts all remaining squares to multiples of four. Those widths have already been excluded. This order of argument avoids assuming (1) across the two boundaries.

## 5   All possible insertions

We now use the first sixteen entries in (2). Insert a new rank in one of the first three gaps. Let $c$ be the number of these sixteen old entries that lie below the new one in the extension. The resulting first seventeen entries have the same pattern as the following model. Replace each old value $a$ by $2a+1$ and insert $2c$ in gap $r$.

This model covers the full range of global insertion ranks. To see this, compare only the sixteen selected old entries with the new one. Those below it form an initial segment of the old order, since deletion preserves every old comparison. The length of that segment is $c$, with $0\leq c\leq16$.

The table specifies a square by its start and width. All starts are zero-based. The codes can be verified by comparing the two indicated blocks in the model.

| Gap | Values of $c$ | Start, width |
|---|---|---|
| 0 | 0 | $(0,4)$ |
| 0 | 1–16 | $(0,2)$ |
| 1 | 0 | $(0,2)$ |
| 1 | 1–13 | $(0,4)$ |
| 1 | 14 | $(0,8)$ |
| 1 | 15–16 | $(1,2)$ |
| 2 | 0–13 | $(0,2)$ |
| 2 | 14 | $(1,2)$ |
| 2 | 15–16 | $(0,8)$ |

For instance, at gap 2 with $c=16$, the first block of width eight consists of the model entries $1,29,32,27,5,9,25,11$. The next eight are $3,23,31,21,13,15,19,17$. They have the same pattern.

The last three gaps are covered by the same argument applied to the reverse complement. An extension at gap $r$ then becomes an extension at gap $n-r$. Lemma 3 covers every remaining gap. Rank normalization preserves all comparisons and all extension conditions, proving Theorem 1.

## 6   An example and the formal proof

Taking $m=45$ and recursively applying Lemma 5 gives this permutation of length 77. The five lines form a single sequence.

`0 14 13 2 4 12 5 1 11 15 10 6 7 9 8 3`

`49 60 40 26 32 59 43 25 48 58 37 24 31 57 34 23`

`47 56 35 22 30 55 42 21 46 54 38 20 29 53 33 19`

`45 52 39 18 28 51 41 17 44 50 36 16 27`

`73 68 67 69 70 66 61 65 75 71 64 72 74 63 62 76`

There are 78 gaps and 78 possible new ranks. The independent script [`examples.py`](../scripts/examples.py) tests all 6,084 resulting extensions, as well as the original permutation, by ranking each pair of adjacent blocks. It also tests lengths 85, 93 and 101 and reproduces the two finite tables.

**Verification.** The Lean development uses only the standard library. In `Super.Basic`, `Sq` compares every pair of offsets inside a block. The lower bound two on the width is imposed by `Free`. The formula `Extension` fixes the relative order of all surviving positions after deletion. It allows arbitrary distinct natural values.

The proof of `Super.family` works for all eligible lengths. It uses the finite tests `short_table` and `locked` evaluated by the kernel, and the symbolic arguments `layer`, `Profile.long` and `interior`. The statement `Super.all_insertions` expands the extension and square quantifiers for normalized permutations. Finally `Super.journal` proves Conjecture 10. The numerical examples are independent checks and play no role in the infinite argument.

### References

[1] I. Gent, S. Kitaev, A. Konovalov, S. Linton and P. Nightingale. [S-Crucial and Bicrucial Permutations with Respect to Squares](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kitaev/kitaev10.pdf#page=16). Journal of Integer Sequences 18 (2015), Article 15.6.5, Conjecture 10.

[2] A. Valyuzhenich. [On P-crucial and S-crucial square-free permutations](https://doi.org/10.1016/j.dam.2026.03.046). Discrete Applied Mathematics 388 (2026), 146–151. [Author version, §5](https://arxiv.org/pdf/2508.06907#page=9).
