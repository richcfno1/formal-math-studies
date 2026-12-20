# Greedy termination and a linear bound for squarefree extensions

> Technical note for the Lean formalization. The main statement is [`Nonchalant.refute11`](../lean/Nonchalant.lean). This study has not undergone journal peer review.

**Result.** A ternary squarefree word can have arbitrarily many distinct internal squarefree extensions and still lead to a finite run of the nonchalant algorithm. We construct words of length $245m+98$ with at least $m$ such extensions for which the algorithm stops after exactly $m$ insertions. This disproves Conjecture 11 of Grytczuk, Kordulewski and Pawlik. Prefixes of the same construction prove their Conjecture 10. Both results have been formalized in Lean 4.

## 1   The two questions

Let the alphabet be $a<b<c$. A word is squarefree if it contains no contiguous factor $XX$ with $X$ nonempty. A gap $p$ of $W$ leaves $p$ letters on its left, where $0\leq p\leq |W|$. An extension inserts one letter at a gap and is successful when the resulting word is squarefree. Write $E(W)$ for the number of distinct successful outputs and $I(W)$ for the corresponding count restricted to internal gaps $0<p<|W|$.

The nonchalant algorithm starts from a chosen squarefree seed. At each step, use the largest successful gap and then the least successful letter there. Stop when no successful gap exists. The final word is called extremal. Conjecture 11 in [1, p. 9] predicts an infinite run whenever $I(W)>2$.

**Theorem 1.** For every integer $m\geq0$ there exists a squarefree ternary word $W$ satisfying

$$ |W|=245m+98,\qquad I(W)\geq m, \qquad \mathrm{steps}(W)=m. \qquad (1) $$

**Theorem 2.** For every $n\geq0$ some squarefree ternary word of length $n$ satisfies

$$ E(W)\geq I(W)\geq\left\lfloor (n+157)/245\right\rfloor. \qquad (2) $$

For $m=3$, (1) supplies a counterexample. In (2) the right side is at least $n/332$ when $n\geq88$, giving the eventual positive linear lower bound of Conjecture 10 in [1, p. 8].

## 2   An independently repairable letter

We use the two words $P,Q$ of Mol and Rampersad [2], written below in that order. Their construction uses permutations and reversals of near-extremal words. Here we also allow one particular deletion inside $Q$.

`abacbcabcbacabacbcabcbabcacbcabcbacabacbcabcbacbc`

`abacbabcacbacabacbcacbacabcbabcabacbcabcb`

A tile name stands for a word over $a,b,c$. In the table the three-letter code $xyz$ means to replace $a,b,c$ by $x,y,z$, respectively. A prime reverses the result. The first ten tiles have length 41. The two end tiles have length 49.

| Name | Base | Code |
|---|---|---|
| A, B, C | Q | abc, acb, acb′ |
| D, E, F | Q | bac, bac′, bca |
| G, H, I, J | Q | bca′, cab, cab′, cba′ |
| L, M | P | abc, cba′ |

Delete the letter $b$ at zero-based index 38 of $A$ to form $K$. Thus $|K|=40$. We call this deletion a hole. Filling it means inserting $b$ at gap 38 of $K$. At the level of labels $K$ is identified with $A$.

Choose a squarefree word $u$ of length $m$ on $0,1,2$. Apply the following uniform substitution $H$ of length six.

$$ 0\mapsto\mathrm{ABIDFJ},\quad 1\mapsto\mathrm{AEGBIJ},\quad 2\mapsto\mathrm{AEHCFJ}. \qquad (3) $$

Prepend $L$ and append $M$. For each of the $m$ occurrences of $A$ we may independently choose $A$ or $K$. Expand every tile to obtain the final ternary word. We call a six-tile group a block. The seed uses $K$ in each block, so its length is $49+245m+49$.

We will show that every choice is squarefree. It will follow that each hole may be filled at any stage. A separate argument excludes successful insertions farther right than the rightmost hole.

## 3   Synchronization with variable lengths

We give a single criterion for all three substitutions used below. Write $C(i)$ for the word of a tile $i$, and $f(i)$ for its label. Use $C$ and $f$ on sequences by concatenation. All tile words are nonempty. Assume the following conditions.

**Lengths and decoding.** Each word has length at most the sum of the lengths of any two tile words. If $C(i)$ is a prefix or a suffix of $C(j)$ then $i=j$.

**Markers.** Associate positive integers $r_i,s_i$ to each tile, both at most the minimum tile length, with

$$ r_i+s_i\leq |C(i)|+1. \qquad (4) $$

The prefix of length $r_i$ of $C(i)$ can start inside $C(j)$ in $C(j)C(k)$ only at its beginning, and then $f(j)=f(i)$. Test every ordered pair $j,k$, allowing equality. Require the analogous property with all words reversed and marker length $s_i$.

**Lemma 3.** If $f(T)$ is squarefree, and the expansions of all nonempty factors of $T$ of length at most three are squarefree, then $C(T)$ is squarefree.

**Proof.** The marker tests work in any concatenation. A marker starting in a tile fits in that tile and the next one. For a marker occurring in the last tile, append any tile to perform the same test. Thus every prefix marker determines a boundary and a label. Suffix markers have the corresponding property at right boundaries.

Suppose $ZZ$ occurs in $C(T)$ with $Z$ nonempty. Split the central tile $C(i)=UV$ at the midpoint of this square. A cut on a boundary may use either neighboring tile. Write $T=DiF$, so for some words $X,Y$ we have

$$ C(D)U=XZ,\qquad VC(F)=ZY. \qquad (5) $$

By (4), either $|V|\geq s_i$ or $|U|\geq r_i$. In the latter case we can reverse the entire expansion and the tile sequence, interchanging the marker conditions and the two decoding conditions. Hence it suffices to treat $|V|\geq s_i$.

## 4   Recovering a square of labels

If $|Z|<|V|$, the second copy lies inside $V$. The first copy ends at the cut and reaches back through at most two preceding tiles, since those two together are at least as long as $C(i)$. With fewer than two preceding tiles the same bound holds. This contradicts the local condition.

Otherwise (5) gives $Z=VR$ for some $R$. The occurrence of $V$ at the start of the first copy ends at a tile boundary by the suffix marker. It ends strictly before the end of $C(i)$ because $V$ is nonempty and this copy ends at the cut. Consequently there are sequences $D_0,B$ and a tile $j$ with

$$ D=D_0jB,\quad C(D_0j)=XV,\quad f(j)=f(i). $$

Cancellation in (5) now gives $R=C(B)U$ and $C(F)=RY$. Prefix decoding recovers $B$ as a prefix of $F$, one complete tile at a time. Hence $f(T)$ contains two adjacent copies of $f(i)f(B)$. This is a nonempty square and proves Lemma 3.

## 5   Applying the criterion

For a source of arbitrary length, use Leech’s cyclic substitution [3]. The image of 0 is `0121021201210`. The other images add 1 or 2 modulo 3. Use identity labels and $r=s=7$. For (3) use identity labels and $r=s=3$. In each case the conditions above hold. For the local tests it suffices to use the three single letters, six pairs and twelve triples with unequal neighbors. All finite checks are specified in Section 7.

It follows that arbitrarily long squarefree words exist by iterating the first substitution from one letter. Truncation gives the required $u$. The second substitution then gives squarefree $H(u)$. Prepending and appending distinct fresh labels preserves squarefreeness, since any square meeting one of them would use it twice. Replacing selected $A$ by $K$ leaves this label sequence unchanged.

## 6   From local checks to termination

For the expansion to ternary letters use $r_i=s_i=21$ except $s_K=20$. Condition (4) holds even at the shortened tile. The list below gives all permitted successors. A row with several names uses the same successor set for each name. The edge $LM$ allows the empty source.

| Tile | Successors | Tile | Successors |
|---|---|---|---|
| A, K | B, E | B | I |
| C, D | F | E | G, H |
| F | J | G | B |
| H | C | I | D, J |
| J | M, A, K | L | A, K, M |
| M | none | | |

Inspection of (3) shows that every marked sequence uses only these edges. Lemma 3 applies by the finite checks of Section 7. In particular, filling any specified subset of holes yields a squarefree word.

The insertion tests give three additional facts. First, every internal gap of a tile other than $K$ is blocked. Second, the initial gap of $L$, the final gap of $M$ and all allowed seams are blocked. Third, inside $K$ only gap 35 with $a$ and gap 38 with $b$ survive the single-tile test. A failed insertion in a tile or a pair of tiles stays failed in the whole word, because the witnessing square remains a factor.

When a hole is present, consider the last $K$. There are no successful gaps to the right of its gap 38. The insertion of $b$ at that gap succeeds globally by the freedom to choose $A$ there. It is also the only successful letter at that gap. The prescribed algorithm therefore fills the holes from right to left. Once all have been filled, the first two facts block every insertion, so exactly $m$ steps have been performed.

For two successful insertions at gaps $p<q$, equality of their outputs would force the letter inserted at $p$ to match the old letter at index $p$. The first output would have two equal adjacent letters. Thus the $m$ initial repairs give distinct internal extensions, proving Theorem 1.

## 7   Finite tests and an example

All checks use the displayed data. To test squarefreeness of a word of length $N$, take each distance $1\leq d\leq\lfloor N/2\rfloor$ and compare the word with its suffix starting at $d$. A run of $d$ equal pairs is equivalent to a square of half-length $d$. The Lean proof `free_spec` establishes both implications.

**Synchronization.** For each ordered triple $i,j,k$, compare the prefix marker of $i$ with the length-$r_i$ word starting at each offset $0\leq t<|C(j)|$ in $C(j)C(k)$. An equality requires $t=0$ and equal labels for $i,j$. Repeat in reverse. For the last substitution there are $13^2\cdot548=92\,612$ comparisons per direction. Prefix and suffix decoding and lengths are checked directly on the finite alphabets.

**Local and extension tests.** For the final expansion test 13 single tiles, 20 permitted pairs and 29 length-three walks. Insert each letter at each gap of each tile and at every allowed seam, giving 1,683 and 60 tests respectively. The formal calculation only needs the exclusion of gaps to the right of gap 38 in $K$ and uniqueness there. The auxiliary checker records the stronger local enumeration in Section 6.

**Example.** Choose $u=012$. The initial tile sequence is `LKBIDFJKEGBIJKEHCFJM`. The following exhaustive check lists all successful gaps. The successful letter is always $b$.

| Length | Successful gaps | Greedy gap |
|---|---|---|
| 833 | 87, 332, 577 | 577 |
| 834 | 87, 332 | 332 |
| 835 | 87 | 87 |
| 836 | none | none |

The independent script [`check.py`](../scripts/check.py) prints the four expanded words and tests every insertion in these words by direct square matching. The proof of (1) does not require exact counts for these four words.

## 8   Passing to every length

In the all-hole seed, number the blocks from zero. The distinguished successful gaps are

$$ p_i=49+245i+38=87+245i,\qquad 0\leq i<m. $$

Put $m=\lfloor(n+157)/245\rfloor$. The seed is long enough because $n\leq245m+87$. Take the prefix of length $n$. If $m>0$ then $p_{m-1}=245m-158<n$, so all $m$ gaps are internal. After inserting at one of these gaps in the prefix, the result is a prefix of the corresponding repaired full word. It is squarefree and all $m$ results are distinct by the argument in Section 6. This proves (2), including the empty lower bound for $m=0$.

For $n\geq88$ we have $m\geq1$, so $n\leq245m+87\leq332m$. The resulting slope $1/332$ is a convenient uniform constant. Formula (2) gives an asymptotic lower slope of $1/245$.

## 9   Formal scope

The Lean development uses `Fin 3` in increasing order. The theorem `Nonchalant.stopping_family` proves (1) and also excludes an infinite run, by uniqueness of each greedy step. The theorem `all_lengths` proves the internal bound, and `prove10` takes the slope to be $1/332$.

Conjecture 3 of [1] starts from a fixed single letter. Our counterexamples use a variable seed, as specified in Section 2.2 of [1]. The fixed-seed question over three letters remains outside these results. Hng and Rathke [4] treat alphabets of at least five letters.

### References

[1] J. Grytczuk, H. Kordulewski and B. Pawlik. [Squarefree Extensions of Words](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf). J. Integer Seq. 24 (2021), 21.8.7. [Conjecture 10](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=8) and [Conjecture 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=9).

[2] L. Mol and N. Rampersad. [Lengths of extremal square-free ternary words](https://doi.org/10.55016/ojs/cdm.v16i1.69831). Contrib. Discrete Math. 16 (2021). [Construction in Section 3](https://arxiv.org/pdf/2001.11763#page=8).

[3] J. Leech. [A problem on strings of beads](https://doi.org/10.2307/3610126). Math. Gaz. 41 (1957), no. 338.

[4] E. K. Hng and S. Rathke. [No extremal square-free words over alphabets of size at least 5](https://arxiv.org/abs/2608.10591). Preprint, arXiv:2608.10591 (2026).
