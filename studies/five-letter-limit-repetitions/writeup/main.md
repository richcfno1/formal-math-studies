# Forty-five and forty-six limit repetitions in five-letter Dejean words

> Technical note for the Lean formalization. The main statement is [`Five.journal`](../lean/Five.lean). This study has not undergone journal peer review.

**Result.** An infinite word on five letters can avoid every exponent above $5/4$. How few different factors can attain that bound? We construct one word with exactly 45 such factors, and another with exactly 46, all of period four. This proves both assertions of Conjecture 4.7 of Badkobeh, Crochemore and Rao [1]. The first word has a single exceptional factor of length 50. The proof uses two variable-length morphisms on a six-letter source. A finite test identifies the source letter and offset of a repeated fragment. Tracking the resulting displacement across successive block boundaries excludes every long repetition. The proof and all finite tests are formalized in Lean 4.

## 1   The two existence statements

Call a word Dejean here if each nonempty factor has exponent at most $5/4$. A factor of exponent exactly $5/4$ is a limit repetition. Two occurrences of the same word contribute just once. The alphabet is $\{0,1,2,3,4\}$.

**Theorem 1.** There are infinite Dejean words $U_A,U_B$ with the following exact inventories of limit repetitions. No other periods occur at the threshold.

| Word | Period 4 | Period 40 |
|---|---|---|
| $U_A$ | 44 | 1 |
| $U_B$ | 46 | 0 |

Theorem 4.1 of [1] gives a construction with 60. Fact 4.6 there reports computer lower bounds of 45 in general and 46 when all limit repetitions have period four. Our two constructions meet these bounds. We prove the existence assertions independently of that enumeration and do not recheck its lower bounds.

## 2   What is counted

Write $U[i,i+\ell)$ for a contiguous factor. In the terminology of [1, p. 420], a repetition consists of a nonempty word $P$ and a word $E$ such that $E$ is a prefix of $PE$ and $PE$ occurs in $U$. Its period is $p=|P|$ and its exponent is $|PE|/p$. The excess $E$ can itself be longer than $P$.

Set $r=|E|$. The prefix condition is exactly the comparison

$$U[i,i+r)=U[i+p,i+p+r).\qquad (1)$$

The exponent exceeds the threshold if $4r>p$ and attains it if $4r=p$. In a Dejean word a period attaining equality must be the least positive period. A smaller period of the same factor would give a larger exponent. Conversely, a critical factor $w$ determines a unique pair, since the only possible cut is at $4|w|/5$. Concatenation recovers $w$. The two conventions thus agree even when the same factor appears infinitely often.

**Formal statement.** `Five.Paper.Repetition` uses the prefix relation on lists and an existential occurrence in a stream $\mathbb{N}\to\mathrm{Fin}(5)$. The theorem `Five.Paper.atLimit_iff` establishes the correspondence above. The list of pairs has no duplicates because cutting has concatenation as a left inverse. Theorem `Five.journal` uses this pair convention throughout its conclusion, including the bound on every repetition.

## 3   A six-letter source

Fix an infinite word $V$ on six letters such that an equal pair of length-$t$ factors at positive distance $d$ satisfies $5t\leq d$. Such a word exists by the six-letter case of Dejean's conjecture [2]. Section 8 explains the independent construction used inside Lean. Adjacent letters of $V$ are distinct, so there are only 30 ordered joins to test for any six proposed images.

## 4   Finite hypotheses for a variable-length image

Let $H\geq4$ be an integer. Replace each source letter $a$ by a block $X_a$ on five letters with $12H\leq |X_a|\leq13H$. Write $U$ for the infinite concatenation, $S_n$ for the starting position of $X_{V[n]}$, and $T$ for a finite set of candidate limit factors. We require the following three properties.

**I. Short comparisons.** In $X_x X_y$, for every $x\ne y$, every start in $X_x$ and every $1\leq p<8H$, exclude a match of length

$$b(p)=\left\lceil p/4\right\rceil\quad(p\notin\{4,40\}),\qquad b(p)=p/4+1\quad(p\in\{4,40\}).$$

At $p=4,40$, if the comparison succeeds for $p/4$ letters, the whole factor of length $5p/4$ must belong to $T$. All positions for these tests lie inside the two blocks because $p+b(p)\leq 10H+1$.

**II. Realization.** Each member $w$ of $T$ occurs in every $X_a$, has positive length and has period $4|w|/5$, an integer. The same table is used for all joins of this morphism.

**III. Recognition.** Select 13 markers in each block, all of length $H$. The starting offsets are

$$k(a,j)=\min\{jH,\ |X_a|-H\},\qquad 0\leq j\leq12.\qquad (2)$$

If this marker occurs at offset $s<|X_x|$ in $X_xX_y$ with $x\ne y$, then $x=a$ and $s=k(a,j)$. This condition covers occurrences crossing the join. It permits two designated offsets to coincide.

**Lemma 2.** Under I–III the word $U$ is Dejean and its set of limit repetitions is exactly $T$.

## 5   From a long comparison to aligned blocks

Suppose (1) holds with $p\geq8H$ and $4r\geq p$. Then $r\geq2H$. Successive marker starts in the infinite word are at most $H$ apart. Within a block this follows from (2), and the last start is exactly $H$ positions before the next block. There is therefore a marker starting at some $s\in[i,i+H]$ and lying entirely in the matched interval.

Suppose $s=S_n+k(V[n],j)$. Its copy starts at $s+p$, somewhere in block $m$. By III this block has label $V[n]$ and the same offset. Subtracting the common offset gives

$$V[n]=V[m],\qquad S_n+p=S_m,\qquad m>n.\qquad (3)$$

The start of block $n$ may precede $i$. Only the marker itself needs to fit inside the matched interval. Equality of the labels gives equality of the lengths, so (3) already aligns the next two boundaries.

Put $d=m-n$. The distance $p$ is the sum of $d$ whole block lengths. Thus $p\geq12dH$ and $r\geq3dH$. These inequalities depend on the shortest block, while the number of successive boundaries reached by a comparison depends on the longest.

## 6   How many boundaries can be recovered?

**Proof of Lemma 2.** Continue with (3). We claim that the two source factors agree through index $\lfloor d/5\rfloor$ inclusive. More precisely, for each integer $0\leq k\leq\lfloor d/5\rfloor$ we have

$$V[n+k]=V[m+k],\qquad S_{n+k}+p=S_{m+k}.\qquad (4)$$

For $k=0$ this is (3). For $k\geq1$, equality at the preceding step aligns the two new boundaries. The first one is at least $i$ because the initial marker lies inside block $n$. Also $S_n\leq s\leq i+H$. The marker at the new boundary ends no later than

$$S_{n+k}+H\leq i+(13k+2)H\leq i+15kH\leq i+3dH\leq i+r.$$

Here $13k+2\leq15k$ uses $k\geq1$, and $5k\leq d$ gives the next inequality. Its copy therefore occurs at the corresponding boundary. Recognition with offset zero identifies the next label, proving (4).

The source now has a match of length $\lfloor d/5\rfloor+1$ at positive distance $d$. This contradicts the defining property of $V$. The argument also handles $1\leq d<5$, where the first recognized label alone suffices.

For $0<p<8H$, property I excludes all exponents above $5/4$ and identifies every equality factor with a table entry. By II, every entry actually occurs and admits the indicated period. Since there is no larger exponent, that period is least. This proves the lemma.

**Recurrence.** In fact, every limit factor occurs in every complete block. From an arbitrary position, one can advance to the next block and see the factor before the end of that block, within $26H$ letters.

## 7   The two morphisms and their inventories

The files [`w45.txt`](../scripts/certificates/w45.txt) and [`w46.txt`](../scripts/certificates/w46.txt) give the six literal blocks of $A$ and $B$ in source-letter order, one per line. We take $H_A=4420$ and $H_B=1430$.

| Source letter | Length in $A$ | Length in $B$ |
|---|---|---|
| 0 | 53 829 | 17 778 |
| 1 | 53 827 | 18 046 |
| 2 | 53 303 | 17 227 |
| 3 | 54 577 | 17 190 |
| 4 | 54 503 | 17 719 |
| 5 | 55 798 | 18 417 |

**Common entries.** The following 36 words occur in both tables.

`01230 01420 01430 02140 03120 03410 03420 04210 10231`

`10341 12301 13021 13401 14031 20312 20432 21032 23042`

`23142 24102 24302 30213 31243 31403 32103 32413 34123`

`40124 40324 41204 41304 42014 42034 42134 43014 43214`

**Only in A.** Eight further short words and one word of length 50.

`02340 04310 12431 20412 21432 23412 31023 43204`

`12043210342014302134012304210324130214031204321034`

**Only in B.** Ten further short words.

`02310 10421 12041 21402 24012 30413 31043 32403 34023 41324`

The long word repeats its first ten letters at offset 40. Every short word repeats its first letter at offset four. The entries exhibit all five alphabet symbols. Combining the finite checks in Section 9 with Lemma 2 proves Theorem 1.

## 8   The source used by the formal proof

For completeness, the archive includes the six-letter portion of the construction developed for Conjecture 5.4 of [1]. Its role here is restricted to producing $V$. It has no assumption about the number of five-letter limit factors.

A state is a permutation of six letters. Output its head. A zero rotates the first five places one step to the left and a one rotates all six. Starting with the alternating circular seed `010101010101`, use the length-21 binary substitution below. The strings are displayed in reading order.

| Input | First 10 bits | Last 11 bits |
|---|---|---|
| 0 | `0101011010` | `10110110101` |
| 1 | `0101101011` | `01101011011` |

The relabelling of slots at an expanded block boundary is $(0,1,4,2,3,5)$. The finite certificate `Uniform.checked6` checks consistency of this update, synchronization of the binary substitution, exclusion of adjacent zeroes, and short-period conditions at the seed, its first image and the three possible expanded pairs.

In the induction, short periods are those below $5(5+2\cdot21)=235$. A forbidden long comparison exposes enough successive register entries to recover at least 42 binary steps, hence one complete aligned substitution block. Synchronization makes the displacement a multiple of 21. Equality of the recovered states at boundaries then pulls the forbidden comparison back one level. These steps are proved in [`Limit/Uniform/Long.lean`](../lean/Limit/Uniform/Long.lean) and [`Build.lean`](../lean/Limit/Uniform/Build.lean).

The resulting circles have unbounded circumference. Extend a prefix one letter at a time, retaining prefixes that occur at the start of arbitrarily large circles. Finiteness of the alphabet permits each extension. A forbidden comparison in the limit would lie in a finite prefix and hence in one such circle of circumference larger than the displacement. This gives `Five.source_exists`.

## 9   Finite verification

The verifier stores a block as three binary planes. Each letter is read from the three bits at its position. A validity test rules out the unused values 5 through 7. Joining two blocks masks off the high bits of the first block before shifting in the second.

For a joined word $Z$ let $D_p(i)$ be the disjunction over the three planes of the exclusive-or of bits at $i$ and $i+p$. It is one exactly when those letters differ. To exclude a length-$b$ match simultaneously at every start in the first block, check that the following bit is one there.

$$F_{b-1}(i)=\bigvee_{j=0}^{b-1} D_p(i+j).\qquad (5)$$

With $F_0=D_p$ and $t=\lfloor k/2\rfloor$, the recurrence for $k>0$ takes the union of $F_t(i)$ and $F_t(i+k-t)$. The two ranges cover every index from 0 through $k$. The implementation uses 15 levels, enough for the largest tested $k$. The soundness proof needs only that every reported mismatch lies inside the range.

At the two exceptional periods a second check accepts a start only if there is a mismatch within the first $p/4$ comparisons or the entire factor spells a listed word of length $5p/4$. A further test locates each listed word inside each block. The list checks also verify distinctness, lengths and periods.

**Recognition.** Use 40 selected positions of each marker in $A$ and 30 in $B$. For every ordered join and each of the 78 markers, the mask of starts agreeing at every selected position is either empty or the single expected position. Full agreement implies agreement at these positions. This implication suffices for III without any probabilistic assumption.

## 10   Search and reproducibility

**Finding the blocks.** Encode each four-letter window with its missing fifth letter as a permutation. A zero repeats the outgoing letter and a one uses the missing letter. Backtracking with a budget for new short factors suggested the two inventories in Section 7. We retained the exceptional period-40 word in the first search. We then generated long candidate strings using permitted local transitions and checks on longer matches.

We cut blocks at recurring contexts. The two ends shared a context of radius 675 in $A$ or 210 in $B$. A graph search selected six blocks with compatible joins in both directions. We checked all markers again after selecting the six, since a third block's marker might occur across a join. The finite hypotheses of Lemma 2 are independent of this search procedure.

**Checking the result.** The 60 joins require 1,403,940 displacement tests, representing 63,690,584,930 start and displacement combinations. [`independent.py`](../scripts/independent.py) performs a separate literal string check. It compares short displacements directly and indexes equal prefixes for larger ones.

`Five.witnesses` gives the exact tables. `Five.journal` gives both existence assertions of Conjecture 4.7. The finite tests use kernel reduction. No external computation supplies a proof premise.

### Reproducing the finite checks

From the study directory, use Python 3.10 or later without optimization. The first command reads the twelve literal image blocks, reconstructs the bit planes, tables, marker tests and displacement ranges, and compares all 80 generated modules under [Five](../lean/Five/). The next command recomputes the two marker probe lists with the recorded seed. The third command checks the full set of ordered joins directly on byte strings.

```text
python -B scripts/certificates/gen.py --check
python -B scripts/certificates/probes.py
python -B scripts/independent.py
```

For a short direct check, add `--goal 46 --join 0 1` to the third command. That checks the single ordered join from block 0 to block 1 in the second morphism. All index arguments are zero-based. The [generator](../scripts/certificates/gen.py) compares in memory by default. Its optional `--write` flag replaces the generated Lean sources with UTF-8 text using LF line endings. The literal inputs reproduce the selected witnesses without rerunning their discovery search.

### References and source text

[1] G. Badkobeh, M. Crochemore and M. Rao. [Finite repetition threshold for large alphabets](https://doi.org/10.1051/ita/2014017). RAIRO Theor. Inform. Appl. 48 (2014), 419–430. See [Conjecture 4.7 on p. 427](https://www.numdam.org/item/ITA_2014__48_4_419_0.pdf#page=9).

[2] J. Moulin Ollagnier. [Proof of Dejean's conjecture for alphabets with 5, 6, 7, 8, 9, 10 and 11 letters](https://www.lix.polytechnique.fr/~moulin/papiers/25.Proof_of_Dejean_conjecture_for_alphabets_with_5_6_7_8_9_10_and_11_letters.pdf). Theoret. Comput. Sci. 95 (1992), 187–205.
