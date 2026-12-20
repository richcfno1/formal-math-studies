# Five-letter avoidance of a family of formulas with reversal

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Currie, Mol and Rampersad conjectured that each formula $\psi_k$ in their family with reversal is avoidable on five letters for $k\geq 3$. We prove this upper bound. For the uniform morphism proposed by Ochem, the image of an infinite ternary word avoids $\psi_k$ exactly when the source is square-free. The key step locates a square in the source from an arbitrary pair of equal factors with a prescribed gap, including pairs that start beside a block boundary. The full proof is verified in Lean 4.

## 1   The upper-bound conjecture

A factor consists of consecutive letters. A word is square-free if it contains no factor $UU$ with $U$ nonempty. The formula introduced in [1] is

$$\psi_k=xy_1\cdots y_kx\ \cdot\ y_1^R\ \cdot\ \ldots\ \cdot\ y_k^R. \qquad (1)$$

An occurrence in $w$ assigns nonempty words $X,Y_1,\ldots,Y_k$ to the variables. The word $XY_1\cdots Y_kX$ and each reversal $Y_i^R$ must occur as factors of $w$. These fragments may occur anywhere in $w$. A formula is five-avoidable if some infinite word over a five-letter alphabet has no occurrence.

**Theorem 1.** For every integer $k\geq3$, the formula $\psi_k$ is five-avoidable.

Section 3 of [1] establishes this for multiples of three and states the general upper bound as a conjecture. Its other constructions use six letters, or seven for $k=5$. Our proof treats every residue class uniformly. The further question of which members of the family are unavoidable on four letters lies outside this theorem.

## 2   The coding and the exact gap

Write $k=3t+c$ with $0\leq c\leq2$ and put $b=t+1-c$. Both counts are nonnegative since $t\geq1$. Use Ochem's proposed morphism [2]

$$0\mapsto(012)^b(0123)^c,\quad 1\mapsto(013)^b(0134)^c,\quad 2\mapsto(014)^b(0142)^c. \qquad (2)$$

The common length is $N=3b+4c=k+3$. A source letter $a$ has colour $a+2$. A short piece is $01$ followed by this colour. A long piece appends its successor in the cycle $2,3,4,2$. The image of one source letter is called a block. Write $h$ for (2). Ochem suggested using ternary sources that avoid exponents strictly above $7/4$.

For instance, $k=5$ gives $b=0,c=2$. The source letters map to $01230123$, $01340134$ and $01420142$. No short pieces are needed in this case.

**Theorem 2.** For every infinite ternary word $u$, the word $h(u)$ avoids $\psi_k$ if and only if $u$ is square-free.

**Lemma 3.** An occurrence in $w=h(u)$ is equivalent to a factor $XVX$ with $X$ nonempty and $|V|=k$.

**Proof.** The only adjacent pairs are $01$, a $1$ followed by a colour, a colour followed by $0$, and a colour followed by its successor. None occurs in reverse order. Therefore any nonempty factor whose reversal also occurs has length one. This applies to all $Y_i$ in (1). Conversely a factor $XVX$ of the specified kind gives the required fragments by cutting $V$ into letters. $\square$

Suppose such a factor starts at position $x$, numbering from zero. Put $m=|X|$ and $d=m+k$. Then

$$w_j=w_{j+d}\quad(x\leq j<x+m),\qquad m+N=d+3. \qquad (3)$$

We will convert (3) into a source square. In particular we must justify how to read a source letter when only a short part of its block belongs to the comparison.

## 3   Recovering colours

Label the two marker positions of each piece by slots 0 and 1. Slot 2 gives the colour and slot 3 its successor, when present. Slot types are $N$-periodic, with transitions

$$0\to1,\quad 1\to2,\quad 2\to\{0,3\},\quad 3\to0. \qquad (4)$$

Equal letters have equal slots, except that slots 2 and 3 may match each other. An equal letter at the same coloured slot identifies equal source letters.

**Lemma 4.** Compare two equal factors each contained in a single block. Four letters suffice to identify equal source letters. Three suffice if the first factor starts at the beginning of a block, the second ends at the end of a block, or the factors start at equal offsets.

**Proof.** If none of the first three comparisons identifies the colour, (4) forces slot triples $201$ and $301$, in some order. Indeed any marker 0 or 1 at the start forces a common slot 2 among the three positions. Unequal initial coloured slots must both lead to marker 0 for the next letters to agree. Thus the fourth position has common slot 2. The three special alignments each exclude the exceptional triples, since a block ends in a colour. $\square$

**Lemma 5.** Write $d=qN+r$ with $0\leq r<N$. Then $q\geq1$ and $r\leq N-3$.

**Proof.** A shift two short of a multiple of $N$ cannot match even one letter. Slots two positions apart in (4) are incompatible. A shift one short cannot match two consecutive letters, since adjacent compatible slots must be 2 and 3 and the next pair is incompatible. This first rules out $m=1,2$ in (3), so $d\geq N$. It then rules out $r=N-2,N-1$. $\square$

Put $A=N-r$. In every block, offsets from 0 through $A-1$ shift into the block $q$ places ahead. We use exactly this part of the comparison.

## 4   The cut inside the first block

Write $x=IN+p$ with $0\leq p<N$. Equation (3) now gives

$$m=(q-1)N+r+3. \qquad (5)$$

**Lemma 6.** If $p<A$, then $u_I=u_{I+q}$.

**Proof.** The first $\min(A-p,m)$ positions in the comparison stay in the desired two blocks. If at least four are available, apply Lemma 4. If exactly three are available, either the second segment ends at its block end, or $m=3$, in which case $r=0$. Both cases are covered.

Suppose only one or two positions are available. Thus $p=A-1$ or $A-2$. The comparison includes offsets $A-1,A,N$ measured from $IN$, by (5). When $r=0$ the two letters at offset $A-1$ and its translate occupy identical final coloured slots. Otherwise the letter at offset $A$ matches a block start, and the block start at offset $N$ matches offset $r$ in a later block. Thus $A$ and $r$ both start pieces.

The pieces immediately preceding the cuts at $A$ and $N$ must have the same length. Indeed a discrepancy requires $c>0$ and $A$ to end a short piece, so $3$ divides $A$. If $r$ is in the initial short part, $3$ divides $r$, impossible since $N$ is not divisible by $3$. Otherwise $A=N-r$ is 4 or 8, also impossible. Consequently offset $A-1$ and its translate give the same coloured slot, as required. $\square$

**Extraction of a square.** If $p<A$, take the $q$ blocks starting with block $I$. Lemma 6 handles the first. In the others the comparison includes the initial three letters by (5). Their translates also lie within single blocks since $A\geq3$. If $p\geq A$, take the $q$ blocks starting with $I+1$. Now $p+m\geq qN+3$, so all $q$ initial triples are covered. In either case Lemma 4 gives $q$ consecutive source letters equal to those $q$ places ahead.

## 5   Completion of the proof

Conversely a source square of period $q>0$ yields a square of period $qN$ in the image. Take the first $qN-k$ letters of each half. The copies are nonempty and separated by exactly $k$ letters. Lemma 3 now completes Theorem 2.

For completeness we construct an infinite square-free source. Let $T_0=0$, $T_{2i}=T_i$ and $T_{2i+1}=1-T_i$. No segment satisfies $T_{i+j}=T_{i+p+j}$ for $0\leq j\leq p$ with $p>0$. Indeed a least such period cannot be even, since taking even $j$ and rounding halved indices down would yield a smaller example. For odd $p$, any equal adjacent pair in the first $p+1$ letters repeats at opposite parity, but pairs starting at even indices are unequal. Thus those letters alternate, contradicting equality of the endpoints.

Put $u_i=1+T_{i+1}-T_i$. A square of period $p$ starting at $i$ in this ternary word would make $T_{i+p+j}-T_{i+j}$ constant for $0\leq j\leq p$. The constant is zero since its double is the difference of two bits. This contradicts the preceding paragraph. Theorem 2 therefore proves Theorem 1. $\square$

## 6   Kernel verification

The predicate `Occurs` keeps the full list of nonempty substitution words and all reversed fragments. The equivalence `avoidance_iff` proves the gap reduction on oriented hosts. The declarations `source_square` and `converse` establish both directions of `ochem_iff`. The final result `Reversal.family` uses the infinite source above.

### References

[1] J. Currie, L. Mol and N. Rampersad. A family of formulas with reversal of high avoidability index. International Journal of Algebra and Computation 27 (2017), 477–493. [Journal](https://doi.org/10.1142/S0218196717500242) · [Definitions](https://arxiv.org/pdf/1611.03535#page=2) · [Upper-bound conjecture](https://arxiv.org/pdf/1611.03535#page=9).

[2] P. Ochem. A family of formulas with reversal of arbitrarily high avoidability index. Theoretical Computer Science 896 (2021), 168–170. [Journal](https://doi.org/10.1016/j.tcs.2021.10.013) · [Proposed morphism](https://arxiv.org/pdf/2103.07693#page=1).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
