# A height-fourteen counterexample in Pyramid Nim

*Technical note accompanying the Lean formalization.*

**Result.** A triangular board of height fourteen has Grundy value ten after removal of the top cell. Removing the next row as well gives the same value. Both predictions in Conjecture 1 of Curran, Gray, Locke and Low are twelve. The first board also contradicts their Conjecture 3. We encode the boundary by a binary word, identify legal paths with successive adjacent swaps, and certify entire Grundy classes by two sweeps over bit sets. Lean checks the correspondence with the original directed game and all eleven class identities required for the two values.

## 1. A failure of both parity formulas

A position is a finite directed acyclic graph. A move removes the vertices of a nonempty directed path. The path must be undominated, meaning that no arc has its head in the path and its tail in the remaining graph. A player without a move loses. Write $G(D)$ for the smallest nonnegative integer missing from the set of values of positions reachable from $D$ in one move.

In [1, Definitions 3 and 6], $T_n$ has rows of lengths one through $n$. Arcs point from a cell to the two cells it partially covers. Write $T_n^j$ for the board after removing the top $j$ rows. Put $h=n-j$. For $n>0$ and $0\leq j\leq n$, Conjecture 1 predicts $h\bmod 2$ for odd $n$ and $2\lfloor h/2\rfloor$ for even $n$.

**Theorem 1.** The following two values hold.

$$G(T_{14}^{1})=G(T_{14}^{2})=10. \qquad (1)$$

The remaining heights are thirteen and twelve. Thus (1) contradicts both clauses with $k=6$. In [1, Definition 9], $M_n(n-1,n-1)$ removes only the apex. For even $n>2$, Conjecture 3 gives $k-1$ when the right parameter $k$ is odd and $k+1$ when it is even, with the left parameter fixed at $n-1$. Taking $k=13$ gives another prediction of twelve on the first board. The two refutations share one certificate.

## 2. A boundary word and its corners

Use coordinates $(a,b)$ with $a,b\geq0$ and $a+b<n$. The two arcs increment one coordinate by one, subject to the same bound. Thus the row index from the apex is $a+b$, starting at zero. Use column $c=n+a-b$ and read a word $x$ of $2n$ bits in order of increasing significance. Let $r_x(c)$ count ones among its first $c$ bits. Call $x$ valid if

$$r_x(2n)=n,\qquad 2r_x(c)\leq c+1\quad(0\leq c\leq2n). \qquad (2)$$

Retain exactly the following cells.

$$B(x)=\{(a,b):a+b<n,\ r_x(n+a-b)\leq a\}. \qquad (3)$$

Both lower neighbors of a retained cell are retained whenever they lie in the triangle. Indeed the rank increases by zero or one per bit. With an initial zero and final one, (2) gives a balanced word whose prefixes never contain more ones than zeros. These are the Dyck words of semilength $n+1$. At height fourteen there are $9\,694\,845$ valid words.

**Lemma 2.** A source $(a,b)$ of $B(x)$ has $r_x(c)=a$. Bits $c-1,c$ are respectively zero and one, using zero-based indices. Swapping them produces a valid word representing precisely the deletion of the source.

**Proof.** Absence of the predecessor with smaller first coordinate gives $r_x(c-1)\geq a$, automatic when $a=0$. Absence of the other gives $r_x(c+1)>a$. For $b=0$ this follows from $r_x(2n)=n$ and the number of bits remaining. Since $r_x(c)\leq a$, the three ranks are $a,a,a+1$. The swap increments just the middle rank. Cells on column $c$ have distinct first coordinates, so only the specified cell disappears. After the increment, the bound in (2) reduces to $a+b<n$.

Conversely, take a zero-one pair at positions $c-1,c$ whose swap respects (2). Set $a=r_x(c)$ and $b=n+a-c$. Counting the remaining ones gives $b\geq0$. The new rank bound gives $a+b<n$, and the two predecessor tests above show that this cell is a source.

## 3. From undominated paths to sweeps

A path is legal precisely when its vertices can be removed in order as sources. For the forward implication, each incoming arc to the next vertex has its tail on the path. Acyclicity puts that tail earlier. For the reverse implication, a remaining outside tail would still be present at the moment of removal. The argument includes singleton paths.

**Lemma 3.** Every legal path in $B(x)$ is straight. If the first swap is at $i,i+1$, each successive swap starts one place further in a fixed direction. Conversely, every nonempty run of such swaps with valid endpoints is one legal move.

**Proof.** A turn through three consecutive vertices would traverse two sides of a unit square from its top to its bottom. The fourth vertex belongs to the board just before traversal, by lower closure. It survives the first two deletions and blocks the third. This rules out both turns.

A step increasing the first coordinate increments the column, and a step increasing the second decrements it. By Lemma 2 the swap indices consequently form consecutive integers in one direction. In the reverse direction, each swap increases only one prefix rank, so validity at the end implies every intermediate rank bound. The number of ones is unchanged. Lemma 2 therefore gives a sequence of source deletions. From column $c$ and starting rank $a$ the next column $c+1$ has rank $a+1$, while $c-1$ has rank $a$. These are exactly the two possible children. Each chosen step follows an arc, as required.

**Formal consequence.** Write $x\leadsto y$ for a nonempty run, allowing either direction and stopping at any length. In this notation validity is tested separately. The theorem `Pyramid.move_code` gives, for every valid $x$,

$$B(x)\to E\ \Longleftrightarrow\ \exists y\ \text{valid},\quad x\leadsto y,\quad E=B(y). \qquad (4)$$

Here the arrow on the left denotes a single move in the directed game. The proof does not need an assumption that all positions admit such an encoding. In (4) every option of a represented position is covered. A swap starting at $i$ decreases the integer by $2^i$, a fact used in the induction below.

## 4. Parallel evaluation of the option relation

Put $d=2n$. Represent a set $S$ of words by the natural number with bit $x$ set for $x\in S$. Thus the universe of $2^{28}$ possible indices fits in a mask of 32 MiB. The valid subset is built by extending a shorter word with a most significant bit. Let $V_{m,k}$ represent length $m$ words with $k$ ones satisfying the prefix bounds in (2). Start with $V_{0,0}=1$, all other entries zero. For $2k\leq m+2$ use

$$V_{m+1,k}=V_{m,k}\ \vee\ (V_{m,k-1}\ll 2^m), \qquad (5)$$

where the second term vanishes for $k=0$. Outside that bound set the entry to zero. The final validity mask is $V_{d,n}$.

For a swap index $0\leq i<d-1$, let $P_i$ mark words with bits $i,i+1$ equal to zero and one. The pattern is a block of $2^i$ ones starting at offset $2^{i+1}$, repeated with period $2^{i+2}$. The single-swap inverse image is

$$L_i(S)=P_i\ \wedge\ (S\ll 2^i). \qquad (6)$$

Indeed a set bit at $x$ requires the smaller integer $x-2^i$ in $S$. Both logical operations in (5) and (6) act bitwise. Construct $P_i$ by repeated doubling of a block, then shift to the specified offset.

**Lemma 4.** Initialize $F=A=0$ and visit the swap indices in increasing order. Update $F$ first, then $A$.

$$F\leftarrow L_i(S\vee F),\qquad A\leftarrow A\vee F. \qquad (7)$$

Repeat from zero in decreasing order. The union of the two final accumulators is the mask $\mathrm{Pre}(S)$ of words with some run ending in $S$.

**Proof.** In the increasing sweep, the updated $F$ records runs beginning at $i$ and continuing at $i-1$ if they continue at all. The term $S$ allows an immediate stop. Induction over the sweep proves this invariant, and $A$ allows every starting index. The reversed order deals with continuation at $i+1$. Lemma 3 supplies the move interpretation whenever both endpoints are valid.

## 5. A certificate for a Grundy class

Let $R_0=V_{d,n}$ and propose a mask $C_g$ for each successive Grundy class. The two operations below use exclusive or, denoted by $\oplus$.

$$C_g=R_g\oplus(R_g\wedge\mathrm{Pre}(C_g)),\quad R_{g+1}=R_g\oplus C_g. \qquad (8)$$

**Lemma 5.** If the first identity in (8) checks through index $k$, then $C_g$ marks exactly the valid words of value $g$ for $0\leq g\leq k$.

**Proof.** Induct on $g$. At the start of the step, $R_g$ marks the valid words with value at least $g$, trivially true at zero. The first identity restricts $C_g$ to $R_g$. To prove its meaning, use a second induction on the integer $x$. Each run reaches a smaller integer. Its endpoint membership in $C_g$ is therefore already correct. On a valid word, (4) and Lemma 4 identify the inverse image with the existence of an option of value $g$. A position of value at least $g$ has value exactly $g$ precisely when this option is absent, by the definition of the minimum excluded value. This proves the class assertion. The second identity deletes this class, giving the next induction hypothesis.

**Proof of Theorem 1.** For $n=14$, `Class0.lean` through `Class10.lean` verify (8) by kernel evaluation, and [Certificate.lean](../lean/Certificate.lean) combines the eleven results. Four bit planes store a code at each position. Code $g+1$ identifies the candidate $C_g$. At both indices below the checked class is $C_{10}$.

| Rows removed | Decimal index | Word, low bit first |
|---|---|---|
| 1 | 268410880 | $0^{13}10\,1^{13}$ |
| 2 | 268390400 | $0^{12}1010\,1^{12}$ |

For each row $j$ in the table the rank at $c$ equals the maximum of zero, $c-14$ and $\lceil(c-14+j)/2\rceil$. In (3) this retains exactly the cells with $a+b\geq j$. The two board equalities are also checked directly in `Result.lean`. Lemma 5 now gives (1).

## 6. Independent calculation and proof scope

A second program uses only the graph. Assign bit $15a+b$ to cell $(a,b)$. Shifting the occupied bits by one or fifteen and intersecting with the board finds all occupied vertices having an incoming arc. The complement within the board gives the possible starts. After each deletion the program recursively considers stopping and extending to any child that is now a source. This calculation permits either child at each stage and does not invoke straightness.

A missing vertex in the penultimate row separates the corresponding consecutive base cells. Lower closure precludes a retained interval spanning this gap. The two portions are independent and their values combine by exclusive or [1, p. 2]. The program checks this optimization against unsplit recursion on every position reached up to height eight. For the two positions in (1) the distinct option values in the graph calculation are

$$j=1:\ \{0,\ldots,9,11,12,15\},\quad j=2:\ \{0,\ldots,9,11,15\}.$$

The graph calculation agrees with the two parity predictions for all tested truncations at heights below fourteen. These additional observations are computational checks. The formally certified results are the two values in (1), the underlying correspondence and class identities, and the resulting contradictions `Pyramid.refute1` and `Pyramid.refute3`. Conjecture 2 about odd symmetric boards remains outside this result.

## 7. Reproduction

See the [study README](../README.md) for the verification commands and memory requirements. The loader converts the supplied bytes to natural-number literals. Each class has its own proof module. Each 27-step sweep is divided into three intervals of nine steps. An elaborator supplies candidate numerals for the two intermediate states and the final mask. Lean checks each interval by kernel reduction. The [composition lemmas](../lean/Stages.lean) connect the intervals to the original recursion and combine the two directions. No hint is assumed correct. Lean checks the class identities for those literals by kernel reduction. Neither the decompression code nor the candidate generator enters the proof as an assumption.

### Reference

[1] S. J. Curran, D. Gray, S. C. Locke and R. M. Low. [Pyramid Nim](https://math.colgate.edu/~integers/wg2/wg2.pdf). INTEGERS 22 (2022), #G2, 1–15. [Conjecture 1, p. 12](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12) and [Definition 9 and Conjecture 3, p. 13](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=13). [DOI 10.5281/zenodo.10999630](https://doi.org/10.5281/zenodo.10999630).
