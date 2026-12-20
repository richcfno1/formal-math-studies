# Intermediate Circular Repetition Thresholds (Technical Notes)

> Informal technical exposition accompanying the open-source Lean 4 code under `../lean/`. This is not a peer-reviewed paper or formal publication.

[Study README](../README.md) · [Lean main theorems](../lean/Repetition.lean) · [Axiom & definition audit](../lean/Audit.lean)

**Overview.** We determine the least exponent bound attainable at every sufficiently large circumference on an alphabet of size $n \ge 2$. The value is $7/3$ for two letters and the ordinary repetition threshold for every larger alphabet. The endpoint is attained when equality is allowed. Two constructions control the lengths. For four to fifty letters a binary substitution admits sparse, individually chosen extensions. For larger alphabets a single insertion changes a permutation, and two ways to restore it allow consecutive numbers of insertions. These notes outline the proof structure; the accompanying Lean 4 development under `../lean/` supplies all local estimates, finite certificates, and formal proofs.

## 1. The Theorem

A circular word on $n$ letters is the class of a finite word under rotations $uv \mapsto vu$. Its factors are the contiguous factors of those rotations, including a full turn. A positive integer $p$ is a period of $x$ if $x_i = x_{i+p}$ whenever both positions belong to $x$. The exponent of a nonempty factor is its length divided by its least positive period. Write $E(W)$ for the largest such exponent and $\mathcal{C}_n(L)$ for the set of circular words of length $L$ on this alphabet. Define

$$\mathrm{CRT}_I(n) = \inf\bigl\{\beta \in \mathbb{R} : \beta > 1,\ \exists N\ \forall L > N\ \exists W \in \mathcal{C}_n(L),\ E(W) < \beta\bigr\}.$$

Requiring arbitrarily large lengths gives $\mathrm{CRT}_W(n)$. Using linear words of arbitrarily large lengths gives $\mathrm{RT}(n)$.

**Theorem (`Repetition.all_alphabets`, `Repetition.strict_iff`, `Repetition.sharp_endpoint`, `Repetition.same_three`, `Repetition.currie_mol_rampersad`).** For every $n \ge 2$, the set in the infimum is $(\alpha_n, \infty)$, where

$$\alpha_n = \begin{cases} 7/3 & n = 2,\\ 7/4 & n = 3,\\ 7/5 & n = 4,\\ n/(n-1) & n \ge 5. \end{cases}$$

Moreover, for each fixed $n$ there is one $N$ such that every $L > N$ admits a circle with $E(W) \le \alpha_n$ (`Repetition.every_sufficiently_large_length`). For $n \ge 3$ we get

$$\mathrm{CRT}_I(n) = \mathrm{CRT}_W(n) = \mathrm{RT}(n) = \alpha_n.$$

The equality for $n \ge 4$ is the conjecture of [Currie, Mol and Rampersad, Section 1](https://doi.org/10.37236/7985) ([arXiv:1803.08145, p. 3](https://arxiv.org/pdf/1803.08145#page=3)), restated for $n \ge 4$ as Conjecture 1 by [Mol and Rampersad](https://doi.org/10.1051/ita/2020006) ([arXiv:1912.11388, p. 4](https://arxiv.org/pdf/1912.11388#page=4)). The first paper credits Aberkane and Currie for the binary value and proves the ternary case; both are included in the formalization.

## 2. The Obstruction

For $n \ge 5$ consider $n + 2$ consecutive letters. A repeated letter at distance $p < n$ gives exponent at least $(p + 1)/p \ge \alpha_n$. Otherwise every length-$n$ window is a permutation. Its departing letter must reappear at the next step, giving period $n$ and exponent at least $(n + 2)/n$.

For [three](../lean/Circular/Small3Lower.lean) and [four](../lean/Circular/Four.lean) letters the analogous obstruction holds at lengths 39 and 122. Normalize two or three adjacent distinct letters respectively, since a closer repetition already suffices. Extend by each letter and prune a branch when a factor of period $p$ reaches length $\lceil \alpha_n p \rceil$. The verified search trees exhaust all branches. For example, four letters require testing only periods $1, 2, 3, 4, 8, 9, 10, 21, 30, 34, 81$ in the [prefix search](../lean/Circular/FourCount.lean).

For [two letters](../lean/Intermediate/BinaryLower.lean), suppose a circle of odd length at least seven has $E(W) < 7/3$. In a sliding window $abcdefg$ consider $b = c$ or $d = e$. Its truth value must alternate. Two successive false values give an alternating five-letter factor. Two true values give a triple of equal letters or force period three in the whole window. All are forbidden, and alternation cannot close around an odd circle.

## 3. Endpoint Constructions for Two and Three Letters

A violation of the bound $1 + \lambda$ requires equal readings of length $t(p) = \lfloor \lambda p \rfloor + 1$ at distance $p$, with $p + t(p) \le L$. It suffices to test all positive periods since the least period maximizes the quotient. When a construction excludes matches for all $0 < p < L$, exchanging the readings permits restricting to $2p \le L$.

**Binary.** For $L \ge 512$ join a Thue–Morse factor of length $L - 9$ to `100100110` or its complement. The body contains no overlap, a factor of length $2p + 1$ with period $p$. The bridge starts with a seven-letter overlap of period three. [Certificates](../lean/Intermediate/BinaryCert.lean) for each residue modulo 256 choose cuts in the eighth substitution iterates and exclude crossing violations for $p \le 26$. For $p \ge 27$, $t(p) \ge p + 10$. A match starting in the bridge leaves an overlap after skipping at most nine comparisons, since $7p < 3L$ ensures that $2p + 1$ letters fit in the body. A match starting in the body either contains an overlap there or copies the seven-letter marker into it. The [binary construction](../lean/Intermediate/Binary.lean) rules out both.

**Ternary.** Check [809 circles](../lean/Intermediate/TernarySeeds.lean) for $23 \le L < 832$. Above this range write $L = 19m + 4z$ with $z = 5L \bmod 19$, so $0 \le z \le 18$ and $40 \le m < L$. Apply the two substitutions of [Currie, Mol and Rampersad, §3](https://doi.org/10.37236/7985), using length 23 for the first $z$ letters and 19 elsewhere. Four consecutive blocks suffice to check $p < 30$. Longer matches contain a recognizable boundary, detected by a seven-letter suffix or a twelve-letter prefix. Since $19(m - z) > 23z$, the shorter arc between long blocks cannot traverse the entire short run. The [alignment argument](../lean/Intermediate/TernaryLong.lean) therefore recovers a forbidden match in the parent, completing induction.

## 4. Four to Fifty Letters

Put $a = n - 1$ and $\lambda = \alpha_n - 1$. In a [Pansiot encoding](https://doi.org/10.1016/0166-218X%2884%2990006-4), emit the first letter of a permutation of the alphabet and rotate the first $a$ slots for bit zero or all slots for bit one. A run of $a$ outputs determines the permutation by exclusion. Each further output recovers one bit.

For each alphabet a [certificate](../lean/Intermediate/Data) gives blocks $X, Y, Z$ of lengths $q, q, q + 1$. Both $X$ and $Z$ encode zero, and $Y$ encodes one. Their actions on slots are conjugate by the same permutation to their respective one-bit actions. Thus either choice for zero preserves closure.

On a parent circle of length $m$ the inductive invariant forbids a length-$t(p)$ match in its periodic extension for every $0 < p < m$, even if $p + t(p) > m$. Each certificate verifies this stronger property on its seed.

**Choosing the length.** The parent code avoids `00` and `111`. Let $z(i)$ be the first zero at or after $i$, at most two steps away. For a parent of length $m$, choose $k \ge 0$ with $(H + 2)k \le m$, where $H$ is the certified context length. Place boundaries at

$$B(i) = qi + \lfloor z(i)k / m \rfloor.$$

Since $z(i + m) = z(i) + m$, we have $B(i + m) = B(i) + qm + k$. The floor increases only at zeros and at most once per $H$ steps, including across the join. Each increase selects $Z$. The [resulting plan](../lean/Intermediate/Plan.lean) has length $M = qm + k$ and $-1 \le B(i) - Mi/m \le 2$.

**Preservation.** In each of $XY, YX, YY, YZ, ZY$, no occurrence of `00` or `111` starts inside the first block. A whole code block found there must start at its boundary and coincide with it. Put $S = \lceil (a + 2q + 1)/\lambda \rceil$. For $p \ge S$, equal readings recover at least $2(q + 1)$ matching bits. This aligns complete blocks at a parent distance $D$. The boundary estimate gives $MD/m \le p + 3$. To recover the parent letter at offset $j \le \lfloor \lambda D \rfloor$, advance $\ell = \max(0, j + 1 - a)$ blocks, then read slot $j - \ell$. When $\ell > 0$ the distance advanced is at most $M\ell/m + 3 \le \lambda p + 6 - 2q$, since $M(a - 1)/m \ge 2q$. The first boundary costs at most $q + 1$ letters and $q \ge a + 10$, so the two states are still recoverable. Cancelling the common conjugating permutation gives a [forbidden parent match](../lean/Intermediate/Compression.lean).

For $n \le 16$ the finite tests cover all smaller shifts. For $n \ge 17$ they cover $p < a(a - 1)$, and [slot displacement](../lean/Intermediate/Medium.lean) excludes the remaining shifts below $S$ by checking possible block offsets. Each short test uses an $H$-block context containing at most one $Z$. Every allowed parent context is read inside one of the five pairs above, starting in its first block. This condition propagates because $H \le q$. Bit masks certify a mismatch at every required start.

**Covering all lengths.** Enlarge a verified seed to length $b \ge q(H + 2)$ using $k = 0$. After $j$ steps every integer in $[bq^j, (b + j)q^j]$ occurs. For the next offset $t \le (j + 1)q^{j + 1}$ take $s = \min(jq^j, \lfloor t/q \rfloor)$ and $k = t - qs \le q^{j + 1}$. The parent of length $bq^j + s$ permits this choice. The [intervals overlap](../lean/Intermediate/Lengths.lean) for $j \ge bq$. For example, the [four-letter certificate](../lean/Intermediate/Data/V4.lean) uses $q = 72$ and $H = 9$. From length $576$ it supplies every length from $41472$ to $41524$.

## 5. At Least Fifty-One Letters

The rows and groups of six draw on [Carpi](https://doi.org/10.1016/j.tcs.2007.06.001) and [Currie and Rampersad](https://doi.org/10.1051/ita/2009017). Set $A = n - 1$, $h = \lfloor n/2 \rfloor + 1$ and $B = Ah$. A batch reads $h$ rows in descending column order. In row $j$ use slot $x$ for odd columns and $\min(A, (x + 2j) \bmod 2h)$ for even columns. A permutation labels the slots. At each batch boundary a mask advances selected disjoint four-cycles $(6u + 2, 6u + 3, 6u + 5, 6u + 4)$, where $0 \le u < \lfloor (A - 2)/6 \rfloor$.

**Closing the circle.** Group $Q$ batches into a tile of ordinary length $P = QB$. The [schedule for $A < 240$](../lean/Intermediate/IGridScheduleMini.lean) provides $Q \ge 64A$ divisible by 32. The [other schedule](../lean/Intermediate/IGridSchedule.lean) provides $Q \ge 128A$ divisible by 16. Ordinary tiles restore the permutation. Two special tiles insert one letter each. Set $e = A - 6\lfloor (A - 2)/6 \rfloor$ and $c = A + (n \bmod 2) - \mathbf{1}_{e \ge 4}$. The first tile induces a modified cyclic decrement $\pi$. The second omits one advance in group 5, inducing $\rho$. The proofs for [large](../lean/Intermediate/IGridClosurePerm.lean) and [smaller](../lean/Intermediate/IGridMiniCircuit.lean) widths give $\pi^c = \rho^{c - 1} = \mathrm{id}$ independently of the symbols.

For $L \ge (c(c - 1) + P)(P + 1)$ choose $f \equiv L \pmod P$ in $[c(c - 1), c(c - 1) + P)$. Writing $f = (c - 1)q + v$ with $0 \le v < c - 1$ gives $f = cv + (c - 1)(q - v)$. Use these [closed runs](../lean/Intermediate/IGridClosure.lean) and fill the remaining length with ordinary tiles.

**Preventing repetitions.** The masks encode one symbol per $b = 16$ batches for $A < 240$ and per $b = 8$ otherwise. Each tile encodes an even number of symbols since $2b$ divides $Q$. Take a linear prefix over $2A + 1$ letters with exponent bound $1 + 1/(2A)$ from the auxiliary [row construction](../lean/Circular/GridUpper.lean). Tag its halves differently. A [symbol match](../lean/Intermediate/IGridTokenSource.lean) of length $z$ at a nonzero shift $d$ smaller than the symbol period satisfies $2Az \le d$, since the shorter comparison cannot wrap past the tags.

For shifts $p \ge 50AB$ or $64AB$ respectively, comparing letters $A$ positions apart identifies batch ends and their masks. In the mismatch sequence, ones at offsets $0, 1, 3, 4$ following a gap of more than $2A$ between such patterns mark a fixed position relative to each batch end. A mask entry that pauses every sixteen steps forces the translated batch indices to differ by a multiple of sixteen. A match of length $t = \lfloor p/A \rfloor + 1$ therefore aligns $z = \lfloor t/(2bB) \rfloor + 1$ symbols, forcing $2AbBz \le bBd \le p < At < 2AbBz$.

For smaller shifts the two windows together span less than a tile and meet at most one insertion. In ordinary stretches, fixed columns and scheduled advances bound the match. Set $C = 46$ for $A < 128$ and $C = 42$ otherwise. For $p \ge CA$ at an insertion the match splits into a same-side segment, a crossing segment and at most six exceptional positions. Columns $6u + 1$ force the old slot $6u$ across the insertion, bounding the crossing segment because the old even slot changes one row later. For $p < CA$, [local comparisons](../lean/Intermediate/IGridMiniSeamBound.lean) exhaust widths 50 through 127. For $A \ge 134$ deleting six unused columns preserves any surviving short comparison, reducing to the [checked widths 128 through 133](../lean/Intermediate/IGridSeamShort.lean). The [two schedules](../lean/Intermediate/IGridAll.lean) together cover the entire range.

## 6. Taking the Infimum

The constructions admit every strict bound $\beta > \alpha_n$ at every sufficiently large length. The obstructions exclude every $\beta \le \alpha_n$ at unboundedly many lengths. Thus the admissible set is exactly the claimed open interval, with real infimum $\alpha_n$. For $n \ge 3$ the obstruction already holds for all sufficiently long linear words. Cutting the constructed circles therefore gives the same interval for both weak circular and ordinary bounds. For two letters, [binary doubling](../lean/Circular/Small2.lean) yields arbitrarily long circles with all exponents at most two. Every binary word of length four contains a square. Hence $\mathrm{CRT}_W(2) = \mathrm{RT}(2) = 2$. The cutoffs above are sufficient and need not be minimal.

## 7. Formalization & Verification Notes

The [definitions](../lean/Repetition/Definitions.lean) take real infima over [finite words](../lean/Repetition/FiniteWords.lean). The proof of [`Repetition.intermediate_threshold`](../lean/Repetition/Intermediate.lean) uses the construction and the lower bounds directly. The [corollaries](../lean/Repetition.lean) recover the three-way equality (`Repetition.same_three`, `Repetition.currie_mol_rampersad`) and the binary exception (`Repetition.binary`). [Audit.lean](../lean/Audit.lean) prints the core definitions, checks the expanded statement with the length quantifiers visible, and audits transitive axiom dependencies (`propext`, `Classical.choice`, `Quot.sound`). All finite certificates are Lean source files. Verification does not require running any external search program; see [../verification/verification.txt](../verification/verification.txt) and [../verification/audit.txt](../verification/audit.txt). The strong circular threshold $\mathrm{CRT}_S(n)$ and minimal cutoffs remain outside the scope of this formalization.
