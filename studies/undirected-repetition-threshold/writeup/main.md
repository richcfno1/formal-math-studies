# The undirected repetition threshold on every alphabet of size at least four

> Technical note for the Lean formalization. The main statement is [`URT.Paper.actual_infimum`](../lean/Threshold.lean). This study has not undergone journal peer review.

**Result.** Currie and Mol determined the undirected repetition threshold up to 21 letters and proposed a formula for all larger alphabets. We prove the formula. For every $k\geq22$ we arrange the letters in groups of length three or four. Fixed letters force a direct match to align with a row, and changing the order of a pair of letters prevents a long match at aligned positions. The pair indices also obstruct reversals. We construct the required orders by sampling binary and ternary digits. Seven short rows use finite certificates. A Lean formalization covers all $k\geq4$, including the previously known range and the real infimum in the definition.

## 1   The threshold and its endpoint

An undirected repetition is a contiguous factor $xyz$ with $x$ nonempty and $z=x$ or $z=x^R$, the reversal of $x$. The gap $y$ may be empty. Write $r=|x|$, $p=|xy|$. Its exponent is $1+r/p$. For real $1<\alpha\leq2$, an $\alpha$-free word has all these exponents strictly below $\alpha$. In an $\alpha^+$-free word equality is allowed. Write $D_k$ for the set of $\alpha$ for which an infinite $\alpha$-free word on $k$ letters exists.

**Theorem 1.** For each integer $k\geq4$, put $A=k-2$ and $\beta=1+1/A$. Then

$$ D_k=(\beta,2],\qquad \mathrm{URT}(k)=\inf D_k=\frac{k-1}{k-2}. \qquad (1) $$

There exists an infinite word whose largest exponent is exactly $\beta$. Thus (1) proves Conjecture 1 of Currie and Mol [1]. Their Theorems 3 and 5 give the general lower bound and equality for $4\leq k\leq21$. Sections 3–8 supply the upper bound for every remaining alphabet.

## 2   A finite obstruction at equality

Number positions from zero. A match of length $r$ at distance $p$ consists of blocks starting at $i$ and $i+p$ that agree directly or in reverse, with $1\leq r\leq p$. The gap has length $p-r$, so all such matches and all the factorizations above correspond. Call a word safe if $Ar\leq p$ for every match. Thus safety means the word is $\beta^+$-free.

**Lemma 2.** The first $k+4$ letters always contain a match with $p\leq Ar$ and $r\leq2$. The length $k+4$ is best possible even without the restriction on $r$.

Suppose there is no such short match. Equal letters are at least $k-1$ positions apart. For $0\leq i\leq4$, let $E_i$ denote equality at positions $i$ and $i+k-1$. Consecutive events cannot both hold, since that would give a direct match of length two at distance $k-1\leq2A$.

For $0\leq i\leq2$ at least one of $E_i,E_{i+2}$ holds. Otherwise the $k$ letters from $i$ are distinct. The next letter must be one of the first two, and the one after that must be one of the first three. The third choice is excluded by failure of $E_{i+2}$. The two new letters are distinct and repeat the initial pair in some order at distance $k\leq2A$. This proves the assertion. If $E_i$ fails for $i=0$ or $1$, it forces $E_{i+2}$, rules out $E_{i+1}$ and forces $E_{i+3}$. Hence $E_0$ and $E_1$ must both hold, a contradiction.

For sharpness take $0,1,\ldots,k-2$ followed by $0,k-1,1,3$, replacing the final $3$ by $0$ at $k=4$. Equal-position pairs are $(0,k-1),(1,k+1),(3,k+2)$ and additionally $(0,6)$ at four letters. All distances exceed $A$. No two pairs advance together by one. Opposite unit steps occur only for $(0,6),(1,5)$ at four letters. These give $p=5>2A$ and cannot extend to a third pair. The sharp length for $k\geq5$ also appears in Arevalo [2].

## 3   A row with two different cycles

Assume $k\geq22$. Write $A=3n+d$ with $0\leq d\leq2$, so $n\geq6$, and set $R=n+1$. Let $E$ consist of the first $d$ entries of $(1,4)$. Use $R$ disjoint pairs of active letters $(2v,2v+1)$, then $n$ distinct fixed letters $F_u$ and $d$ more fixed letters $G_u$ for $u\in E$. This uses $2R+n+d=k$ letters.

For each group number $t\geq0$ put $u=t\bmod n$ and $v=t\bmod R$. The group is $X_t F_u Y_t$, with $G_u$ appended if $u\in E$. Its active letters $X_t,Y_t$ are pair $v$ in increasing or decreasing order according as the following bit is zero or one. Here $e(u)$ counts members of $E$ below $u$.

$$ \theta(t)=(u+e(u)+b(t))\bmod 2. \qquad (2) $$

For $k=22$ we have $n=6$, $d=2$ and $R=7$. With fixed letters $14$ through $19$ and extra letters $20,21$, the order bits of Sections 6 and 8 give the following groups. Each row contains 20 letters. At any given column the pair index decreases by one modulo seven between rows, while the fixed letters remain unchanged.

| Row | $u=0$ | $u=1$ | $u=2$ | $u=3$ | $u=4$ | $u=5$ |
|---|---|---|---|---|---|---|
| 0 | 0 14 1 | 3 15 2 20 | 5 16 4 | 6 17 7 | 9 18 8 21 | 11 19 10 |
| 1 | 13 14 12 | 1 15 0 20 | 3 16 2 | 4 17 5 | 7 18 6 21 | 9 19 8 |

In general, group $t$ starts at

$$ S(t)=3t+d\lfloor t/n\rfloor+e(u),\qquad S(t+nq)=S(t)+Aq. \qquad (3) $$

The choice of $b$ will preserve the order from $t$ to $t+R$ at groups with a fourth letter. This prevents a short reversal across that fourth letter. We also need the order to change somewhere in each sufficiently long comparison between aligned rows.

## 4   Two conditions on the bits

For every $t\geq0$ require $b(t+R)=b(t)$ whenever $t\bmod n\ne n-1$. Also, for every positive integer $s$, require a $j$ such that

$$ 0\leq j<L(s),\quad b(t+j)\ne b(t+j+nRs), \qquad (4) $$

$$ L(s)=\max\{2s+1,\lceil Rs/4\rceil\}. \qquad (5) $$

The first condition and (2) imply that, except in the last column, the order changes after $R$ groups exactly when the starting group has three letters. Indeed $u$ increases by one and $e$ increases precisely at an extra letter. The second condition compares groups of the same $u,v$, so it forces different orders.

**Lemma 3.** An interval of $Rs+1$ consecutive letters meets an active position in each of $L(s)$ consecutive groups.

Put $l=L(s)$. We first prove

$$ S(t+l)-S(t)\leq Rs+3. \qquad (6) $$

If $l=\lceil Rs/4\rceil$, use the maximum length four. If $l=2s+1$, the extra letters are separated by at least three groups, including across a row boundary. At most $s$ occur in these $2s+1$ groups. Their total length is at most $7s+3\leq Rs+3$.

Suppose the interval starts in group $t$, no later than $Y_t$. It sees an active letter of this group and reaches $X_{t+l-1}$, since the last group in (6) contributes at least three letters. Otherwise it starts at $S(t)+3$ and reaches $X_{t+l}$. This gives the assertion in both cases.

**Single letters.** Copies of a fixed letter are separated by a positive multiple of $A$. Equal active letters must be at least $R$ groups apart. The first $n$ groups have length $A$ and the next has length at least three. Even allowing for the two active offsets, the distance is at least $A+1$.

## 5   Direct and reversed comparisons

**Direct matches.** For $r\geq2$ there is an active letter. If there is also a fixed letter, (3) gives $p=Aq$. The active position then moves by $nq$ groups with unchanged offset. Its pair index forces $R\mid nq$, hence $q=Rs$ for $s>0$. A violation $p<Ar$ would give $r\geq Rs+1$. By Lemma 3 and (4) at least one matched active letter changes, a contradiction.

Without a fixed letter we have exactly $Y_t X_{t+1}$ from a three-letter group and its successor. Another occurrence must be a positive multiple of $R$ groups later. Under $p<2A$ it can be only $R$ groups later. Both orders would agree. The first changes unless $u=n-1$, in which case the second changes because column zero has three letters.

**Reverse matches.** Any six consecutive letters contain $Y_t$ and $X_{t+1}$ in that order for some $t$. If the interval begins at an extra letter, use the following group. In reverse, their copies would belong to groups $a\leq c$ with $c-a\leq3$, as their positions differ by at most five. But $c-a\equiv-1\pmod{R}$ and $R\geq7$. Thus $r\leq5$.

Suppose $2\leq r\leq5$ and $p<Ar$. Compare the first pair with its reverse at distance $p+r-2$. Two adjacent active letters cannot reverse by the same residue argument. Otherwise the matching fixed letters have distance $qA\leq5A+5$, so $1\leq q\leq5$. At $F_u$ both neighbors are in one group. Matching opposite neighbors forces $R\mid q$, impossible.

At $G_u$ the neighbors are $Y_t,X_{t+1}$. Their group indices on the two sides are $t+a,t+nq+c$ with $\{a,c\}=\{0,1\}$. Equality forces $a+q\equiv c\pmod{R}$. Only $q=1,a=0,c=1$ survives. Yet $Y_t\ne X_{t+R}$ since the order is preserved at an extra letter. Together with the single-letter bound this proves safety.

## 6   The phase and the ternary digit

We construct the bits in (4). Define a phase at each group by

$$ z(t)=\left\lfloor\frac{\lfloor t/n\rfloor+n-(t\bmod n)}{R}\right\rfloor. \qquad (7) $$

When $u<n-1$, advancing $R$ increases both the quotient and the residue modulo $n$ by one. Thus $z$ stays constant. Advancing $nRs$ preserves $u,v$ and increases $z$ by $s$. We can therefore use functions of $v,z$ alone.

Fix $T=2^m$. We reserve $v=0$ for displacements divisible by $T$. In that residue class put $b(t)=f(z(t))$, where $f(0)=0$ and the least significant nonzero ternary digit of a positive integer determines its bit by

$$ f(3x)=f(x),\qquad f(3x+1)=0,\qquad f(3x+2)=1. \qquad (8) $$

**Lemma 4.** For $a>0$, every interval of $3a$ consecutive phases contains $x$ with $f(x)\ne f(x+Ta)$.

If $3$ does not divide $a$, the shift takes residue one to two or two to one modulo three. One of the first three phases works. If $a=3h$, let $3y$ be the first multiple of three in the interval. Inductively choose $0\leq j<3h$ distinguishing $y+j$ from $y+j+Th$. The offset of $3(y+j)$ is at most $2+3(3h-1)=3a-1$. Now apply (8).

Take $s=Ta$. Either $3nR\leq2T$ or $12n\leq T$ implies $L(s)\geq3anR$ by (5). From any starting group $t$, find the first zero residue at $t+c$ with $0\leq c<R$. The groups $t+c+nRj$ for $0\leq j<3a$ are all within this window. Their phases run through consecutive integers. Lemma 4 proves (4) for these displacements.

## 7   A binary digit schedule for wide rows

For $n\geq13$ set $m=2\lfloor n/4\rfloor+2$. Then $T=2^m\geq12n$. Indeed $2^{2j+2}\geq12(4j+3)$ for $j\geq3$, since it starts with $256\geq180$ and the left side quadruples at each step. We may therefore use Section 6 at $v=0$.

For $1\leq v\leq n$, take $b(t)$ to be digit $h(v)$ of $z(t)$ in base two, numbering from the least significant digit, starting at zero. The schedule is

$$ (h(4j+1),h(4j+2),h(4j+3),h(4j+4))=(0,1,2+2j,3+2j). \qquad (9) $$

Use only entries whose indices are at most $n$. If $T$ does not divide $s$, write $s=2^a(2w+1)$ with $0\leq a<m$. Adding $s$ changes digit $a$ of every phase, because the quotient upon division by $2^a$ increases by an odd number. It suffices to see one copy of this digit in every window of $L(s)$ groups.

**Digit zero.** The positions $1,5,9,\ldots$ have gaps four, except for the return across residue zero, whose gap is at most five. For $R=14,15,16$ this last gap is two, three and four respectively. Thus $\lceil R/4\rceil$ positions always suffice.

**Digit one.** The positions $2,6,10,\ldots$ have cyclic gaps at most six. Here $s\geq2$ gives $L(s)\geq\lceil R/2\rceil\geq7$.

**Higher digits.** For even $a\geq2$ take $v=2a-1$, and for odd $a\geq3$ take $v=2a-2$. These entries are present by the choice of $m$. We have $s\geq4$, so $L(s)\geq R$. A possible extra digit in a truncated last block causes no problem. This proves (4) and the step condition follows from (7).

## 8   Seven finite certificates for shorter rows

For $6\leq n\leq12$, use the following table. At $v>0$, $b(t)$ is the parity of the number of ones in the bitwise intersection of $z(t)$ with the decimal mask $M_v$. At $v=0$ use (8).

| $n$ | $m$ | $M_1,\ldots,M_n$ |
|---|---|---|
| 6 | 6 | 1, 2, 7, 50, 13, 47 |
| 7 | 7 | 23, 21, 7, 118, 57, 11, 1 |
| 8 | 7 | 1, 85, 19, 23, 25, 49, 1, 3 |
| 9 | 7 | 1, 3, 126, 121, 13, 47, 2, 1, 64 |
| 10 | 7 | 1, 3, 41, 39, 29, 1, 3, 32, 1, 64 |
| 11 | 8 | 1, 129, 79, 70, 203, 225, 35, 2, 177, 1, 2 |
| 12 | 8 | 255, 255, 253, 255, 255, 253, 93, 63, 121, 205, 47, 1 |

Each row satisfies one of the size conditions in Section 6. Replace the zero column temporarily by zero to form a word $w$ of period $P=nRT$. Indeed (7) increases by $T$ across this period and every mask is below $T$. For each $1\leq h<T$ form the cyclic set

$$ B_h=\{i<P:i\bmod R\ne0,\ w_i\ne w_{(i+nRh)\bmod P}\}. \qquad (10) $$

For all seven rows each cyclic interval of length $L(h)$ meets $B_h$. This finite calculation can be repeated by computing the maximum gap between consecutive elements of each set, including the return gap. The Lean check uses a doubled bit vector and unions of translates by offsets from zero to $L(h)-1$. It verifies the step condition separately.

For arbitrary $s$ with $h=s\bmod T>0$, the comparison in (10) is unchanged and $L(s)\geq L(h)$. Restoring (8) leaves these witnesses intact. Sections 4–8 now prove the upper bound for all $k\geq22$.

## 9   The known range from four to twenty-one

For completeness we formalize the small alphabets without assuming a theorem from the literature. We give the reduction here. The substitutions and the reversal marker come from [1, Lemma 4 and Theorem 5]. We give details in [the proof guide](proof-guide.md#small-alphabets).

Use the two binary images of $f$ and the two ternary images of $g$ specified for $k$ in [1, p. 9 of the author version]. Write $L,D$ for their respective widths and $V=f^\omega(1)$, $U=g(V)$. Starting with the identity list on $0,\ldots,k-1$, form a permutation $S_i$ before reading digit $U_i$. Move the letter in slot $U_i-1$ to the end. Slot numbers start at zero. For $Y_i=S_i(2)$ we have

$$ Y_{i+j}=S_i(2+j)\ \ (0\leq j<A),\qquad Y_{i+A}=S_i(U_i-1). \qquad (11) $$

We use $Y$ for existence. The checked construction also includes the initial letter $1$ of the authors' word. Every prefix of $V$ reappears after a $1$, by iterating $f^2$ on an occurrence of $11$ and using the last letters of the images. Since $g(1)$ ends in a digit different from $3$, the preceding output is slot one of the new state. Thus every prefix of $1Y$ occurs in $Y$ up to relabelling.

**A state return.** Let $K(i,P,H)$ mean that the states at $Di,D(i+P)$ agree and the length-$H$ blocks of $V$ at $i,i+P$ agree. The two morphisms have distinct final letters within each pair of images. For each, a factor of one image length determines its phase, as checked on all pairs of images. Thus a match of at least that length aligns image boundaries. Reading the last letters, including that of the first partial image, gives at least the quotient of the length by the width, rounded down.

## 10   Descent for direct matches

Let $\sigma$ be the product of slot permutations along a digit word. A permutation $\phi$ verified on the two binary letters $a$ satisfies

$$ \sigma(g(a))\circ\phi=\phi\circ\sigma(g(f(a))). \qquad (12) $$

Multiplication over a prefix yields $S_{Di}\circ\phi=\phi\circ S_{DLi}$. To go back to a boundary, cancel the identical initial transitions of the first matched images. With the phase test this shows that $K(i,P,H)$ for $H\geq L$ implies $L\mid P$ and $K(\lfloor i/L\rfloor,P/L,\lfloor H/L\rfloor)$.

Put $B=k+DL$ and $b=D+\lceil(k-1)/L\rceil$. The data give $D\leq b\leq k$ and $B\leq Lb+1$. For $P,H>0$ we prove by induction on $P$ that

$$ K(i,P,H)\ \Longrightarrow\ A(DH+b)\leq DP. \qquad (13) $$

For $H\geq L$, use descent and $DH+b\leq L(D\lfloor H/L\rfloor+b)$. For $H<L$, failure implies $p=DP<AB$. Equal states and digits give a match in $Y$ of length $DH+A$. The finite bound of Section 11 excludes it.

Now suppose $Y$ has a direct match of length $r\geq B$. By (11) equality at distance $A$ detects digit $3$. Since $33$ is absent, one of the first two positions is a non-$3$ in both copies. After that step slot one holds the letter just seen. The next $A$ outputs determine slots two through $k-1$, leaving one forced letter. From equal states, (11) recovers at least $r-k$ equal digits. Descent through $g$ and then $f$ gives $K$ with period $p/(DL)$ and length $H'=\lfloor(r-k)/(DL)\rfloor$. Since $r\leq DLH'+B-1\leq L(DH'+b)$, (13) gives $Ar\leq p$. If $r<B$, any violation has $p<AB$.

## 11   Finite tests in the small range

**Direct test.** For $0<p<AB$ exclude direct matches of length $1+C(p)$, initially taking $C(p)=\lfloor p/A\rfloor$. When $D\mid p$ and $A<b$, reduce this cap to its minimum with

$$ D\left(\left\lfloor\frac{\max(p-Ab,0)}{DA}\right\rfloor+1\right)+A-1. \qquad (14) $$

For a failure of (13) with $A\geq b$, we have $1+C(p)\leq DH+A$. For $A<b$, use $\max(p-Ab,0)<DAH$ in (14) to reach the same bound. This proves the base step and excludes short direct violations.

**Reverse test.** The checked digits avoid $33$ and $3\,?\,2$. Every $N$ consecutive digits contain $1231$, for a certified $N\leq B-k$. At a marker starting at $i$, (11) gives $Y_i=Y_{i+k-1}$ and $Y_{i+2}=Y_{i+k}$. If the length-$k+2$ factor occurred reversed at $x$, the second equality would give $U_{x+1}=3$. Then $U_{x+2}\ne3$ and the first equality forces $U_{x+3}=2$, a contradiction. Thus $r<k+N$.

For a reverse violation the gap $a=p-r$ is below $(k-3)(k+N)$. Keeping the innermost $1+\lfloor a/(k-3)\rfloor$ letters on each side preserves a violation. The certificates exclude these pairs for every such gap.

**Coverage.** The data choose a seed containing all possible factors of $V$ of length $c=2$ or $3$. They verify $DL^2+(k-1)B\leq cDL^2$. Hence the needed windows fit inside the image of the seed under $g f^2$ at the corresponding offset. States at their starts differ only by relabelling. Bit masks of letter colours rule out the equalities. Every detected colour difference proves a letter difference. This completes the proof in the small range.

## 12   The real infimum and the formal proof

Lemma 2 forces an exponent at least $\beta$ in every infinite word. Sections 3–11 give a safe infinite word for each $k\geq4$. In that word all exponents are at most $\beta$, so one equals $\beta$. The same word is $\alpha$-free for every $\beta<\alpha\leq2$. No word is $\alpha$-free for $1<\alpha\leq\beta$. Since $1<\beta<2$, the infimum of this nonempty interval is $\beta$, proving Theorem 1.

**Matching the definition.** In [`URT/Literal.lean`](../lean/URT/Literal.lean), `from_pair` and `to_pair` translate in both directions between matches and a list concatenation at an arbitrary offset. The reverse block uses `List.reverse`. In [`Endpoint.lean`](../lean/Endpoint.lean), `safe_iff` proves equivalence to the real exponent bound. The final statement `URT.Paper.actual_infimum` in [`Threshold.lean`](../lean/Threshold.lean) expands the set under the real infimum. The separate theorem `URT.Paper.endpoint` supplies equality in a witness word.

**Verification.** The finite data are checked by kernel reduction. The proof of `URT.large_upper` quantifies over every integer $k\geq22$. Reports of separate computations above 21, including a proposed solution at 22, appear in [3]. Our contribution is a construction for the full unbounded range.

### Reproducing the finite checks

From the study directory, run the following commands with Python 3.10 or later without optimization.

```text
python -B scripts/certificates/small.py --check
python -B scripts/clocks.py --check
python -B scripts/independent.py --length 5500 --last 83
```

The [substitution generator](../scripts/certificates/small.py) checks the 18 source modules for alphabet sizes 4 through 21 against the substitutions of Currie and Mol. The [clock generator](../scripts/clocks.py) checks the seven finite tables for row sizes 6 through 12. Both compare in memory by default. Replacing `--check` with `--write` regenerates their respective Lean modules as UTF-8 with LF line endings.

The [independent test](../scripts/independent.py) recomputes the cyclic gap conditions and compares literal substrings of finite prefixes, allowing reversed copies. The displayed run tests alphabet sizes 4 through 83. For a shorter run use `--length 140 --last 40`. These finite tests supplement the universal proof. Detailed arguments for the individual components are in the [proof guide](proof-guide.md).

### References

[1] J. D. Currie and L. Mol. [The undirected repetition threshold and undirected pattern avoidance](https://doi.org/10.1016/j.tcs.2021.03.010). Theoretical Computer Science 866 (2021), 56–69. [Author version, Conjecture 1](https://arxiv.org/pdf/2006.07474#page=3).

[2] F. Arevalo. [A sharp extremal length for undirected repetition thresholds](https://fabianarevalo.com/undirected-thresholds). Computational research note, 18 August 2026. Cited for the finite length in Section 2.

[3] @woshuajolk. [Jig problem 3, Currie–Mol Conjecture 1](https://jig.so/p/3). Public computational records, August 2026.
