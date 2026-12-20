# Exponential growth of threshold languages on five or more letters

**Overview.** For each alphabet size $n\geq5$ we give a positive integer $D$ such that at least $2^{\lfloor N/D\rfloor}$ words of every length $N$ avoid all factors of exponent greater than $n/(n-1)$. This proves Ochem’s Conjecture 4.4. On small alphabets we vary where a longer code block occurs. On large alphabets two groups of columns suffice to carry one independent bit per pair of batches. A Lean 4 proof verifies the constructions and the injectivity of both encodings.

## 1   The counting problem

Put $a=n-1$. A positive period $p$ of a word of length $r$ gives equal letters at positions $j$ and $j+p$ whenever $0\leq j<r-p$. The exponent of a nonempty word is its length divided by its least period. We count linear words in which every nonempty contiguous factor has exponent at most $n/a$. Equivalently, no two positions at distance $p>0$ begin equal strings of length

$$ t(p)=\lfloor p/a\rfloor+1. \qquad (1) $$

Indeed an excessive factor of period $p$ has at least this many matching letters. Conversely a match gives a factor of length $p+t(p)$, whose least period is at most $p$.

**Theorem.** Let $F_n(N)$ count these words. For every $n\geq5$ there is an integer $D>0$, independent of $N$, such that

$$ F_n(N)\geq 2^{\lfloor N/D\rfloor}\qquad(N\geq0). \qquad (2) $$

Thus the lower exponential growth rate is at least $2^{1/D}>1$. The rate exists by submultiplicativity, since a word is determined by its prefix and remaining suffix. The precise limit conjectured in [7] as $n$ tends to infinity is a separate question.

Ochem [1] asked for exponential growth on every such alphabet. Currie, Mol and Rampersad [2] proved the cases $n\geq27$ and listed eight even cases between 12 and 26 still unresolved there. Bui and Rosenfeld [3] report six outstanding cases. Tunev [4] proposes constructions for even sizes and identifies unfinished checks. Climenhaga [8, Section 2.2.2] still lists all eight even cases in 2026. We treat the full range directly.

## 2   A bit in a variable block boundary

Assume $5\leq n\leq44$. An auxiliary circular binary word of length $m$ serves as the parent. Its zeros are isolated and no three ones are consecutive. Replace a one by a block $Y$ of length $q$, and a zero by $X$ of length $q$ or $Z$ of length $q+1$. Sections 3 and 4 justify the following rules for our specific parents and blocks. Here $H$ is a positive integer depending on $n$.

We may take the parent length to be any sufficiently large integer. Use $K$ longer blocks at distances at least $H$ in parent positions, including across the join. Let $B(i)$ be the starting position of block $i$ in the binary child and $M=qm+K$. If $B(0)=0$ and

$$ -1\leq B(i)-Mi/m\leq 2,\qquad B(i+m)=B(i)+M, \qquad (3) $$

then the decoded child has no match (1) for $0<p<M$. We can recover its block boundaries from its letters.

**Independent choices.** Take $T=H+5$, $m=TK$ and read a binary message $z$ periodically with period $K$. For each parent position $i$ let $v(i)$ be the first zero at or after $i$. Define

$$ C(x)=\left\lfloor\frac{x+3z_{\lfloor x/T\rfloor}}{T}\right\rfloor,\qquad B(i)=qi+C(v(i)). \qquad (4) $$

Within each tile of $T$ positions the counter $C$ increases at a specified position near its end or at the next tile boundary. Values in tile $j$ lie in $\{j,j+1\}$, so $C$ is nondecreasing across tiles as well. We have $i\leq v(i)\leq i+2$ and $v(i+1)=v(i)$ when the parent bit is one. In any $H$ steps the numerator in (4) increases by at most $H+2+3=T$. Thus the counter goes up at most once, by one, and the increment occurs at a zero. Exactly there use $Z$. Its total increase is $K$ and (3) follows from $i\leq v(i)+3z\leq i+5$.

The choice is made at the counter level because a desired position may carry a one in the parent. Simply prescribing an extra block there can fail. The two candidate cutoffs are three positions apart. A delay of at most two positions when locating a zero cannot mask their difference.

For $x=Tj+T-3$, all of $x,x+1,x+2$ lie at the end of tile $j$. Substituting $v(x)$ in (4) gives the exact decoding identity

$$ B(x)-qx=j+z_j. \qquad (5) $$

## 3   Checking the substitution rules

A Pansiot state [5] is a permutation of $n$ letters. Emit its first entry and rotate either the first $a$ entries (bit zero) or all $n$ entries (bit one) to the left. The next $a$ letters at a state are its first $a$ entries and determine the last by exclusion. The letter at distance $a$ repeats the first precisely for bit zero. Thus $t\geq a$ equal outputs give $t-a$ equal bits and equal states at offsets through $t-a$.

Write $\tau_b$ for a bit action on slots and $F(U)$ for the product along a block. The supplied rows give three blocks and a common slot permutation $\rho$ with $\rho F(U)=\tau_b\rho$ whenever $U$ represents $b$. If the parent state at $i$ is $s_i$, initialize the child to $s_0\rho$. Then its state at $B(i)$ is $s_i\rho$. In particular closure of the parent implies closure of the child.

**Finite checks.** In each of $XY,YX,YY,YZ,ZY$ test every start inside the first block. Neither 00 nor 111 starts there. Any full occurrence of one of the three blocks is the first block itself. For the parent require each $H$-bit factor to be a factor at one of these starts. Since $H\leq q$ this restriction passes to the child.

Put $S=a(a+2q+1)$. Use $C_0=S$ up to $n=16$ and $C_0=a(a-1)$ thereafter. Take $H=\lceil(q+1+C_0+\lfloor C_0/a\rfloor)/q\rceil$ in the first range and $H=5$ in the second. Expand each allowed $H$-bit factor, trying at most one replacement of $X$ by $Z$. Testing every start in the first block excludes all shifts $0<p<C_0$. There is enough space since $qH\geq q+1+C_0+\lfloor C_0/a\rfloor$.

| $n$ | $(q,H)$ | Test patterns |
| --- | --- | --- |
| 12 | $(63,28)$ | 2,770 |
| 14 | $(78,32)$ | 3,390 |
| 16 | $(122,36)$ | 5,879 |
| 18 | $(155,5)$ | 21 |
| 26 | $(327,5)$ | 21 |

As an example, for $n=12$ we get $T=33$, $D=64\cdot33+11=2123$. The first bit is read at the boundary numbered 30. Its two possible positions are $63\cdot30=1890$ and $1891$. They are distinguishable before the end of a prefix of length 2123.

The forty rows are in `scripts/substitutions.txt`. The direct script `scripts/check_codes.py` and the Lean certificates test all rows. Neither test relies on enumerating the messages.

## 4   Other shifts and the count

For $C_0\leq p<S$ it suffices to consider $2p\leq M$ by exchanging starts. In this range $t(p)\geq a$. The compared blocks have parent distance $0<d<m$ with $d\leq2a+6$, by $q+1\leq C_0$ and $S\leq q(2a+6)$. If a letter moves from parent slot $x$ to $y$, then

$$ x+3\equiv y+d+r\pmod{n},\qquad 0\leq r\leq6. $$

Indeed divide the journey into three intervals of length at most $a$. In each, a letter moves left with a return time of $a,a+1$ or $a+2$, since any wait at the hidden slot lasts at most one extra step. The resulting error modulo $n$ is at most one per interval. A finite check over block offsets excludes the congruences for the $a$ matched slots, allowing different errors at each slot, unless three consecutive slots among the first nine agree in the two parent states. Such agreement contradicts parent safety since $d<3a$. For this check compute the $a$ slot indices at each offset using $\rho$ and the block actions. A slot missing on both sides is also fixed, by exclusion. Each of the triples $(0,1,2)$, $(3,4,5)$, $(6,7,8)$ must therefore contain a slot whose positions in the two lists differ. No pair of lists passes these tests together with the displacement constraints. For $n\geq24$ replace an index $x$ by $b(x)=\lfloor8x/n\rfloor$. The weaker test $b(x)+1\equiv b(y)+b(d\bmod n)+s\pmod{8}$ for some $0\leq s\leq3$ suffices. This follows by scaling the displacement equality and using $24/n\leq1$.

**Long shifts.** For $p\geq S$ a match gives $t(p)-a\geq2q+2$ equal bits. The next complete block after the start $i$ must align, giving $B(x+d)=B(x)+p$ with $0<d<m$ and $i<B(x)\leq i+q+1$. For $0\leq j\leq\lfloor d/a\rfloor$ put $\ell=\max(0,j+1-a)$. Then $B(x+\ell)+1\leq i+t(p)-a$. For positive $\ell$, (3) gives

$$ B(x+\ell)-B(x)+2q\leq Mj/m+3\leq p/a+6. $$

Here $M/m\geq q$, $a\geq4$ and $q\geq a+10$. Recognition follows each complete block up to that boundary, with one matching bit to spare at the final block start. Equal states there, after cancelling $\rho$, recover equal parent letters at offset $j$. This contradicts (1) for the parent.

**Reading the message.** To recover $B(x)$ we need at most $(q+1)x+a$ letters. The first $(q+1)x$ bits reveal successive complete blocks. Thus $D=(q+1)T+a$ suffices for (5) to recover every $j<\lfloor N/D\rfloor$ from a prefix of length $N$. Choose $K$ arbitrarily large. Distinct messages padded by zeros give (2).

## 5   Obtaining the parents

Call a closed binary code admissible if it satisfies the local restrictions of Section 3 and its decoded periodic word has no match (1) for $0<p<m$. The seed is $(01)^n$ for even $n$ and $((01)^{\lfloor n/2\rfloor}1)^2$ for odd $n$. Up to $n=16$ first apply the substitution using only $X,Y$. The seed checks cover closure, the local restrictions and all shifts below its length.

From any admissible length $m$ we can realize $qm+k$ whenever $(H+2)k\leq m$. Indeed set $B(i)=qi+\lfloor v(i)k/m\rfloor$. As in Section 2 the floor can rise only at a zero and by at most one in $H$ steps. It satisfies (3) with $K=k$. Sections 3 and 4 therefore preserve admissibility.

Repeatedly putting $k=0$ gives a starting length $L\geq q(H+2)$. After $j$ further substitutions all lengths in $[Lq^j,(L+j)q^j]$ occur. For the induction write an offset $t\leq(j+1)q^{j+1}$ as $qs+k$ with $s=\min(jq^j,\lfloor t/q\rfloor)$. Then $k\leq q^{j+1}$ and the preceding length $Lq^j+s$ permits this increase. The intervals overlap for $j\geq Lq$. This proves the parent assertion in Section 2.

## 6   A construction on large alphabets

For $n\geq45$ put $A=n-1$, $h=\lfloor n/2\rfloor+1$, $g=\lfloor(n-3)/6\rfloor$ and $m=g-2$. Thus $m\geq5$, $6g+2\leq A\leq6g+7$ and $2h-A$ is 2 or 3. We use $K$ batches of $h$ rows of length $A$. Read rows $r=0,\ldots,h-1$ from column $A-1$ down to 0 in each batch. The slot at column $x$ is $x$ for odd $x$ and $(x+2r)\bmod 2h$ otherwise.

Following the row construction in the companion work on weak circular thresholds, motivated by Carpi [6], group the slots in sixes. In group $0\leq t<g$ the slots $6t+2,6t+3,6t+5,6t+4$ have ranks $0,1,2,3$. Emit $6t+2$ plus the rank shifted by a phase $c_t(k)$ modulo four in batch $k$. Other slots emit their own labels. Clamp labels above $A$ to $A$. The only possible exceptional slot is $2h-2\geq A$, so clamping preserves equality.

For example at $n=45$ one has $A=44$, $h=23$, $g=7$, $m=5$. At column 39 the slot is 39 in every row. Its rank in group 6 is one. Thus its label in batch $k$ is $38+((1+c_6(k))\bmod4)$. We will read the independent message bits in this column at every odd batch. One bit then costs $2\cdot44\cdot23=2024$ letters.

## 7   The geometry of a match

We use three conditions. All phases are $K$-periodic. Phase zero is $k\bmod4$ and every phase advances by zero or one at a step. Neighbours never pause together. Finally at any shift $0<D<K$, the phase vectors cannot agree through $\max(1,\lfloor D/A\rfloor)$ consecutive batches.

**Lemma.** Under these conditions the output has no match (1) at $0<p<AhK$.

Write $p=Ad+v$ with $0\leq v<A$. A match has length $d+1$. For $v>0$ a fixed odd column outside all active groups forces equal columns, impossible. Every seven consecutive positions meet such a column, so $d\leq5$. At a comparison write $x,y$ for the columns. We have $y+v=x+\delta A$, and the row displacement is $d+\delta$, with $\delta=0$ or 1. A change of batch can apply only the slot steps $2\to3\to5\to4\to2$ modulo six, directed from new to old.

Substitution gives the following restrictions. Two odd columns require $x=y+2$ with $y\equiv3\pmod{6}$. For odd $x$ and even $y$, $x\equiv3\pmod{6}$. For even $x$ and odd $y$, $y\equiv5\pmod{6}$. To see the mixed cases, the comparison crosses a batch end. If $s$ is the new row index, then $v+\delta(2h-A)$ equals $2s+1$ or $2(d+\delta-s)-1$, respectively, by reducing slot differences modulo $2h$. Both expressions are at most $2(d+\delta)-1$, and $2h-A\geq2$. Thus both mixed cases require $v<2d$. Two even columns require $v+\delta(2h-A)$ to equal $2(d+\delta)$ or $2(d+\delta)-2$. The odd pair must cross batches without a column wrap, so it also requires $d>0$. Thus $d>0$ in all cases.

For $d=1$ two comparisons force an odd pair. Otherwise a mixed pair requires $v=1$, and adjacent odd columns on opposite sides would need residues 3 and 5 at this displacement. At a row crossing one meets column 1 or an inactive odd column near the row head. For $d\geq2$ the first three comparisons cannot cross a row end, for that also meets a fixed odd column. The outside comparisons cannot contain odd columns on the same side two apart, as both would require the same residue. Thus the middle pair is odd.

This odd pair forces $v=2$ and an advancing group. An even neighbour has equal slots only if $d=1$ and the new row index is zero, when the active slot cannot stay fixed. A step between even slots forces $d=2$ and new residue 4. Both neighbours would then have this residue despite lying two apart modulo $2h$, impossible even across zero. Hence $v=0$.

## 8   Completion of the geometric lemma

For $v=0$ and $1\leq d\leq9$, an even column among the first two comparisons cannot keep its slot. The only step between even slots forces $d=1$ in an advancing group. The neighbouring odd comparison then fails. For $d\geq10$ there are six consecutive comparisons within a row. The three even slots either pass through zero or include a multiple of six. This fixed slot forces $h$ to divide $d$.

Write $d=hD$. For $D=1$ a match of length $h+1$ meets column 3 or two odd columns of neighbouring groups. Indeed for starting column $x$ between 3 and $h+3$ it meets 3. Below 3 take $6t+9,6t+5$ in the next row with $t=g-2$. Above $h+3$ take the same two columns in the current row with $t=\min(\lfloor(x-9)/6\rfloor,g-2)$. In every case a phase must change.

For $D\geq2$ the match meets column 3 so $4$ divides $D$. From the next row select a full row every $h$ rows. For $0\leq i<\max(1,\lfloor D/A\rfloor)$ the selected row fits since $Ahi+2A\leq hD$. Its odd columns $6t+3$ recover the entire phase vector. This contradicts the last phase condition and proves the lemma.

## 9   Phase vectors

Put $M=4^{m-1}$ and choose $K=4M9^J$ with $J$ as large as needed. For $1\leq t\leq m-2$ define

$$ c_t(k)=k+3\lfloor(k+((m-2-t)\bmod2))/4^t\rfloor\pmod{4}. $$

Adjacent offsets have opposite parities so the phases cannot pause together. Define $S_0(i)=0$. To obtain $S_{j+1}(i)$ use $S_j(i/9)$ if $9$ divides $i$, otherwise use the indicator of residues $2,3,4,8$ modulo nine. Let $e(2i)=0$ and $e(2i+1)=S_J(i)$ except at $i\equiv7\pmod{8}$, where the bit indicates $M\mid2i+2$. Set

$$ c_{m-1}(k)=\lfloor k/2\rfloor+\lfloor k/M\rfloor+e(k)\pmod{4}. $$

It advances by zero or one. A carry in the second floor forces the preceding bit to one. When its neighbour pauses, $16$ divides $k+1$ and this phase advances. All periods divide $K$.

## 10   Separation and decoding

Equality of the first $m$ phases at a shift $D$ implies $M\mid D$. Phase zero gives divisibility by four, then the change $D+3D/4^t$ in phase $t$ gives the next power of four. Since $9A\leq2M$ for $m\geq5$, the required run includes an even index. Phase $m-1$ at that index forces $4M\mid D$. Write $D=4Ms$ with $0<s<9^J$. Now the run contains $9s$ successive odd indices counted in steps of two.

For any $9s$ consecutive arguments $i$, at least one satisfies $i\not\equiv7\pmod{8}$ and $S_J(i+2Ms)\ne S_J(i)$. When $9$ does not divide $s$, a check of the nine starting residues modulo nine, eight modulo eight and eight nonzero shifts finds a disagreement away from zero residues in the first nine positions. When $9$ divides $s$, restrict to multiples of nine and apply induction on $J$, since multiplying by nine preserves the residue modulo eight. This contradicts equality of phase $m-1$.

**Two additional groups.** Put $c_m(k)=k\bmod4$. At $k=2i$ set $c_{m+1}(k)=i\bmod4$, and at $k=2i+1$ use $(i+z_i)\bmod4$, repeating the message with period $K/2$. These two groups preserve every phase condition. The odd column $6(m+1)+3$ in the first row of batch $2i+1$ reveals $z_i$. Hence $D_n=2Ah$ suffices for (2). This completes the proof.

**Verification.** `Growth.journal` checks the bound for finite lists and least positive periods. The project includes the relevant lemmas and certificates from the companion work on circular thresholds. The independent choices, their recovery and the growth theorem are proved here. No priority claim is made.

### References

[1] P. Ochem. [A generator of morphisms for infinite words](https://www.numdam.org/item/ITA_2006__40_3_427_0.pdf#page=13). RAIRO Theoretical Informatics and Applications 40 (2006), 427–441. Conjecture 4.4, p. 439.

[2] J. D. Currie, L. Mol and N. Rampersad. [The number of threshold words on n letters grows exponentially for every n at least 27](https://cs.uwaterloo.ca/journals/JIS/VOL23/Mol/mol2.pdf#page=3). Journal of Integer Sequences 23 (2020), article 20.3.1. Conjecture 1 and Section 4.

[3] V. Bui and M. Rosenfeld. [A proof of Shur’s conjecture on the growth of power-free languages over large alphabets](https://doi.org/10.4230/LIPIcs.MFCS.2025.32). MFCS 2025, article 32, introduction.

[4] I. N. Tunev. [On circular threshold words and other stronger versions of Dejean’s conjecture](https://arxiv.org/pdf/2512.24581#page=38). Preprint arXiv:2512.24581 (2025), pp. 38–40.

[5] J.-J. Pansiot. [A propos d’une conjecture de F. Dejean sur les répétitions dans les mots](https://doi.org/10.1016/0166-218X%2884%2990006-4). Discrete Applied Mathematics 7 (1984), 297–311.

[6] A. Carpi. [On Dejean’s conjecture over large alphabets](https://doi.org/10.1016/j.tcs.2007.06.001). Theoretical Computer Science 385 (2007), 137–151.

[7] A. M. Shur and I. A. Gorbunova. [On the growth rates of complexity of threshold languages](https://www.numdam.org/articles/10.1051/ita/2010012/). RAIRO Theoretical Informatics and Applications 44 (2010), 175–192.

[8] V. Climenhaga. [Maximizing entropy for power-free languages](https://doi.org/10.1017/etds.2026.10359). Ergodic Theory and Dynamical Systems, published online 26 October 2026, Section 2.2.2.
