# The least critical exponent of balanced infinite words

**Overview.** We prove that the minimum critical exponent over balanced infinite words on $d$ letters is $(d-1)/(d-2)$ for every $d\geq 11$. This settles the conjecture of Dvořáková, Pelantová, Opočenská and Shur [1]. The new range consists of all odd $d\geq 13$ [2]. Two interlaced colour cycles give a return lattice of large determinant. A choice between two neighbouring bases keeps the small return vectors away from the slope. For $11\leq d\leq82$ we give periodic choices. We also prove the lower bound by a finite counting argument. Lean checks both bounds and attainment.

## 1   The extremal problem

A word is balanced if any two factors of equal length differ by at most one in the count of each letter. A factor of length $p+r$ has period $p>0$ when its first and last $r$ letters agree. Its exponent is its length divided by its least period. The critical exponent is the supremum over nonempty finite factors. To bound it above we may test every period.

For $d=13$, two equal letters eleven positions apart give a length-twelve factor of exponent at least $12/11$. The upper bound ensures equality.

## 2   A rotation with three colour cycles

Write $D=d-2$ and choose the parameters as follows, with $n\geq4$.

$$d=2n+3:\ (a,q)=(2,n+2),\qquad d=2n+4:\ (a,q)=(3,n).$$

Take $0<t<1$ and put $y=q+t$. At time $i\geq0$ set

$$A_i=\lfloor i/y\rfloor,\qquad B_i=i-A_i,\qquad f_i=i-y A_i\in[0,y). \qquad (1)$$

Exactly one counter increases at the next step. If $A$ increases, write $A_i\bmod a$. Otherwise write $a+(B_i\bmod m)$, where $m=2n+2$ for even $B_i$ and $m=2n$ for odd $B_i$. Thus the second stream interlaces cycles of lengths $n+1$ and $n$. The output alphabet is $\{0,\ldots,d-1\}$.

**Balance.** On any fixed length the increments of $A$ differ by at most one, by the floor formula. So do those of $B$. Within a stream, one colour occurs at one residue modulo a fixed stride $m$. An interval of $s$ indices contains between $\lfloor s/m\rfloor$ and $\lceil s/m\rceil$ hits. Increasing $s$ by one keeps the upper count within one of the old lower count.

**Matching factors.** Suppose length $r$ matches at $i$ and $i+p$. Write $U=A_{i+p}-A_i$, $V=B_{i+p}-B_i$. Then $p=U+V$. For each $0\leq j\leq r$ the counter differences stay $U,V$ and

$$f_{i+p+j}-f_{i+j}=p-Uy=\delta. \qquad (2)$$

An $A$ in the match gives $a\mid U$ and $|\delta|<1$, since both corresponding phases lie in $[y-1,y)$. A $B$ forces its stride to divide $V$. Two $B$ letters force both strides, so $M=2n(n+1)$ divides $V$. A matched $B$ has positive $V$, since $y\geq4$. If the match is all $B$, then $|\delta|<y-r$ by (2).

## 3   Which matches still need a bound?

We require two extra inequalities on the slope.

$$a(y-1)\geq2n+3,\qquad |n+1-(2n-1)t|\geq t\quad\mathrm{if}\ a=2. \qquad (3)$$

The first applies to both parities. Suppose $p<Dr$. We claim

$$r\geq q,\qquad a\mid U,\qquad M\mid V. \qquad (4)$$

With fewer than two $B$ letters we have $r\leq2$, as every four consecutive positions contain at most one $A$. A single $A$ requires $U\geq a$ and $p>Uy-1\geq D$. For a single $B$ we have $V\geq 2n$. If $p<D$ then $U=0$ for odd $d$ and $U\leq1$ for even $d$. In each case $|V-U(y-1)|\geq y-1$, impossible.

A mixed pair forces $V>2n+2$ by (3), hence $V\geq4n$ by divisibility. Since $U\geq a$ and $p<2D$, only $a=3$, $U=3$, $V=4n$ remains. Then $p-3y>1$. Thus we have at least two $B$ letters.

If (4) fails, $r\leq q$, with equality possible only for a pure $B$ match. For even $d$ already $p\geq M=Dq$. For odd $d$ we have $p<Dq<2M$, hence $V=M$. Now $U>n$, because $U\leq n$ gives $M-U(y-1)>y$. This yields $p\geq D(q-1)$.

Consequently $r=q$ and $|\delta|<t$. For $U\leq2n-2$ the difference $M-U(y-1)$ exceeds 1. For $U\geq2n$ it is at most $-2nt$. The remaining value $U=2n-1$ is excluded by (3). This proves (4).

## 4   Two adjacent columns

A column $(A,B)$ has length $Q=A+B$ and error $Q-Ay$. Start with $(1,q-1),(0,1)$. At each stage the two columns $L,R$ have determinant $\pm1$, lengths $Q,S$ and errors $-zE,E$ with $0<z<1$. Initially $z=t$. Use one of two moves.

$$0:\ (L,L+R),\quad z=\frac{z'}{1+z'} \qquad 1:\ (L+R,L),\quad z=\frac{1}{1+z'} . \qquad (5)$$

Here $z'$ is the next ratio. An infinite path satisfying these rules covers all $r\geq q$ by consecutive intervals

$$Q+S-1\leq r\leq 2Q+S-2. \qquad (6)$$

**Phase bound.** On (6) any match has $|\delta|<|E|$. Indeed (2) puts all $r+1$ phases in an interval of diameter less than $y-|\delta|$. If $|\delta|\geq|E|$, a forward jump by $Q$ or $S$ inside this index set changes phase by exactly the column error. The difference is congruent to the error modulo $y$, and a nonzero correction would exceed the diameter. Minimize $f_{i+j}E$ over $0\leq j\leq r$. Either moving forward $Q$ or moving back $S$ is possible, and each decreases the product. This is a contradiction.

In this basis write $(U,V)=uL+vR$. Its integer coordinates satisfy $|uz-v|<1$ by the phase bound. Since $p=uQ+vS>0$, this gives $u\geq1$ and $0\leq v\leq u$. Write $\Lambda$ for the lattice of coordinates with $a\mid U$ and $M\mid V$. By (4) it suffices at each stage to show

$$(u,v)\in\Lambda,\quad |uz-v|<1\quad\Longrightarrow\quad uQ+vS\geq D(2Q+S-2) \qquad (7)$$

for these coordinates. A move takes new coordinates $(u,v)$ back to $(u+v,v)$ for 0, or $(u+v,u)$ for 1.

## 5   Choosing a direction for large alphabets

Assume $n\geq40$. Put $h=\sqrt{40D}$. Then $aM\geq2h^2$. At any stage two vectors of $\Lambda$ have determinant a multiple of $aM$, because the column matrix is unimodular. We maintain the following conditions after the initial move.

**Lengths.** We have $Q\leq3S$ and $S\leq2Q$.

**Size.** In the closed positive quadrant every nonzero lattice vector has coordinate sum at least $h/2$. When both coordinates are positive the sum is at least $h$.

**Direction.** No lattice vector has $0<v<u<h$. If $Q<S$ there is a lattice vector $(x,y')$ with $0<x<y'<h$.

To continue, try move 1. Take it unless the new lattice contains a vector with $0<v<u<h$. In that case take move 0. These two lattices differ by swapping coordinates. They cannot both fail, since the two offending vectors in the same basis would have strictly positive absolute determinant less than $h^2$. Move 0 therefore supplies the witness required when $Q<S$ at the next stage.

If the current $Q<S$, move 1 must succeed. Otherwise its offending vector would give $(u+v,u)$ in the current lattice. Its absolute determinant with $(x,y')$ would be $y'(u+v)-xu$, strictly between zero and $2h^2$. Thus zeros cannot be consecutive and the length bounds persist.

Finally, a new vector with both coordinates positive has old first coordinate equal to the new sum and old second coordinate strictly between zero and the first. The direction condition forces that sum to be at least $h$. On the axes the old vector either stays on an axis or has equal positive coordinates. In both cases the new sum is at least $h/2$. This proves that every step preserves all three conditions.

## 6   From direction choices to separation

For each tail of the chosen path, apply the inverse branches in (5) to $[0,1]$ along successively longer prefixes. These nested compact intervals have a common point. Injectivity of each branch lets any such point continue to the next tail. The absence of consecutive zeros first gives $z\geq1/3$, since a zero is followed by a one. Substitution then gives $z\leq3/4$. All ratios are interior.

**Area estimate.** For every positive lattice vector $(u,v)$ at any of these stages we have

$$h^2(Q+Sz)\leq16(uQ+vS)\,|uz-v|. \qquad (8)$$

First take $u\leq v$. We have $u+v\geq h$ and

$$4(uQ+vS)\geq (3u+v)(Q+Sz),\qquad 4|uz-v|\geq4v-3u.$$

The first follows from $Q\leq3S$ and $z\leq1$. Multiply and use

$$(3u+v)(4v-3u)-(u+v)^2=(v-u)(3v+10u)\geq0.$$

When $u>v$, pass to the next basis. Its coordinates are $u-v,v$ in some order, hence positive with smaller sum. The physical length $uQ+vS$ is unchanged. Both $Q+Sz$ and $|uz-v|$ acquire exactly the factor $1+z'$ by (5). Induction proves (8).

We can now prove (7). If $v=0$, then $uz\geq h/6>1$. Otherwise (8) and $|uz-v|<1$ give

$$uQ+vS>\frac{5D}{2}(Q+Sz)\geq D(2Q+S).$$

The last inequality uses $S\leq2Q$ and $z\geq1/3$. This establishes the required separation on the entire path after the initial move.

## 7   Starting the infinite path

Consider the root columns in Section 4. For either initial move the new lengths are $q,q+1$ in some order. In the new lattice the second physical count of a nonzero nonnegative vector is a positive multiple of $M$ and at most $(n+2)(u+v)$. Thus $u+v\geq2n-2\geq h$. Choose the initial move by the rule in Section 5. The size and length conditions hold directly, and the determinant argument gives the direction condition.

For odd $d$, move 1 always works. Its first coefficient $u$ counts the long column. The constraints are $2\mid u+v$ and $M\mid (n+1)(u+v)+u$. Hence $2(n+1)\mid u$, which excludes $0<v<u<h$. The next ratio lies in $[1/3,3/4]$, so the root ratio satisfies

$$4/7\leq t\leq3/4\quad\mathrm{or}\quad 1/4\leq t\leq3/7.$$

Only the first interval occurs for odd $d$. Substitution gives (3), using $(2n-2)t\geq n+1$ in the odd case.

**Root check.** Suppose (7) fails at the root. Then $0\leq v\leq u$, $0<u$, $a\mid u$, $M\mid(q-1)u+v$ and

$$uq+v<D(2q-1),\qquad |ut-v|<1.$$

For odd $d$, the positive multiple of $M$ is $M$ or $2M$. The first forces $(u,v)=(2n,0)$. The second forces $u\geq4n-2$ and $v\leq2n+2$. Either conclusion contradicts $t\geq4/7$.

For even $d$ the multiple is $M$, giving $2n+2\leq u\leq2n+4$. The three consecutive choices give $v=u,n+3,4$ respectively. The intervals above exclude all three, including the middle choice since $(n-9)/7>1$. This completes the upper bound for $d\geq83$.

## 8   Finite certificates for infinite paths

For each $11\leq d\leq82$ use $W P P\cdots$ from Section 11. For a finite bit string $X$, let $F_X$ be the composition of its branches in (5) with the leftmost applied last. Choose a fixed point $z_*$ of $F_P$ in $[0,1]$, which exists by continuity. Set $t=F_W(z_*)$. Both the transient part and one circuit end with their ratio in $I=F_P(F_P([0,1]))$.

**An integer test.** At a step whose remaining string, including that step, is $X$, take $[l,h']=F_X(I)$. All endpoints are rational, computed by applying (5) backwards and interchanging endpoints for a decreasing branch. Check $0<l\leq h'<1$ and put

$$T=\max\{2D,\lfloor D/l\rfloor\}.$$

For $u=1,\ldots,T$ put $j=\lfloor ul\rfloor$. Check $uh'\leq j+1$ and that neither $(u,j)$ nor $(u,j+1)$ belongs to $\Lambda$. These are the only possible integers $v$ with $|uz-v|<1$. For $u>T$ the same inequality gives $v\geq D$, while $u\geq2D$. This proves (7) for all positive column lengths. Also check (3) on the initial interval $F_W(I)$.

**Why one circuit suffices.** Compare the columns immediately before and after $P$. Modulo $a$ the earlier first row is a scalar multiple of the later one. Modulo $M$ the same holds for the second row, possibly with a different scalar. Hence the later lattice is contained in the earlier one. Inclusion persists through every common move by the coordinate rule in Section 4. Every subsequent circuit therefore satisfies the same exclusions, even though the physical lengths grow.

For $d=13$, $W=11011$ and $P=1111010$. The interval for $t$ is $[1828/3151,4351/7500]$. The same test checks all 866 steps of the table, covering every overlap length.

## 9   The lower bound forces a periodic line

We reprove the lower bound of [1]. The following argument works for every $d\geq5$. Suppose a balanced word has no factor of exponent at least $(d-1)/(d-2)$. Equal letters must be at distance at least $d-1$ and equal pairs cannot start at distance at most $d+1$, since $d+1\leq2(d-2)$.

Every length $d+1$ block contains every letter. Its first $d-1$ letters are distinct. If position $d-1$ repeats one of these it repeats position 0. Then position $d$ cannot repeat 0 by spacing or 1 by the pair condition, and must be new. Positions here start at 0.

Let $e_i$ be the gap to the next equal letter. Write $-,0,+$ for gaps $d-1,d,d+1$. Consecutive signs differ. A plus is followed by a minus and each minus away from the start is preceded by a plus, since next occurrences of neighbours cannot collide. Opposite signs on one letter violate balance by giving $d$-blocks with two and zero occurrences.

**Zeros propagate.** Around a zero at $i\geq2$ the signs read $+,-,0,+,-$. The plus at $i+1$ lands at $i+d+2$, so the latter cannot have a minus. Consequently $i+d$ cannot have a zero.

If $i+d$ has a minus, $i+d+1$ must have a zero. Its letter came from the minus at $i+2$, so its next gap is again a minus after that zero. If $i+d$ has a plus, the minus at $i-1$ lands at $i+d-2$ and rules out a plus there. Hence $i+d-1$ has a zero on a letter coming from the plus at $i-2$, with a plus again after the zero.

These two kinds of zeros would give progressions of zeros with steps $d+1,d-1$. Start the second progression no earlier than the first. Taking equal numbers of steps reduces their separation by two until the zeros coincide or are adjacent. Both are impossible. Thus one kind is absent. Every block of three signs includes a plus or a minus, and both occur arbitrarily late. A sign whose subsequent zero would have the absent kind must repeat forever on its own letter. This gives a constant letter along an infinite progression.

## 10   A counting lemma for a missing residue

Suppose a letter is constant along $i+jp$, $j\geq0$, $p\geq2$. Put $m=d+1$ and $L=(mp+1)!$. For each letter $c$ we show that the count in every length $L$ block starting at $i+jL$ is the same.

First take $c$ missing from the progression. Write $T$ for its count in the first $L$ positions. Since $m$ divides $L$, we have $mT\geq L$. For each $q=sp$, $1\leq s\leq m$, compare the $q$-blocks starting at $i+jq$. If their counts vary they take values $k,k+1$. Drop the first letter of a high block and extend a low block on the right by one. Neither change affects the count. By balance every $(q-1)$-block has at least $k$ copies and every $(q+1)$-block at most $k+1$. Both lengths divide $L$. Tiling gives

$$Lk+T\leq qT\leq L(k+1)-T. \qquad (9)$$

The $m+1$ residues $jpT\bmod L$ for $0\leq j\leq m$ fall in at most $m$ half-open bins of width $T$. Two differ by less than $T$. Their index difference supplies an $s$ for which (9) is impossible. Thus for some $q$ the aligned counts are constant. Concatenate to length $L$. For the letter on the progression, apply the argument one position later and shift back, exchanging equal letters.

**A square.** Partition the tail into these length $L$ blocks. For a fixed prefix length $r$ and letter, let $C_j$ count that letter in the prefix of block $j$. Then $C_{j+1}-C_j$ equals the change in the count of a full block shifted by $r$. Balance forbids both positive and negative changes, so $C_j$ is monotone. Two whole blocks agree by finiteness. All prefix counts agree between them, giving two consecutive equal blocks. The resulting square contradicts our assumption.

Thus each balanced word has a factor attaining or exceeding the bound. Together with the construction this proves the theorem. An extremal word cannot omit a letter from a suffix, since applying the lower bound there with $d-1$ letters gives a strictly larger value.

## 11   The complete list of direction words

Read each row as a prefix W followed by the cycle P repeated forever. Begin with the columns of Section 4.

| d | W | P | d | W | P |
|---|---|---|---|---|---|
| 11 | 1 | 1010111 | 47 | 1 | 1101011111 |
| 12 | 101 | 11110 | 48 | 1111 | 101001110 |
| 13 | 11011 | 1111010 | 49 | 1 | 1001011000 |
| 14 | 1 | 100110010 | 50 | 11 | 111010100 |
| 15 | 10 | 00111111 | 51 | 1 | 111010110011 |
| 16 | 0 | 10101010 | 52 | 11 | 01111111100 |
| 17 | 1 | 100010111 | 53 | 1 | 10111010110 |
| 18 | 11 | 1011010100 | 54 | 111 | 1110101000 |
| 19 | 10 | 1110101 | 55 | 1 | 110110000000 |
| 20 | 1 | 11110011111 | 56 | 110 | 0011011001 |
| 21 | 1 | 011000010 | 57 | 1 | 111011011111 |
| 22 | 10 | 10111011 | 58 | 10 | 0101101001 |
| 23 | 10 | 10100101 | 59 | 110 | 110000001 |
| 24 | 1 | 11110000110 | 60 | 1 | 11101111101100 |
| 25 | 111 | 1010010100 | 61 | 111 | 1111010 |
| 26 | 1 | 11001101010 | 62 | 1011 | 10101000 |
| 27 | 1111011 | 110110 | 63 | 110 | 1110000111 |
| 28 | 0 | 001010011 | 64 | 11110 | 01110111 |
| 29 | 110 | 1001001 | 65 | 1 | 00101101111 |
| 30 | 0 | 110000011 | 66 | 0 | 11110111001 |
| 31 | 1 | 1111110000 | 67 | 11 | 11110010110 |
| 32 | 0 | 010101111100 | 68 | 111 | 1100111000 |
| 33 | 1 | 11110011111 | 69 | 1111 | 101110010 |
| 34 | 1 | 11111100011 | 70 | 11 | 1111100100 |
| 35 | 111 | 1110011100 | 71 | 1 | 011101000011 |
| 36 | 1 | 110011100100 | 72 | 110 | 1101110001 |
| 37 | 1 | 001001100 | 73 | 11 | 11101001110100 |
| 38 | 1 | 11100011111 | 74 | 1 | 111001011101100 |
| 39 | 1 | 111111101101 | 75 | 111110 | 1101011 |
| 40 | 1 | 01011001001 | 76 | 0 | 01111111100 |
| 41 | 1 | 111001100100 | 77 | 1111 | 110001000010 |
| 42 | 1 | 111101010 | 78 | 1 | 110100011111 |
| 43 | 11 | 1000110100 | 79 | 1 | 11111101111110 |
| 44 | 1 | 11101100011 | 80 | 11 | 0111111010 |
| 45 | 1 | 101100101100 | 81 | 1 | 01010110010 |
| 46 | 1 | 1011111100 | 82 | 11 | 0010010111110 |

## 12   Scope and verification

The paper [1] proves the general lower bound and gives the even witnesses. Its search also produced an eleven-letter example. The 2025 account [2] identifies odd $d\geq13$ as the remaining range. The results of [4] concern smaller alphabets and the earlier prediction [3]. Our formula begins at eleven. In particular at eleven it gives $10/9$, by direct substitution in the conjectured expression.

**Formal statement.** `Balance.answer` identifies the least real upper bound achievable by a balanced infinite word. The theorem `Balance.ratio_cut` shows that the tested periods define the same bounds as the set of exponents computed with least periods. The stronger `Balance.full_endpoint` gives a word attaining the value on a finite factor and using all letters in every suffix. Periodic words are included in the lower bound.

**Checks.** The proofs occupy 27 Lean modules. The direction words in Section 11 are checked by integer reductions in the Lean kernel. A separate Python checker reads the witnesses and tests all 7,403,368 coordinate pairs in the finite search triangles. It also generates prefixes of length at least 4096 for 142 alphabet sizes, including the transition from 82 to 83 and examples up to 1000. These finite experiments check the construction directly. The proof of every length and every alphabet size is in the preceding sections and in Lean.

### References

[1] L. Dvořáková, E. Pelantová, D. Opočenská and A. M. Shur. [On minimal critical exponent of balanced sequences](https://doi.org/10.1016/j.tcs.2022.04.021). Theor. Comput. Sci. 922 (2022), 158–169. [Open manuscript, Conjecture 25](https://arxiv.org/pdf/2112.02854#page=17).

[2] J. Currie, L. Mol and J. Peltomäki. [The repetition threshold for ternary rich words](https://doi.org/10.37236/13499). Electron. J. Combin. 32 (2025), P2.55. [Survey of balanced words, p. 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p55/pdf/#page=6).

[3] N. Rampersad, J. Shallit and É. Vandomme. [Critical exponents of infinite balanced words](https://doi.org/10.1016/j.tcs.2018.10.017). Theor. Comput. Sci. 777 (2019), 454–463.

[4] T. B. Hughes. [Exact RTB(7), RTB(9) and RTB(10)](https://mathdiscoveries.org/results/balanced-sequences-critical-exponent). Math Discoveries, November 2026. [Discussion and remaining questions](https://mathdiscoveries.org/walkthroughs/balanced-sequences-critical-exponent).
