# Limit repetitions of shortest period in Dejean words

**Overview.** For every $n\geq5$ we construct an infinite word on $n$ letters in which each nonempty factor has exponent at most $n/(n-1)$, with equality only at period $n-1$. This proves Conjecture 5.4 of Badkobeh, Crochemore and Rao [1]. We first produce arbitrarily large circles with a restriction on matches even across their joins. A compactness argument gives the infinite word. The proof, including all finite substitution checks, is formalized in Lean 4.

## 1   The equality case

The period of a repetition is the distance between the two occurrences of its repeated part. A word of length $r$ has period $p>0$ if positions $p$ apart agree wherever both belong to the word. Its exponent is $r$ divided by its least positive period. Throughout, put $a=n-1$. A Dejean word on $n\geq5$ letters has no factor of exponent above $n/a$. A factor attaining this value is a limit repetition [1, p. 420].

**Theorem 1.** For every $n\geq5$ there is a one-sided infinite Dejean word in which every limit repetition has length $n$ and period $a$. Every window of length $n+2$ contains such a repetition, and every window of length $n+1$ contains every letter.

An equality factor with period $p$ has length $p+p/a$, so $a$ divides $p$. Excluding *larger* exponents allows periods $2a,3a,\ldots$ at equality. We need to exclude all of them. The finite repetition threshold established in [1] allows a finite set of equality factors of possibly different periods. At $n=5$, [1, Theorem 4.1] already gives the required period restriction. Here we give another construction for that case and a uniform proof across all alphabet sizes.

**Proof strategy.** Sections 2 and 3 reduce the question to avoiding specified matches and describe a binary encoding. Section 4 treats $5\leq n\leq26$. Sections 5 to 9 treat the remaining sizes by a row construction. We adapt the circular constructions of [3]. The main changes are the comparison length at exact multiples of $a$, a new pair of blocks for five letters, and a tighter estimate for matches shifted by a full batch.

## 2   A bound on matches and the infinite word

A match of length $t$ at distance $p$ from $i$ means that positions $i+j$ and $i+p+j$ agree for $0\leq j<t$. Define

$$ C(p)=\lfloor(p-1)/a\rfloor\quad(p\neq a),\qquad C(a)=1,\qquad t(p)=C(p)+1. $$

For $p>0$ the inequality $t\leq C(p)$ is equivalent to $at\leq p$ with equality allowed only at $p=a$. Applying this to $t=r-p$ gives $ar\leq np$ with the same equality condition. It suffices to test every positive period up to $r$. Conversely, testing the least period gives exactly this condition for every period, since increasing the denominator strictly decreases the exponent.

**Lemma 2.** Suppose there are circles of unbounded lengths $L$ whose periodic readings contain no match of length $t(p)$ at any distance $0<p<L$. Then an infinite word satisfies the same prohibition for every positive distance.

**Proof.** Fix letters successively, each time keeping a prefix shared by periodic readings at unbounded lengths. At least one next letter works, since finitely many bounded length sets have bounded union. Any putative match in the resulting infinite word lies in a finite prefix shared by some reading with $L>p$. This is impossible. The argument does not require the different circles to be nested.

**Local consequences.** In any $n+2$ consecutive letters, either two equal letters are closer than $n$ or all three windows of length $n$ are permutations. In the second case the letters leaving and entering successive windows agree, giving a match of length two at distance $n$. This violates $C(n)=1$. In the first case the only possible distance is $a$, producing a length-$n$ factor of least period $a$.

The two length-$n$ windows in a word of length $n+1$ cannot both contain repeated letters. Each would have to repeat its endpoints, giving a match of length two at distance $a$. Hence one window uses all letters. These arguments yield both additional claims of Theorem 1.

## 3   The binary encoding

The state $S$ is a permutation of $0,\ldots,a$, viewed as a list. Emit $S(0)$, read a bit and replace the state by one of

$$ (S(1),\ldots,S(a-1),S(0),S(a))\quad\mathrm{or}\quad(S(1),\ldots,S(a),S(0)), $$

for bits zero and one respectively. This is the Pansiot encoding [4]. Write $\tau_0,\tau_1$ for the two position permutations. Reading $v$ changes $S$ to $S\circ F(v)$, where $F(uv)=F(u)\circ F(v)$. A closed code has $F(v)$ equal to the identity. Its periodic repetition gives periodic states. Changing the initial state only renames letters.

**Window lemma.** Two equal output windows of length $t\geq a$ give equal starting states and $t-a$ common bits. The first $a$ outputs are the visible entries of the state and determine the remaining entry by exclusion. The next output distinguishes the two choices of bit. Sliding the window proves the claim. Conversely, equal states and $e$ common bits give $a+e$ equal outputs.

For a finite code $v$, let $D(v)$ denote the output from the identity followed by the first $a$ entries of the final state. These appended entries agree with every continuation. For a binary substitution $\varphi$ of constant block length $q$ we require a permutation $\pi$ with

$$ F(\varphi(b))\circ\pi=\pi\circ\tau_b \quad(b=0,1). \qquad (1) $$

This relation extends to any product. The images of closed codes are closed, and equality of child states at two block boundaries implies equality of the corresponding parent states. Indeed, with identity initial states the state after reading the image of a prefix is conjugate by $\pi$ to the state after that prefix.

**Five letters.** The old 21-bit blocks in [3] give the factor `031243021342031` at offset 19 of $D(\varphi^2(01))$. Its first and last three letters coincide at distance 12. It attains $5/4$ with a forbidden period. The replacement blocks in Appendix A have length 32 and satisfy (1) with $\pi=(0,1,3,4,2)$ in one-line notation.

## 4   Substitutions for 5 to 26 letters

For even $n$ start with $U_0=(01)^n$. For odd $n$ take $U_0=((01)^{(n-1)/2}1)^2$. Set $U_{j+1}=\varphi(U_j)$ using Appendix A. The codes are closed and have lengths $2nq^j$. Call a code good if its periodic decoding satisfies Lemma 2 at distances less than its length. Set

$$ P=a(a+2q). \qquad (2) $$

**Finite checks.** The seed is closed. Equation (1) holds, and no block occurs at an interior offset in a pair of blocks. Thus any $2q$ consecutive bits determine their starting offset modulo $q$, since they contain a full block. The periodic seed avoids `00` and images of `01`, `10`, `11` preserve that restriction. The seed and its first image are good.

For each of those three pairs $z$, in $D(\varphi^2(z))$ test every start $0\leq i<q^2$ and distance $0<p<P$. The two length-$t(p)$ windows fit and differ. For $j\geq1$ this excludes short forbidden matches in $U_{j+1}$ by starting at the preceding or coincident boundary of a second-level block. The test includes joins in the periodic code.

**Long matches.** Suppose a good code of length $L$ has a child with a forbidden match at $P\leq p<qL$. Since $t(p)\geq\lfloor p/a\rfloor\geq a+2q$, the window lemma gives at least $2q$ common bits. Thus $p=qR$, $0<R<L$. Advance $s<q$ positions to a block boundary. For each $0\leq j\leq C(R)$ put $d=\max(0,j+1-a)$. Then

$$ s+qd+a\leq t(qR). \qquad (3) $$

For $j<a$ this is immediate. Otherwise $qj\leq\lfloor qR/a\rfloor$, and $q(a-1)-s-a\geq q(a-2)+1-a\geq0$ since $q\geq2$ and $a\geq4$. At offset $s+qd$ the two child states agree. By (1) the parent states there agree, and entry $j-d<a$ gives the desired parent comparison. All $t(R)$ comparisons hold, contradicting goodness. This completes the induction.

## 4.1   What the finite tests certify

A length-$q$ block is a binary integer in the certificate, with its initial bit in the low position. The display in Appendix A uses the usual opposite convention. For each bit plane of the decoded labels we record the visible head $V_i$ and the hidden entry $H_i$. With input bit $b_i$ the recurrence is

$$ (V_{i+a},H_{i+1})=(V_i,H_i)\quad(b_i=0),\qquad(H_i,V_i)\quad(b_i=1). $$

Lean verifies the recurrence and proves that each plane is the image of the actual reading under some fixed binary map of the alphabet. A mismatch in even one plane proves a mismatch in the underlying letters. At distance $p$, let $B$ be the bitwise union of the exclusive-or differences of each visible plane and its shift by $p$. Every required starting bit must be set in the union of $B$ shifted right by $0,\ldots,C(p)$. The recursion in `Uniform.spread` splits this interval into two shorter, possibly overlapping intervals.

For the three second-level pairs, the total number of start and distance choices is $\sum_n 3q^2(P-1)=943\,019\,856$. The finite checks use large integers to handle many starts together. The generator stores the data, while Lean proves both the correctness of the tests and the truth of the resulting closed Boolean expressions.

**Finding the five-letter blocks.** Starting with visible letters `0123` and hidden letter `4`, extend codes one bit at a time. Reject a new suffix that exceeds the overlap bound. Partition survivors by their final permutation. Pair only classes compatible with a common $\pi$ in (1), then test synchronization and the allowed joins. At length 32 there are 435 individual survivors before pairing. The search is a way to discover witnesses. No completeness claim for the search is needed.

**Transition to larger alphabets.** For $n\geq27$ a separate construction uses no block table. Its key distinction is between a distance divisible by $a$ and all other distances. In the former case the entire argument must work with one fewer matched position as soon as the distance exceeds $a$.

## 5   A row construction for 27 or more letters

We adapt the rows of [3], motivated by Carpi’s substitution [6, 7]. Write $A=a$ in the row construction. Set

$$ A=n-1,\quad h=\lfloor n/2\rfloor+1,\quad m=\lfloor(n-3)/6\rfloor,\quad M=4^{m-1}. $$

Then $m\geq4$, $6m+2\leq A\leq6m+7$ and $2h-A\in\{2,3\}$. For every $j\geq0$ put $K=4M\cdot9^j$. The circle consists of $K$ batches, each of $h$ rows of length $A$. In batch $k$, read rows $r=0,\ldots,h-1$ in order. Within each row read columns $x=A-1,\ldots,0$ in **decreasing** order. The slot address is

$$ z_r(x)=x\quad(x\ \mathrm{odd}),\qquad z_r(x)=(x+2r)\bmod 2h\quad(x\ \mathrm{even}). \qquad (4) $$

**Labels.** In group $t$ with $0\leq t<m$, the four addresses $6t+2,6t+3,6t+5,6t+4$ have ranks $0,1,2,3$ in this order. Call these addresses active. For an active address of rank $b$ emit

$$ 6t+2+((b+c_t(k))\bmod4). \qquad (5) $$

All other addresses retain their own labels. This is a permutation on each group. Possible labels lie in $0,\ldots,A-1$ together with $2h-2$. Replace that last label by $A$. It is outside every group and this final renaming is injective.

For example, the last six columns of the first two rows of batch zero give the following values. Odd columns keep their slot, even where a new phase can later change the label.

| Column $x$ | $5$ | $4$ | $3$ | $2$ | $1$ | $0$ |
| --- | --- | --- | --- | --- | --- | --- |
| Slot at $r=0$ | 5 | 4 | 3 | 2 | 1 | 0 |
| Slot at $r=1$ | 5 | 6 | 3 | 4 | 1 | 2 |
| Label at $r=1$ | 4 | 6 | 3 | 5 | 1 | 2 |

**Required phases.** The $m$ phases $c_t(k)$ have period $K$ and take values modulo four. We need the following three properties, proved in Sections 8 and 9.

**(i)** $c_0(k)=k\bmod4$. Every phase either advances by one or stays fixed in a step from $k$ to $k+1$.

**(ii)** No two neighbouring groups both stay fixed in the same step.

**(iii)** For $0<D<K$, the phase vectors at distance $D$ cannot agree for $\max(1,\lfloor D/A\rfloor)$ consecutive batches.

For $0<p<AhK$ write $p=Ad+v$, $0\leq v<A$. The forbidden match length is $d+1$ for $v>0$, but $\max(2,d)$ for $v=0$. Sections 6 and 7 rule out both possibilities.

## 6   Distinct starting columns

Suppose $v>0$. At any comparison let $x,y$ be the old and new columns. Then $y+v=x+\delta A$ and the row displacement is $D=d+\delta$, where $\delta$ is 0 or 1. An odd column outside the active addresses retains its own label. A match there forces the same odd column in the other copy, which is impossible. Every seven consecutive positions meet such a column. From $x\geq1$ move $(x-1)\bmod6$ places to a column congruent to 1. From $x=0$ use the first odd column of the next row, at least $6m+1$. Thus $d\leq5$.

Now $D<h$. Within a batch equal labels require equal slots. Across a batch boundary the new slot may also map to the old one by a step

$$ 2\to3,\quad3\to5,\quad5\to4,\quad4\to2 \pmod{6} $$

inside one advancing group. These arrows go from the **new** to the **old** slot by (5). The following table gives necessary conditions, with residues taken modulo six.

| $x$ | $y$ | Column condition | Offset |
| --- | --- | --- | --- |
| odd | odd | $x=y+2,\ y\equiv3$ | $v=2$ |
| odd | even | $x\equiv3$ | $v<2d$ |
| even | odd | $y\equiv5$ | $v<2d$ |

In each row of the table every odd column is active. To check the table, let $r,s$ be the two row indices. In the mixed cases $r+D=h+s$. Substitution into (4) gives $v+\delta(2h-A)$ equal to $2s+1$ or $2(D-s)-1$, respectively. For example, the first mixed case has $x=z_s(y)+1$, so $x-y$ is $2s+1$ modulo $2h$. Both mixed expressions are at most $2D-1$. Since $2h-A\geq2$, this gives $v<2d$. In the even pair case equal slots give $2D$ and a step gives $2D-2$ for that same expression. All equalities follow by reduction modulo $2h$ with $0<v<A$. This also rules out $d=0$.

**A forced odd pair.** If $d=1$, the first two comparisons include an odd pair. Otherwise a mixed comparison forces $v=1$. Without wrapping, odd $x$ would have residue 3 and the neighbouring odd $y$ residue 5, impossible at offset one. If just one copy wraps, the two column pairs are $(1,0),(0,A-1)$ or $(0,A-1),(A-1,A-2)$. One encounters column 1 or an inactive odd column near the row head. Two consecutive even pairs would require both columns to wrap together.

For $d\geq2$ consider the first three comparisons. Neither triple can wrap, since it would contain an inactive odd column. Two odd columns two places apart would face columns of the same parity and hence would require the same residue by the table. Thus the central comparison is an odd pair.

## 7   From a matched pair to a whole batch

**Eliminating the odd pair.** The pair forced in Section 6 has $x=y+2$ with $y\equiv3\pmod{6}$. Its group advances across a batch boundary, $v=2$ and $r+d=h+s$. An adjacent comparison has even columns $z+2,z$, where $z=y\pm1$ lies in the same group. Both comparisons are within the same two rows.

If these even slots coincide then $2d\equiv2\pmod{2h}$, so $d=1$ and $s=0$. The new slot $z$ is active in the advancing group and cannot retain its label. Otherwise the only possible step between even slots is $4\to2$. This forces $d=2$ and the new slot has residue 4. Hence no neighbour is possible for $d=1$. For $d\geq2$ both neighbours must match, but their new slots are two apart modulo $2h$. They cannot both have residue 4 modulo six, since a wrap would land on zero. This proves $v=0$.

**Equal columns.** We now have $p=Ad$. For $1\leq d\leq10$, among the first two comparisons choose an even column $x$. Equal slots are impossible since $0<d<h$. The step $4\to2$ forces $d=1$, $s=0$ and $x\equiv4\pmod{6}$ in an advancing group. Its neighbour in the match is an odd column in that same group, so its label changes, a contradiction.

For $d\geq11$ a match contains eleven letters and hence six consecutive columns in one row. Their three even slots, in increasing column order, advance by two modulo $2h$. Either they wrap through zero or one is divisible by six. This unchanged label forces the slots to coincide. By (4) the slots differ by $2d$ modulo $2h$, so $h$ divides $d$.

**Equal rows within batches.** Write $d=hD$ with $0<D<K$. For $D=1$ the match has length $h$. If it starts at $3\leq x<h+3$, it meets column 3 of group zero. If $x<3$, the next row supplies columns $6t+9$ and $6t+5$ for $t=m-2$. If $x\geq h+3$, use those columns in the current row for $t=\min(\lfloor(x-9)/6\rfloor,m-2)$. In the first of these two choices the later comparison is at offset $x+A-6m+7<h$. In the second it is at most $\max(9,A-6m+6)<h$ places from the start. Their two neighbouring phases cannot both stay fixed.

For $D\geq2$ the match contains column 3, hence $4\mid D$. Starting at the next row, take one full row every $h$ rows. Row number $i$ in this selection (counted from zero) fits since $Ah i+2A\leq hD$ for $0\leq i<\max(1,\lfloor D/A\rfloor)$. For $i=0$ this follows from $4\leq D$ and $A\leq2h$. For $i>0$ use $A(i+1)\leq D$ and $2\leq h$.

Each of the selected rows lies in the next consecutive batch. Comparing its odd columns $6t+3$ with the corresponding columns $D$ batches later recovers equality of the two phase vectors by (5). This contradicts (iii).

## 8   Constructing the phases

We first build a periodic binary signal. Write $b(x)=1$ for $x\in\{2,3,4,8\}$ and $b(x)=0$ otherwise. Put $B_0(i)=0$. At level $j+1$, set $B_{j+1}(9i)=B_j(i)$ and $B_{j+1}(9i+x)=b(x)$ for $1\leq x\leq8$. Thus $9^j$ is a period of $B_j$.

**Signal lemma.** Let $c=4$ for $m=4$ and $c=9$ for $m\geq5$. For any $0<s<9^j$, every interval of $cs$ nonnegative integers contains an $i$ such that

$$ i\not\equiv7\pmod{8},\qquad B_j(i+2Ms)\neq B_j(i). \qquad (6) $$

For $9\mid s$ restrict to multiples $i=9a$. There are $cs/9$ consecutive choices of $a$ and $9a\equiv a\pmod{8}$. Divide the shift by nine and apply induction. At $j=0$ there is no positive $s$ to test.

Otherwise $d=2Ms\bmod9$ is nonzero. The following finite calculation avoids the recursive entries. For every $0\leq r<9$ and $0\leq u<8$ test offsets $0\leq t<w$. Use $x=(r+t)\bmod9$ and $y=(x+d)\bmod9$. At least one offset satisfies

$$ (u+t)\bmod8\neq7,\quad xy\neq0,\quad b(x)\neq b(y). $$

The test passes for $w=9$ and all $1\leq d\leq8$, and also for $(w,d)=(4,2),(8,4)$. These last two tests cover $m=4$, $M=64$ and $s=1,2$. In all other cases $cs\geq9$. Taking $r,u$ to be the two residues of the interval start proves (6).

For reproducibility the last column gives the minimum number of successful offsets over the 72 starting residue pairs, in order of increasing $d$ within each row.

| Width $w$ | Shift residue $d$ | Minimum counts |
| --- | --- | --- |
| 4 | 2 | 1 |
| 8 | 4 | 1 |
| 9 | 1 to 8 | `2  3  3  1  1  3  3  2` |

**First and middle phases.** Use $c_0(k)=k\bmod4$. For $1\leq t\leq m-2$ set $a_t=(m-2-t)\bmod2$ and

$$ c_t(k)=\left(k+3\left\lfloor\frac{k+a_t}{4^t}\right\rfloor\right)\bmod4. \qquad (7) $$

At a step from $k$ to $k+1$, the phase stays fixed exactly when $4^t$ divides $k+1+a_t$. Neighbouring offsets have opposite parities, so neighbouring middle phases cannot pause together. Each of these phases has period $K$, since $4^{t+1}\mid K$.

## 9   Recovering a batch displacement

**Last phase.** Define a bit $e(k)$ as follows. On even $k$ set $e(k)=0$. On odd $k=2i+1$ with $i\not\equiv7\pmod{8}$ set $e(k)=B_j(i)$. On the remaining positions, namely $k\equiv15\pmod{16}$, set it to one if $M\mid k+1$ and to zero otherwise. Put

$$ c_{m-1}(k)=\left(\lfloor k/2\rfloor+\lfloor k/M\rfloor+e(k)\right)\bmod4. \qquad (8) $$

The period $K=4M\cdot9^j$ preserves parity, the exceptional residue, the divisibility test and the signal. The two floor terms change by multiples of four over this period. From an even index the phase advances by the next bit. From an odd index its increment is one minus the current bit plus a carry when $M\mid k+1$. Such a carry forces $e(k)=1$. Thus every increment is zero or one. The preceding phase can pause only if $4^{m-2}\mid k+1$, in which case $k\equiv15\pmod{16}$ and (8) advances. This proves (i) and (ii).

**Proof of (iii).** Suppose all phases agree at distance $0<D<K$ throughout a run of $\max(1,\lfloor D/A\rfloor)$ consecutive batches. From phase zero we get $4\mid D$. If $4^t\mid D$ for $1\leq t\leq m-2$, the change in (7) equals $D+3D/4^t$ modulo four. Thus $4^{t+1}\mid D$. A single pair of equal phase vectors therefore forces $M\mid D$.

With $c$ as in Section 8, we have $cA\leq2M$. Indeed $4\cdot31\leq128$ at $m=4$ and $9\cdot37\leq512$ at $m=5$. Thereafter $M$ quadruples with each increment of $m$, while the upper bound $6m+7$ grows by six. Hence $D\geq M\geq2A$. The run includes an even $k$. In (8) the bit vanishes at both ends, and $D/2$ is divisible by four. It follows that $4\mid D/M$.

Write $D=4Ms$ with $0<s<9^j$. Now $\lfloor D/A\rfloor\geq2cs$, so the run contains $cs$ consecutive odd indices $2i+1$ when counted in steps of two. By (6) one of these avoids the exceptional residue and has a changed signal bit. The floor terms of (8) agree modulo four and the bits differ, contradicting equality of the last phase.

**Example.** The smallest case of this construction has $n=27$, $A=26$, $h=14$, $m=4$ and $M=64$. At $j=0$ there are 256 batches and $93\,184$ letters. At $j=1$ there are $838\,656$ letters. If $D=256$ at this level, a phase match would have length at least $\lfloor256/26\rfloor=9$ batches. Four of these would be odd batches, enough to use (6) with $s=1$. In the general argument the same comparison works at every scale.

This proves (iii). As $j$ grows the lengths $4AhM\cdot9^j$ are unbounded. Together with the lengths $2nq^j$ of Section 4, Lemma 2 now proves Theorem 1.

## Appendix A   Binary block data

Read each hexadecimal entry as a binary integer padded with **leading** zeros to exactly $q$ bits. Read the most significant bit first. The final twelve pairs are the substitutions of Currie and Rampersad [5]. Rows 6 to 14 use the data of [3]. Row 5 is the pair found in Section 4.1.

| $n$ | $q$ | $\varphi(0)$ | $\varphi(1)$ |
| --- | --- | --- | --- |
| 5 | 32 | `ADAADB55` | `B6D5B6DA` |
| 6 | 21 | `AD5B5` | `B5B5B` |
| 7 | 28 | `6DB5B6A` | `ADB5B6D` |
| 8 | 28 | `56B5AAB` | `55B6ADB` |
| 9 | 31 | `36AADAB6` | `56DAD6AD` |
| 10 | 40 | `556B6D56DB` | `55AB555ADB` |
| 11 | 40 | `555B5AD56D` | `5556DB6D5B` |
| 12 | 44 | `5B6B555B6B5` | `556DB5B56DB` |
| 13 | 49 | `AB5B6DB6B56D` | `AD5B55B5B55B` |
| 14 | 52 | `556B6D5556B6B` | `555B6DB555B6B` |
| 15 | 56 | `6D6DB56ADB6D6D` | `AB6D6B6B5B6B55` |
| 16 | 60 | `AB6D6DAAAAB5555` | `6B6DADAB6AB5555` |
| 17 | 64 | `AAAAB6B6AAAD6DAD` | `AAAAB6DAAADB6DB6` |
| 18 | 68 | `AAB6D5B56DAAD6D55` | `6AB6ADB56DAAD5555` |
| 19 | 72 | `AAAAADAB6AAAB5ADAD` | `AAAAADADAAAB6DADB6` |
| 20 | 76 | `AAAAADB5556DB6B56D5` | `AAAAADB56D6DB5B56D6` |
| 21 | 84 | `AAAAAB6AAB6AAB6DAAAAD` | `AAAAAB6AADAAAB5AAAAB6` |
| 22 | 84 | `AAAAAB555555B6DADB6D5` | `AAAAAB5556D5B6D6DB6D6` |
| 23 | 88 | `AAAAAAAAAB6B6DAB5B6DAD` | `AAAAAAAAADAB6DB6DB6DB6` |
| 24 | 92 | `AAAAAAD5B5555AAB6B6D6D5` | `AAAAAAD5B56D5AAB5B6D6D6` |
| 25 | 96 | `AAAAAAADAADADB5B5AAAB6B6` | `AAAAAAADAAB6DB5B6DAAB6AD` |
| 26 | 100 | `AAAAAAB555B555B6B5ADB6DB5` | `AAAAAAB555B6D5B6B56DB6DB6` |

**Reproduction.** For each row iterate through the possible images of slot 0 under $\pi$. Since $\tau_1$ is an $n$-cycle, (1) determines all subsequent images. Check the resulting permutation against both blocks. For the short periods in Section 4, compare the two length-$t(p)$ slices directly. The supplied program also compares them in parallel by intersecting binary masks for equal letters at every required offset.

## Verification and scope

The formal target in `Limit/Definition.lean` treats an infinite word as a function from the natural numbers to an alphabet of size $n$. The period test on a list $x$ deletes the last $p$ entries and the first $p$ entries and compares the two remaining lists. The least period exists since $\vert x\vert$ works whenever $x$ is nonempty. The theorem `LimitWords.safe_iff` proves the equivalence of the match bound and the pair of literature conditions for each individual infinite word.

The result `LimitWords.conjecture_5_4` discharges [1, Conjecture 5.4], also printed as [2, Conjecture 4.20]. The stronger statement `LimitWords.explicit_result` includes the two local consequences. See the [reproduction instructions](../README.md#reproduction). The code uses only Lean’s standard library. The search for the blocks plays no role in the trusted proof.

**Scope.** The conclusion restricts the possible equality factors to words of length $n$ whose first $n-1$ letters are distinct and whose last letter repeats the first. It therefore gives at most $n!$ distinct limit repetitions. The two exact counts in [1, Conjecture 4.7] require a separate argument. This construction uses the row geometry, phase construction and parts of the exposition of [3]. All the required estimates and data are given here.

### References

[1] G. Badkobeh, M. Crochemore and M. Rao. [Finite repetition threshold for large alphabets](https://doi.org/10.1051/ita/2014017). RAIRO Theoretical Informatics and Applications 48 (2014), 419-430. [Conjecture 5.4, p. 429](https://numdam.org/item/10.1051/ita/2014017.pdf#page=11).

[2] M. Rao. [Preuves aidées par ordinateur en combinatoire des mots](https://perso.ens-lyon.fr/michael.rao/publi/HDR_RAO.pdf#page=56). Habilitation, ENS de Lyon, 2017. Chapter 4, Conjecture 4.20.

[3] *The weak circular repetition threshold on every alphabet*. Earlier construction in this series, Sections 2 and 4–9 and Appendix A. The proofs used here are included in the [Lean sources](../lean/).

[4] J.-J. Pansiot. [A propos d’une conjecture de F. Dejean sur les répétitions dans les mots](https://doi.org/10.1016/0166-218X%2884%2990006-4). Discrete Applied Mathematics 7, 1984, 297-311.

[5] J. D. Currie and N. Rampersad. [A proof of Dejean’s conjecture](https://doi.org/10.1090/S0025-5718-2010-02407-X). Mathematics of Computation 80, 2011, 1063-1070. [Block data, p. 2](https://arxiv.org/pdf/0905.1129#page=2).

[6] A. Carpi. [On Dejean’s conjecture over large alphabets](https://doi.org/10.1016/j.tcs.2007.06.001). Theoretical Computer Science 385, 2007, 137-151.

[7] J. Currie and N. Rampersad. [Dejean’s conjecture holds for n at least 27](https://doi.org/10.1051/ita/2009017). RAIRO Theoretical Informatics and Applications 43, 2009, 775-778.
