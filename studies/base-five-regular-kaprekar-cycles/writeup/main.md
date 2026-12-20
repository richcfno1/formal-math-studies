# Regular cycles of the base-five Kaprekar transformation

*Technical note accompanying the Lean formalization.*

**Prior work.** Junren Guo [4, Theorem 2 and Corollary 8] previously gave the partition classification and resolved the primitive-cycle conjecture on page 20 of [1]. Guo also treats periods and counting. This note presents a formal reproof with no claim of priority.

**Result.** The Lean development verifies the odd-width primitive criterion in base five and classifies regular cycles at every width. The key is a bijection with partitions of an odd integer into three distinct positive parts. The dynamics doubles the parts modulo their sum, allowing a common change of sign and reordering. This gives an exact period test and limits the loss from the predicted maximal period to a factor of one, two or three for primitive proper cycles.

## 1. The conjecture

Fix a width $n\geq2$. Write $0\leq x<5^n$ with leading zeros as needed. Let $T(x)$ be the integer with these digits in descending order minus the integer with them in ascending order. The Kaprekar index $k=(k_0,\ldots,k_4)$ counts occurrences of each digit. It is regular if all five counts are positive and $k_4>k_0$. A regular index is primitive if $k_0=1$. A cycle is regular or primitive if every member has the corresponding property [1].

**Theorem 1.** For odd $n$, a primitive index represents a member of a primitive cycle if and only if

$$ k_2\ \mathrm{is\ even},\qquad k_3=k_1\geq2, $$

$$ k_1\ \mathrm{is\ even}\qquad\mathrm{or}\qquad k_1\ \mathrm{is\ odd\ and}\ k_1>k_4. \qquad (1)$$

There is exactly one such integer for each of these indices. Sufficiency is the conjecture on page 20 of [1], referring to its (19) and (20). We prove both directions directly from digit subtraction.

## 2. Classification and periods

For positive integers $s,m,a,b,c$ write

$$ K(s,m;u)=(s,ma,mb,ma,s+mc),\qquad u=(a,b,c). \qquad (2)$$

Write $r=2a+b+c$. Call $u$ admissible if

$$ a,b\geq2,\quad c\geq1,\quad b\ \mathrm{even},\quad c\ \mathrm{odd},\quad a\ \mathrm{even\ or}\ c<a. \qquad (3)$$

The width of (2) is $2s+mr$. For $s=m=1$, condition (3) matches (1) at odd width. In fact $k_4=c+1$ is even, so an odd $a$ exceeding $c$ also exceeds $k_4$.

**Theorem 2.** The indices on regular cycles are exactly (2) with $u$ admissible and $m=2^j$ for an integer $j\geq0$. Each such index gives exactly one integer on a regular cycle. More generally (2) works for any positive multiplier $m$.

**Theorem 3.** For admissible $u$, let $P=\{a,a+b,c\}$. For any $s,m$ the integer of Theorem 2 returns after $t$ steps exactly when

$$ 2^t P=P\qquad\mathrm{or}\qquad 2^t P=-P \quad\mathrm{modulo}\ r. \qquad (4)$$

Let $\sigma(r)$ be the least positive $t$ with $2^t\equiv\pm1\pmod{r}$, as in [1, Definition 1]. The least period $l$ divides $\sigma(r)$. If $\gcd(a,b,c)=1$, then

$$ \sigma(r)/l\in\{1,2,3\}. \qquad (5)$$

In particular this proves the period divisibility observed on page 19 of [1] for odd-width primitive proper cycles. For them $s=m=1$ and the gcd condition is precisely properness.

## 3. Borrowing and loss of a zero

For a regular index $(s,a,b,d,s+c)$, begin at the units column. The minuend starts with $s$ zeros, paired with fours in the subtrahend. The first output digit is 1 and the next $s-1$ digits are zero. A borrow of 1 persists until the first positive column difference. Remove the initial and final $s$ columns and compare the remaining digits from the two ends.

In the low half, the larger digit minus the smaller one is first 3, then 2, then 1, with multiplicities $X,Y,Z$ that may include zero. Between this list and its reflection are $W$ columns with equal digits. These numbers can be found by successively matching the smallest and largest remaining digits. In particular $X=\min(a,c)>0$. If $c\leq a$, match the remaining $a-c$ ones with the $d$ threes, giving $Y=\min(a-c,d)$. If $a<c$, match the remaining $c-a$ fours with the $b$ twos, giving $Y=\min(c-a,b)$. The remaining middle digit values span at most one, so $Z$ counts pairs of adjacent values.

If $Z>0$, the index of the difference is

$$ (s,X+Z,2Y,X+Z,s+W). \qquad (6)$$

Indeed the low half after the zeros produces $X$ ones, $Y$ twos and $Z$ threes. The middle gives $W$ fours. The first positive difference on the high side is reduced from 1 to 0 by the borrow. It is followed by $Z-1$ ones, $Y$ twos, $X$ threes and $s$ fours.

If $Z=0$, necessarily $Y>0$ because $b,d>0$ and $c=a$ would give $Z=\min(b,d)>0$. The first positive difference now produces 1. The zero count drops to $s-1$. Thus it never increases during a regular cycle and so must remain constant. Formula (6) applies everywhere on such a cycle. In particular every member has equal counts of digits 1 and 3.

## 4. The six cases

For $d=a$ put $u=(a,b,c)$. The successor triple is

$$ M(u)=(A,B,C)=(X+Z,2Y,W). \qquad (7)$$

The strict cases below exhaust a regular cycle. A tie $c=a$ makes $Y=0$, and $c=a+b$ makes $Z=0$. Ties $c=b$ and $c=2a+b$ give $W=0$. The first tie violates regularity by losing digit 2, the second loses a zero and the last two give equal endpoint counts. The table follows by completing the matching in Section 3. All four multiplicities are positive in each row.

| Case | Condition | $(X,Y,Z,W)$ |
|---|---|---|
| 1 | $c<\min(a,b)$ | $(c,a-c,c,b-c)$ |
| 2 | $b<c<a$ | $(c,a-c,b,c-b)$ |
| 3 | $a<c<b$ | $(a,c-a,a,b-c)$ |
| 4 | $\max(a,b)<c<a+b$ | $(a,c-a,a+b-c,c-b)$ |
| 5 | $a+b<c<2a+b$ | $(a,b,c-a-b,2a+b-c)$ |
| 6 | $2a+b<c$ | $(a,b,a,c-2a-b)$ |

These are (21) and (22) of [1] with the added coordinate $C$. The map preserves $2a+b+c$ and is homogeneous under positive integral scaling. Hence the index successor sends $K(s,m;u)$ to $K(s,m;M(u))$.

For an admissible triple the ties are impossible by parity and $c<a$ when $a$ is odd. The output satisfies $A,B\geq2$, $B$ even and $C$ odd. In rows 1, 3 and 6 the new first coordinate is even. In rows 2, 4 and 5 we have $A>C$. Thus admissible triples remain admissible indefinitely.

## 5. Why a partition determines the index

The three entries $a,a+b,c$ of $P$ are distinct. A partition of the odd number $r$ into three distinct positive parts determines one admissible triple. If two parts are even, take the increasing pair of even parts as $a,a+b$. Otherwise all three are odd and we take the smallest as $c$ and the remaining two in increasing order as $a,a+b$. This proves existence and uniqueness in (3).

Write $x=a,\ y=a+b,\ z=c$. Substitute (7) in the ordered list $(A,A+B,C)$. The following table gives the result modulo $r$, where the sign applies to the entire list.

| Case | Ordered residues | Sign |
|---|---|---|
| 1 | $2(z,x,y)$ | $+$ |
| 2 | $2(x,z,y)$ | $-$ |
| 3 | $2(x,z,y)$ | $+$ |
| 4 | $2(z,x,y)$ | $-$ |
| 5 | $2(y,x,z)$ | $-$ |
| 6 | $2(x,y,z)$ | $+$ |

For example, in row 2 we have $A=b+c=r-2a$, $A+B=r-2c$, and $C=c-b=r-2(a+b)$. The other rows use only $x+y+z=r$ in the same manner.

Thus the unordered residue set at time $t$ is $\pm2^tP$. Two partitions of $r$ cannot represent opposite residue sets. All parts lie strictly between zero and $r$, so negating the three residues changes their sum from $r$ to $2r$. The uniqueness just proved now gives (4) for triples. Since 2 is invertible modulo the odd integer $r$, a positive return exists. This proves periodicity without a transient.

## 6. Descent and the least period

Consider any regular cycle. Its zero count $s$ is constant, and it yields a cycle of triples as in Section 4. Here $A,B\geq2$ and $B$ is even. As each point has a predecessor, $a,b\geq2$ and $b$ is even everywhere.

If the common sum $r$ is odd, then $c$ is odd. The table forces $A$ even or $A>C$, which on going around the cycle gives (3). If $r$ is even, then $c$ is even. In every row $A$ is then even too. Thus all three coordinates are even everywhere. Divide by 2. Strict comparisons survive and the table shows that the resulting triples still form a cycle with the same strict cases. Repetition ends at an odd sum and proves the necessity of (2) with $m$ a power of two. Conversely Section 5 and homogeneity give periodicity at every multiplier $m$.

**Fixed points.** In rows 2, 4 and 5 we have $C<c$. Rows 3 and 6 have $A=2a>a$. Hence $M(u)=u$ requires row 1, where $a=2c$ and $b=2(a-c)=2c$. Conversely these values work. Thus all regular fixed indices are $(s,2t,2t,2t,s+t)$ with $s,t>0$.

**Proof of (5).** The least period $l$ of the triple divides $\sigma(r)$ by (4). Choose the sign of $v=\pm2^l$ so that multiplication by $v$ permutes the three parts. This permutation has order $d$ in $\{1,2,3\}$. Then $v^d$ fixes all three parts modulo $r$. If $\gcd(a,b,c)=1$, the gcd of the three parts is also 1. A Bézout combination shows $v^d=1$ modulo $r$.

Consequently $2^{ld}\equiv\pm1\pmod{r}$. Every such exponent is a multiple of $\sigma(r)$, by division with remainder. So $\sigma(r)/l$ divides $d$, as claimed. The three possible factors all occur at $r=21$.

## 7. Passing to integers and counting

Let $\Delta(k)$ be the actual difference of the two sorted integers, and $F(k)$ its index. Since $T(x)=\Delta(k(x))$, the two iterations commute with taking indices. A periodic index $i$ gives a periodic integer by applying $\Delta$ to its predecessor in the same cycle. That integer has index $i$.

Two periodic integers with the same index have identical successors. Applying $T$ enough times to complete a common multiple of their periods proves equality. Hence return times, and therefore least periods, are identical for periodic integers and indices. In (2) the triple can be recovered for fixed $s,m$, so the same holds for triples. This completes Theorems 1–3.

**Theorem 4.** Fix $s\geq1$ and a width $n=2s+2^j r$ with $r$ odd. The number of integers in regular cycles with exactly $s$ zeros is

$$ \left\lfloor\frac{(r-3)^2}{12}\right\rfloor. \qquad (8)$$

**Proof.** The odd part and the power of 2 in $n-2s$ are unique. By Theorem 2 and Section 5 we must count the partitions $x<y<z$ of $r$. They correspond to nonnegative pairs $i=x-1,\ h=y-x-1$ satisfying $3i+2h+6\leq r$. Write $D(r)$ for this count. At $r+3$ the pairs with $i>0$ are counted by $D(r)$ after subtracting 1 from $i$. This gives

$$ D(r+3)=D(r)+\lfloor(r-1)/2\rfloor,\quad r\geq1. $$

Thus $D(r+6)=D(r)+r$ for odd $r$. Starting from $D(1)=D(3)=D(5)=0$ gives (8). Taking $s=1$ proves the primitive enumeration of [1, Theorem 15] and its proposed even-width extension. For $r=1$ the natural-number subtraction in Lean also gives zero in (8).

## 8. Examples and verification

At width 23 and $s=m=1$, we have $\sigma(21)=6$. The three rows below have coprime parts. Their periods realize all three ratios in (5).

| Index | Partition | Period |
|---|---|---|
| $(1,2,2,2,16)$ | $2,4,15$ | 6 |
| $(1,2,12,2,6)$ | $2,5,14$ | 3 |
| $(1,2,6,2,12)$ | $2,8,11$ | 2 |

The Lean proof constructs the padded digit list by repeated division and takes the difference of the two sorted evaluations. The proof of (6) concatenates column subtractions with explicit borrows. Eight comparisons for the general index prove that a regular cycle always reaches the six cases of Section 4.

The theorem `Kaprekar.conjecture` proves sufficiency for every index in the journal conjecture. Theorems `primitive_iff` and `all_regular` transfer the classification to actual integers. Theorems `test_integer`, `sharp_length`, `fixed_regular` and `count_members` establish the period test, the ratio bound, the fixed indices and the enumeration.

A separate exact calculation examines all 658,002 indices at widths 2 through 35. We do not classify cycles containing an irregular index. Other base and digit regimes are studied in [2, 3].

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] A. Kay and K. Downes-Ward, [Fixed Points and Cycles of the Kaprekar Transformation, Part 1. Odd Bases](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kay/kay5.pdf#page=20), Journal of Integer Sequences 25 (2022), Article 22.6.7. See pp. 18–22 and Appendix C.

[2] A. Kay and K. Downes-Ward, [Fixed Points and Cycles of the Kaprekar Transformation, Part 2. Even Bases](https://arxiv.org/abs/2408.12257), arXiv:2408.12257 (2024).

[3] E. Chen, K. Ono, R. E. Schwartz and D. S. Thakur, [Four-digit Kaprekar dynamics in odd bases](https://arxiv.org/abs/2606.20439), arXiv:2606.20439 (2026).

[4] J. Guo, [Tripartite Partitions and Periods of Regular Kaprekar Cycles in Base 5](https://doi.org/10.6084/m9.figshare.35328643.v2), Figshare v2, 15 December 2026. See [Corollary 8, p. 5](https://ndownloader.figshare.com/files/72608110#page=5).
