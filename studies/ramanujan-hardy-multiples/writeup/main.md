# Divisible Ramanujan–Hardy numbers with prescribed digits

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** In every base, every positive integer has arbitrarily large additive and multiplicative Ramanujan–Hardy multiples containing any specified finite string of digits. Each multiplicative example is also a Niven number. This resolves Question 1 of Niţică [1] on the positive domain and the accompanying question about digit strings. We give constructions that allow common factors between the modulus and the base.

## 1   The problem and two examples

Write $s(n)$ for the sum of the digits of $n$ in base $b\geq2$, and $R(n)$ for their reversal interpreted as an integer. In particular $R(b^j x)=R(x)$ for $x>0$. A positive integer $T$ is additive (ARH) or multiplicative (MRH) if some positive integer $X$ satisfies, respectively,

$$s(T)\mid X,\qquad T=X+R(X)\quad\mathrm{or}\quad T=X R(X).\qquad (1)$$

In both cases $X/s(T)$ is the multiplier of [1]. A Niven number satisfies $s(T)\mid T$, automatic in the multiplicative case.

**Theorem 1.** For any positive $N$, any finite base-$b$ word and any bound $q$, each class in (1) contains a multiple of $N$ larger than $q$ with that word as a contiguous factor. The two multiples may differ.

For example, prescribe the decimal word 007 and $N=37$. The following two identities give small witnesses.

$$400068+860004=1260072=37\cdot34056,$$

$$48528\cdot82584=4007636352=37\cdot108314496.$$

The digit sums are 18 and 36. They divide the respective first operands with quotients 22226 and 1348. Thus the leading zeros of the word are genuinely present.

## 2   Blocks, periods and repetition

A width-$k$ block has value $z<b^k$. Zeros on the left are retained within the block. In particular, if $u>0$ and $0\leq v<b^j$, the standard expansion of

$$v+b^j(z+b^k u)\qquad (2)$$

contains the requested block. A low part $v<b^j$ gives $s(v+b^j y)=s(v)+s(y)$, even when one part is zero. Complementing each digit in a width-$d$ block replaces $x$ by $b^d-1-x$, commutes with fixed-width reversal and changes its sum to $d(b-1)-s(x)$.

**Periods.** Two powers of $b$ coincide modulo $N$. Consequently there exist $r\geq2$ and arbitrarily large $l$ such that

$$r-1\equiv1\pmod{b},\qquad N\mid b^r(b^l-1).\qquad (3)$$

Indeed a coincidence at $i,i+h$ persists at every later starting index with any positive multiple of the period $h$. Take $r=bi+2$. For a modulus coprime to $b$ the initial power cancels.

**Repetition.** Suppose $T_0=X_0+R(X_0)$ with $X_0>0$, $s(T_0)\mid X_0$ and $b^r\mid T_0$. Put $m=b^l-1$ and choose a positive multiple $L$ of $l$ with $b^L>T_0$. Set

$$P=1+b^L+\cdots+b^{(m-1)L}.$$

Then $m\mid P$. The repeated blocks give $R(PX_0)=P R(X_0)$ and $s(PT_0)=m s(T_0)$. Indeed the copies are separated by the same gaps of zeros in either order. Thus $PT_0$ is ARH and divisible by $N$. The bottom copy preserves every prescribed digit in $T_0$.

## 3   The multiplicative construction

Fix the block $(k,z)$ and choose $r,l$ as in (3) with $l\geq 2k+4$. Set $B=b^l$ and define

$$M=(B-1)(B-z),\qquad m=2l,\qquad H=R(M-1).$$

We have $N\mid b^r M$. Since $(z+1)b^{k+1}<B$, expansion of $M$ gives

$$0\leq b^m-M=B(z+1)-z<b^{m-k-1}.$$

Thus $M-1$ has exactly $m$ digits and its top $k$ digits are $b-1$. Consequently $b^k\mid H+1$. As $M\equiv z$ modulo $b^k$, the number

$$C=M(b^m-H)\quad\mathrm{satisfies}\quad C\equiv z\pmod{b^k},\qquad C\geq b^k.\qquad (4)$$

For $d\geq m$ put $Y=M(b^d-1)$. Its high block is $M-1$ and its low block of width $d$ is the complement of $M-1$ padded to width $d$. On reversal, the low block contributes $b^d-1-b^{d-m}H$ in the high position. We obtain

$$R(Y)=H+b^m(b^d-1-b^{d-m}H)=(b^m-H)(b^d-1).$$

This identity permits zeros at the end of $Y$. Reversing all $m+d$ digits and reading the resulting integer already accounts for their disappearance. It follows that

$$V_d=Y R(Y)=C(b^d-1)^2.\qquad (5)$$

The parameter $d$ is still free. We next choose it to make the digit sum a divisor of a suitable shift of $Y$.

## 4   Adjusting the digit sum of the product

Take $d\geq m$ large enough that $2C<b^d$. Expanding (5) into blocks gives

$$V_d=C+b^d\left((b^d-2C)+b^d(C-1)\right).\qquad (6)$$

The low block contains the prescribed string by (4), with nonzero digits higher up. The middle block is the complement of $2C-1$. Its contribution to the digit sum is the only one that depends on $d$. Explicitly,

$$s(V_d)+s(2C-1)=s(C)+d(b-1)+s(C-1).\qquad (7)$$

The digit sum of any integer is congruent to that integer modulo $b-1$. As $b-1$ divides $V_d$, we may write $s(V_{d_0})=(b-1)p$ at one sufficiently large $d_0$. Choose $q\geq r$ with $b^q\geq p$ and take

$$d=d_0+b^q-p,\qquad X=b^q M(b^d-1),\qquad T=b^q V_d.$$

By (7), $s(T)=(b-1)b^q$. This number divides $X$ because $b-1$ divides $b^d-1$. Also $N$ divides $X$ by the choice of $M$. The reversal ignores the appended zeros, so $X R(X)=T$. This proves both MRH and Niven membership.

The prescribed block now occurs at offset $q$ from the right in $T$. Equation (2) applies even if the block consists entirely of zeros, because $C\geq b^k$ guarantees a higher nonzero digit. This completes the multiplicative part of Theorem 1, apart from the common size argument in §8.

## 5   The carry in the additive construction

We now seek the single block $X_0$ required for repetition in §2. Write $D$ for the width-$w$ reversal of $A$, allowing initial zeros, and require $A+D<b^w$. Choose $r$ as in (3). Define

$$X_0=1+b^{r+1}A+b^{r+w+2}(b^r-1).\qquad (8)$$

The high end contains $r$ maximal digits. The low end is a single unit followed toward the left by $r$ zeros. There is one separating zero between $A$ and the maximal digits. Thus the $r$ low digits of the reversal are all maximal. The extra unit creates a carry across exactly those $r$ positions. In full,

$$R(X_0)=b^r-1+b^{r+1}D+b^{r+w+2}b^{r-1},$$

$$T_0=X_0+R(X_0)=b^r\left(1+b(A+D)+b^{w+2}(b^{r-1}-1+b^r)\right).$$

The terms inside the parentheses occupy disjoint positions. In particular the central sum retains any block placed in its width $w$, since there is a nonzero digit above it. We get

$$s(T_0)=2+(r-1)(b-1)+s(A+D).\qquad (9)$$

It remains to make this sum divide (8). We shall insert $K$ pairs of available positions into the central block, using only one unit per pair in $A$. Its mirror is then supplied by $D$. Choosing which member of a pair receives the unit changes $X_0$ while leaving $T_0$ unchanged.

## 6   Two ways to move a unit

Let $a=s(z)$ and put $c=b^2+b+1$. Choose a sufficiently large positive multiple $J$ of $b$ and set

$$t=r-1+2J,\quad S=(b-1)t,\quad u=(b-1)J-1-a-c.$$

For instance, take $J=8b(bc+r+a+c+1)$. We need $J$ large enough that $u\geq0$ and $cu\geq bc+t$. This is possible since $c(b-1)>2$. Set $K=u+c$. As $t\equiv1$ modulo $b$, the integer $S$ is coprime to $b$. Choose $e\geq\max(4,k,r+1)$ with $b^e\equiv1$ modulo $S$.

Start $A$ with value $z$ in width $2e+4$. Its reversal is supported on the opposite end. Add $K$ layers, each extending the width by $e$ at both ends. In the new positions choose one unit, either at offset $i$ from the right or at offset $i$ from the left. Use $i=0$ for $u$ layers and $i=1$ for $c$ layers.

The two occupied positions of the sum in each layer are distinct and outside the older layers. The middle string survives. Hence $A+D<b^w$ and $s(A+D)=2(a+K)$, so (9) equals $S$.

Each layer shifts older digits by $e$, preserving their residues. Every width is congruent to 4 modulo $e$. The two possible contributions to $A$ modulo $S$ are $b^i$ and $b^{3-i}$. Switching from right to left therefore adds

$$b^3-1=(b-1)c\quad\mathrm{or}\quad b^2-b=(b-1)b.\qquad (10)$$

The two coefficients $c,b$ are coprime. The reserves of positions will suffice for every residue needed below.

## 7   Meeting the divisibility condition

When all choices are on the right, $X_0$ is congruent modulo $S$ to

$$W=1+b^{r+1}(z+u+cb)+b^{r+6}(b^r-1).$$

Here we used $b^w\equiv b^4$ modulo $S$. Reducing further modulo $b-1$ gives $1+a+u+c=(b-1)J$. Write $W=(b-1)v$. If $x$ of the first type and $y$ of the second type are switched, (10) gives

$$X_0\equiv (b-1)\left(v+b^{r+1}(cx+by)\right)\pmod{S}.\qquad (11)$$

Because $b$ is invertible modulo $t$, choose an integer $n$ with

$$bc\leq n\leq bc+t,\qquad v+b^{r+1}n\equiv0\pmod{t}.$$

For an explicit choice, take the least nonnegative residue $d$ of $(v+bc\,b^{r+1})b^{e-r-1}$ modulo $t$ and put $n=bc+t-d$. This works because $t$ divides $S$ and hence $b^e\equiv1$ modulo $t$.

Let $y$ be the least nonnegative residue of $nb^2$ modulo $c$. We have $b^3\equiv1$ modulo $c$, so $x=(n-by)/c$ is integral. Since $y<c$ and $bc\leq n\leq cu$, it satisfies $0\leq x\leq u$. Both choices are available.

It follows from (11) that $S$ divides $X_0$. Equations (8) and (9) now give an additive example with $b^r\mid T_0$ containing the prescribed string. Repetition supplies divisibility by $N$. This argument also covers $b=2$. The separate control of the carry in (8) prevents it from entering the central block.

## 8   Quantifiers and verification

To exceed any bound $q$, apply either construction to $N(q+1)$. Every positive multiple obtained this way exceeds $q$ and remains a multiple of $N$. In the wording of [1], a nonzero signed integer also works by changing the sign of its cofactor. Zero has no positive multiple. Allowing zero as both input and output would give a trivial version of the existence question.

**Formalization.** Standard digits in Lean are stored least significant first. The function contains reverses the requested word before testing for a contiguous sublist. The lemma Has.word derives this test from (2). The predicate Block uses fixed-length lists and the ordinary digit evaluation in both directions. A width check connects it to the canonical reversal. In particular, that connection is proved before computing $R(Y)$ in §3.

Theorems multiplicative and additive implement the two constructions. Theorem prescribed contains the simultaneous word, divisibility and size requirements. Theorems questionOne and allIntegers address the two domains.

**Independent checks.** A second program evaluates 8,316 product expansions and 24 additive blocks of 256 to 1,268 digits, using ordinary column addition to check the carries. It also checks the small examples in §1. These tests play no role in the proofs. The construction gives existence with no attempt to minimize the multiplier.

### References

[1] V. Niţică. [Infinite sets of b-additive and b-multiplicative Ramanujan-Hardy numbers](https://cs.uwaterloo.ca/journals/JIS/VOL22/Nitica/nitica50.pdf#page=2). J. Integer Seq. 22 (2019), 19.4.3, Question 1 and the paragraph following it.

[2] V. Niţică. [About some relatives of the taxicab number](https://cs.uwaterloo.ca/journals/JIS/VOL21/Nitica/nitica10.pdf). J. Integer Seq. 21 (2018), definitions and motivation.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
