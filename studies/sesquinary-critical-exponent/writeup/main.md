# The repetition spectrum of the Thue–Morse word in base 3/2

> Technical note for the Lean formalization. The main statement is [`SQ.conjecture`](../lean/Critical.lean). This study has not undergone journal peer review.

**Result.** We prove Shallit’s conjecture that Dekking’s base-3/2 Thue–Morse word has critical exponent five. There are exactly thirteen square periods. For each we compute the longest periodic factor, and for large shifts we determine the order of the maximum length of a match. The proofs use arithmetic constraints on pairs of adjacent symbols, descent to shorter periods and finite certificates on blocks of nine. A Lean 4 verification begins with the numerical value of a digit string and ends with the repetition bounds.

## 1. Three results about digit parity

For $N\geq0$ use digits $d_j\in\{0,1,2\}$ with

$$N=\sum_{j=0}^r d_j(3/2)^j,\qquad X_N=\left(\sum_{j=0}^r d_j\right)\bmod 2.\qquad (1)$$

Indices start at zero. This is Dekking’s convention [1], giving the prefix $010010101101$. A factor of length $L$ has period $p>0$ if symbols at distance $p$ agree wherever both are in the factor. Its exponent is $L$ divided by its least positive period. The critical exponent is the supremum of these exponents over nonempty factors.

**Theorem 1.** The critical exponent of $X$ equals five. The factor starting at 18 of length 15 is $(101)^5$. This proves Conjecture 10 in [1, p. 4], attributed there to Shallit.

**Theorem 2.** A square of block length $p$ occurs in $X$ precisely for

$$p\in\{1,2,3,4,5,6,7,9,12,15,18,21,27\}.$$

Section 4 gives every maximum length for these periods. In particular only block lengths two and three admit cubes. The only block length admitting fifth powers is three.

**Theorem 3.** Let $M(b)$ be the maximum number of consecutive matches between $X$ and one of its shifts by $1\leq p\leq b$. For each integer $k\geq0$,

$$3(3/2)^k\leq M(6\cdot3^k)\leq30(3/2)^k.\qquad (2)$$

Thus $M(b)$ has order $b^{\log_3(3/2)}$, while the exponents of all sufficiently long factors are uniformly close to one.

## 2. Two forms of the word and descent

For a string written with its least significant digit first, let $v$ be its value in (1). For a first digit $d$ and a tail $s$ one has $v(ds)=d+3v(s)/2$. If $v(ds)=N$ is an integer, then $2(N-d)=3v(s)$. Since the denominator of $v(s)$ divides a power of two, it follows that $3$ divides $N-d$. Thus $d=N\bmod 3$ and $v(s)=2\lfloor N/3\rfloor$. The converse holds by substitution.

Iterating this reduction gives a finite expansion because the new integer is smaller for $N>0$. Any extra leading digits of a representation of zero must all vanish. In particular the digit sum is independent of the representation.

Define $t_j=X_{2j}$. The two rules obtained from the reduction are

$$X_{3j}X_{3j+1}X_{3j+2}=t_j\overline{t_j}t_j,\qquad (3)$$

$$t_{3j}t_{3j+1}t_{3j+2}=t_{2j}t_{2j}\overline{t_{2j+1}}.\qquad (4)$$

Here a bar denotes binary complement. The relation to the other normalization of base $3/2$ is also discussed in [2, Lemma 4].

Write $A(w,i,p,m)$ if $w_{i+j}=w_{i+j+p}$ for $0\leq j<m$. Equivalently the length $p+m$ factor at $i$ has period $p$, which need not be least. We call $m$ the match length. By (3) and (4) we have

$$A(X,i,3p,m)\ \Rightarrow\ A(t,\lfloor i/3\rfloor,p,\lfloor(m+2)/3\rfloor),\qquad (5)$$

$$A(t,i,3p,m)\ \Rightarrow\ A(t,\lfloor2i/3\rfloor,2p,\lfloor(2m+1)/3\rfloor).\qquad (6)$$

Indeed the paired positions have the same residue modulo three, so their possible complements cancel. Under $a\mapsto\lfloor a/3\rfloor$ or $a\mapsto\lfloor 2a/3\rfloor$ the image of $m$ consecutive positions is consecutive and has at least the indicated size. The extra unit inside the last floor is needed for the bound at period nine.

## 3. Small periods and the local certificate

If $A(w,i,p,m)$ holds, then the adjacent equalities at positions $a$ and $a+p$ have the same truth value for $i\leq a<i+m-1$. By (4), $t_a=t_{a+1}$ at $a\equiv0$ modulo three. The same rule applied twice gives $t_a\ne t_{a+1}$ at $a\equiv1,5$ modulo nine. If $p$ is coprime to three, we may choose $a$ in any nine consecutive positions with $a\equiv0$ modulo three and $a+p\equiv1$ or $5$ modulo nine. For $X$, choose $a\equiv2$ modulo nine. The symbols there and at $a+1$ agree, but those at $a+p$ and $a+p+1$ differ by (3). We conclude

$$3\not\mid p,\quad A(w,i,p,m)\quad\Rightarrow\quad m\leq9\quad(w=t,X).\qquad (7)$$

A square requires $m\geq p$. For the six remaining periods prime to three, the following are upper bounds on $m$.

| $p$ | $t$ | $X$ |
| --- | --- | --- |
| 1 | 4 | 1 |
| 2 | 3 | 7 |
| 4 | 5 | 5 |
| 5 | 6 | 5 |
| 7 | 7 | 7 |
| 8 | 5 | 5 |

**Finite verification.** At position $9j$, (4) twice gives a nine-letter block of $t$ from $a,b,c,d=t_{4j},\ldots,t_{4j+3}$. Similarly (3) and (4) give the block of $X$ from $a,b=t_{2j},t_{2j+1}$. The templates, respectively, are

$$aa\bar a\bar b\bar b\bar c ccd,\qquad a\bar a aa\bar a a\bar b b\bar b.$$

For each row with entry $h$, concatenate three consecutive templates with independent input bits. For each offset $r=0,\ldots,8$, the requirements $w_{r+j}=w_{r+j+p}$ for $0\leq j\leq h$ are inconsistent. Three blocks suffice since $r+h+p<27$. Section 6 gives both verification methods.

## 4. All square periods

Write a row $(p,m,i)$ for a sharp upper bound $m$ at distance $p$ with witness starting at $i$. Restrict attention to $m\geq p$. For $t$ we obtain the eight rows

$$(1,4,6),\ (2,3,6),\ (3,5,9),\ (4,5,61),$$

$$(5,6,49),\ (6,8,177),\ (7,7,33),\ (9,12,266).$$

For periods prime to three use Section 3. For period $3p$, the smaller period $2p$ in (6) still has a square. By strong induction the only even possibilities for $2p$ are $2,4,6$. Since $\lfloor(2m+1)/3\rfloor$ is at most $3,5,8$, respectively, we get $m\leq5,8,12$ in the three cases.

The $X$ rows with period prime to three follow from Section 3. For the others multiply both the period and the match bound for $t$ by three, using (5). All bounds are attained at the displayed starts, checked by substitution in (3) and (4).

| Period $p$ | Maximum $m$ | Start $i$ |
| --- | --- | --- |
| 1 | 1 | 2 |
| 2 | 7 | 12 |
| 3 | 12 | 18 |
| 4 | 5 | 12 |
| 5 | 5 | 34 |
| 6 | 9 | 18 |
| 7 | 7 | 32 |
| 9 | 15 | 27 |
| 12 | 15 | 183 |
| 15 | 18 | 147 |
| 18 | 24 | 531 |
| 21 | 21 | 99 |
| 27 | 36 | 798 |

Every shorter match at the same distance and start is automatic. A $k$-th power requires $m\geq(k-1)p$, so the table proves Theorem 2. In particular $1+m/p\leq5$ for every row. Factors shorter than two periods have exponent below two when $p$ is least. The witness for $p=3$ gives equality, proving Theorem 1.

## 5. Matching at large distances

First take $p=3^j q$, where $3\not\mid q$, and suppose $A(t,i,p,m)$ holds. For the shorter match $m'=\lfloor(2m+1)/3\rfloor$ in (6), we have

$$2(m+1)\leq3(m'+1).$$

Each descent removes exactly one factor of three from the period. After $j$ descents (7) applies and gives

$$2^j(m+1)\leq10\cdot3^j.\qquad (8)$$

If $p\leq2\cdot3^k$, then $j\leq k$, so $m\leq10(3/2)^k$. At an $X$-shift of at most $6\cdot3^k$ divisible by three, (5) therefore gives $m\leq30(3/2)^k$. For every other shift (7) suffices. This proves the upper bound of (2).

**Lower bound.** Two of the three letters of $t$ at $0,2^k,2\cdot2^k$ agree. Thus some $i$ and $q\in\{1,2\}$ satisfy $A(t,2^ki,2^kq,1)$. The forward forms of (3) and (4) give

$$A(t,2i,2p,m)\ \Rightarrow\ A(t,3i,3p,\lceil3m/2\rceil),$$

$$A(t,i,p,m)\ \Rightarrow\ A(X,3i,3p,3m).$$

For the first implication each complete pair generates three symbols. A final unpaired symbol generates the first two letters of its triple. Use that implication $k$ times and the second once. The resulting shift is $3^{k+1}q$, and the match has length at least $3(3/2)^k$. This proves Theorem 3.

Between successive scales monotonicity gives the stated order of growth. Moreover, (8) implies $m^2\leq100p$ for $t$, since $(3/2)^2\leq3$. By (5) and (7) we get $m^2\leq300p$ for $X$. A length $L$ factor with least period $p$ has $p\geq L/5$. Its exponent is therefore between $1$ and $1+\sqrt{1500/L}$.

## 6. Verification and references

The Lean 4 project treats (1) as a real-valued expression on finite lists of digits. It clears a power of two and uses coprimality with three to prove the digit reduction. It constructs a representation for each integer and proves that all representations give the same sum. The statement `SQ.conjecture` includes existence and quantifies over all words satisfying the digit formula.

A finite list has period $p$ when deleting its first $p$ symbols and deleting its last $p$ symbols give equal lists, with $p$ positive. The proof of `SQ.period_iff` links this condition to matches in an infinite word. The set of exponents uses only least periods and nonempty factors. We verify a greatest element as well as its real supremum. For the interpretation in terms of integer copies, `SQ.copies_period` equates equality of all consecutive blocks to the period condition.

**The finite step.** The module [`Blocks.lean`](../lean/Blocks.lean) treats the unknown letters in the templates as symbolic Booleans. For each offset the equalities up to the first excluded match length imply a contradiction. The witnesses are checked separately by kernel reduction. An independent Python program enumerates all $2^{12}$ assignments for the three $t$ blocks and all $2^6$ assignments for the three $X$ blocks. It also checks the witness tables from the digit recursion.

The two-sided bound `SQ.sharp_scales` is quantified over all natural $k$. The lower witness always lies between shifts $3\cdot3^k$ and $6\cdot3^k$. No symmetry or frequency conjecture is assumed.

### References

[1] F. M. Dekking, [The Thue–Morse Sequence in Base 3/2](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=4), Journal of Integer Sequences 26 (2023), Article 23.2.3, 1–6. See equation (1), Theorem 1 and Conjecture 10.

[2] J. Cassaigne, B. Espinoza, M. Rigo and M. Stipulanti, [Symbols frequencies in the Thue–Morse word in base 3/2 and related conjectures](https://arxiv.org/pdf/2602.21895#page=9), arXiv:2602.21895 (2026), Sections 1.4–1.5.

[3] OEIS Foundation Inc., [A357448, fixed point of a two-block substitution](https://oeis.org/A357448). This entry identifies the sequence used in (1).
