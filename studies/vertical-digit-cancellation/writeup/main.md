# Marked digit cancellation in decimal fractions

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** For each nonzero digit, the number of marked vertical cancellations among pairs of $n$-digit integers has order $n^2 10^n$. The same holds for marks on pairs admitting at least two cancellations of that digit. This disproves Conjecture 5.1 of Aliabadi [1] and determines the order sought in Problem 5.3. A sieve on coprime pairs gives the lower bound. Inserting a second copy of a digit transfers the bound to multiple cancellations.

## 1   Positions and multiplicity

Fix $h\in\{1,\ldots,9\}$. Take two positive $n$-digit integers $N>D$. A mark is a position $k$ where both have digit $h$ and deleting it from each leaves a positive denominator and preserves the quotient. Count positions from zero at the right. Leading zeros after deletion are discarded.

Write $r_h(N,D)$ for the number of such positions. Let $C_h(n)$ count triples $(N,D,k)$ with a mark at $k$, and let $R_h(n)$ count those triples with $r_h(N,D)\geq2$. Equal rational values can come from different pairs, each of which counts separately.

**Example.** The quotients $616/112$, $6116/1112$ and $61116/11112$ are all $11/2$. Each interior digit 1 can be deleted at its matching position, giving multiplicities one, two and three respectively.

## 2   An injection by copying a digit

**Theorem 1.** For each fixed nonzero decimal digit $h$,

$$C_h(n)=\Theta(n^2 10^n),\qquad R_h(n)=\Theta(n^2 10^n).\qquad (1)$$

In particular $R_h(n)/C_h(n)$ is bounded away from zero. This contradicts the proposed little-o relation in [1, Conjecture 5.1]. We begin with a short argument that explains the obstruction.

**Lemma 2.** For every $n$, we have $C_h(n)\leq R_h(n+1)$.

**Proof.** At a mark $k$ put $B=10^k$. The two integers and their values after deletion have the form

$$N=(10a+h)B+b,\qquad D=(10c+h)B+d,$$

$$N'=aB+b,\qquad D'=cB+d,\qquad 0\leq b,d<B.$$

Insert a second copy of $h$ beside the marked one in each row. The new numerator is

$$N^*=(100a+11h)B+b=N+10(N-N').$$

The analogous formula holds for $D^*$. Since $ND'=DN'$, we obtain $N^*D=D^*N$. The insertion gives two $(n+1)$-digit integers in the original order. Deletion at either $k$ or $k+1$ restores $(N,D)$.

Keep $k$ as the marked position of the image. Deleting there recovers the original integers and we already know $k$. This proves injectivity even within a longer run of equal digits.

The lemma already rules out the conjecture once $C_h(n)$ is eventually positive. Indeed, the conjectured ratio would force successive counts to grow by factors exceeding any fixed constant, despite the bound $C_h(n)\leq n100^n$. We prove (1) to obtain a uniform positive fraction.

## 3   An upper bound by coding the quotient

Aliabadi [1, Theorem 3.1] proved an upper bound of order $n^2 10^{n-1}$. We give a self-contained count with an explicit constant.

**Lemma 3.** For every $n$, $C_h(n)\leq2000n^2 10^n$.

**Proof.** Use the blocks of Lemma 2 and set $P=9a+h$ and $Q=9c+h$. The drops on deletion are $PB,QB$. Thus $PD=QN$. Write $P=tp,Q=tq$ with $t=\gcd(P,Q)$, so $p>q>0$ are coprime and $pD=qN$. In particular $p$ divides $N$.

The identity $9N-10PB=9b-hB$ has nonzero right side. Indeed equality $9b=hB$ would force $9$ to divide $h$, since $B$ is a power of ten, and then $b=B$. Thus we can record a sign and a positive integer $w$ with

$$9N=10tpB\pm pw,\qquad pw<10^{k+1}.\qquad (2)$$

The inequality follows from $b<B$ and $h\leq9$. Also $tp=P<10^{n-k}$ since $a<10^{n-k-1}$. Choose the unique $j$ with $10^j\leq p<10^{j+1}$. Then $j\leq\min(k,n-k-1)$.

For fixed $k,j$, the two entries $p,q$ each have fewer than $10^{j+1}$ choices. Also $t<10^{n-k-j}$ and $w<10^{k+1-j}$. With the sign, the number of codes is bounded by

$$2\cdot 10^{2j+2}\cdot 10^{n-k-j}\cdot 10^{k+1-j}=2000\cdot 10^n.$$

Equation (2) determines $N$ and then $pD=qN$ determines $D$. There are at most $n^2$ choices of $(k,j)$, proving the bound. In this count some codes do not represent any marked triple. The reconstruction proves that no code represents two different triples.

## 4   Many distinct directions

The upper bound allows a contribution of order $10^n$ from each pair of indices. We now produce a comparable contribution for a positive proportion of the indices. The construction will use two linear forms of the same residue modulo nine.

**Lemma 4.** For every positive integer $K$ there are at least $K^2/48$ pairs $1\leq u,v\leq K$ with

$$\gcd(u,v)=1,\qquad 3\nmid u,\qquad 4(u+v)\geq K.\qquad (3)$$

**Proof.** Discard the square where both entries are at most $K/4$, then discard pairs with $3\mid u$ or both entries even. Finally discard those with a common divisor $d\geq4$. This covers every possible failure of (3). The last step costs at most

$$\sum_{d=4}^K\lfloor K/d\rfloor^2\leq K^2\sum_{d=4}^\infty\frac{1}{d(d-1)}=K^2/3.$$

The formal proof avoids infinite sums. If $d\geq4$ then $\lfloor K/d\rfloor^2$ is at most the difference $\lfloor K^2/(d-1)\rfloor-\lfloor K^2/d\rfloor$. This follows by replacing $d(d-1)$ by the larger $d^2$ in the denominator of the exact difference before rounding. The resulting bound telescopes.

The total discarded is at most $(1/16+1/3+1/4+1/3)K^2=47K^2/48$. We use exactly the surviving pairs, all of which also satisfy $4\max(u,v)>K$.

**Linear forms.** Put $p=100u+90v$ and $q=91u+90v$. The inequalities in (3) give

$$90K\leq4q<4p\leq760K,\qquad p\equiv q\equiv u\ (\mathrm{mod}\ 9).$$

Here $p,q$ need not be coprime. It is $u,v$ that will be recovered as a primitive pair. Since $u$ is a unit modulo nine, choose $0\leq r<9$ with $ru\equiv h\ (\mathrm{mod}\ 9)$. Explicitly $r$ is the least nonnegative residue of $u^5 h$, as the sixth power of each unit is one.

## 5   Building both decimal rows

Assume $n\geq36$. Set $L=\lfloor n/4\rfloor$. Choose $k$ from $L+4,\ldots,2L+3$ and $j$ from $0,\ldots,L-1$. Write $m=n-k-1$. Then $j+4\leq\min(m,k)$. Put

$$K=10^j,\quad X=10^m,\quad B=10^k,\quad Z=10^{m-j-4},\quad Y=10^{k-j-4}.$$

In this construction $j$ controls the scale of the integer pair. It need not equal the logarithmic index of a reduced numerator in Section 3.

Use the survivors of Lemma 4 with their $p,q,r$. Independently choose $0\leq i<Z$ and $0\leq s<Y$ and set

$$t=432Z+9i+r,\qquad w=9(s+1)+r.\qquad (4)$$

For $z=p,q$ put $P_z=tz$ and $F_z=wz$. Both are congruent to $h$ modulo nine. Since $432Z\leq t<441Z$ and $0<w\leq18Y$, the bounds on the linear forms give

$$0.97X\leq P_z\leq8.4X,\qquad 0<F_z<B.\qquad (5)$$

Indeed $X=10000KZ$ and $B=10000KY$. Set

$$a_z=(P_z-h)/9,\qquad b_z=(hB-F_z)/9.$$

These are integers since $B\equiv1\ (\mathrm{mod}\ 9)$. By (5), $X\geq10000$ and $1\leq h\leq9$, we have $X/10\leq a_z<X$ and $0\leq b_z<B$. Thus $A_z=(10a_z+h)B+b_z$ has exactly $n$ digits.

**Verification.** Let $N=A_p,D=A_q$. We have $9A_z=(10tB-w)z$ and removal of $h$ decreases $A_z$ by $tzB$. Consequently $N>D$ and both the original and shortened pairs have ratio $p/q$. The shortened denominator is positive because $a_q>0$. We have constructed a mark at $k$.

## 6   Recovering the parameters and counting

**Lemma 5.** For $n\geq36$, $n^2 10^n\leq1200\cdot10^9 C_h(n)$.

**Proof.** Given the marked triple, read $k$ and the two decimal blocks on each side. They determine $P_p,P_q,F_p,F_q$. Subtraction gives

$$tu=(P_p-P_q)/9,\qquad tv=(P_q-91tu)/90.$$

Their gcd equals $t$ by (3), so $u,v$ are known. The exponent $j$ is also unique. The pair belongs to the square of side $10^j$ but at least one coordinate exceeds $10^j/4$. Two such ranges for distinct powers of ten cannot intersect.

Now $r$ is determined, $w=F_p/p$ and (4) determines $i,s$. This proves that every choice contributed a distinct triple. For each $k,j$ we have at least

$$\frac{K^2}{48}ZY=\frac{10^{n-9}}{48}$$

marks. There are $L^2$ index pairs and $L\geq n/5$, giving the claim.

**Proof of Theorem 1.** Lemmas 3 and 5 give the order of $C_h$. Since $C_h(n-1)\leq R_h(n)\leq C_h(n)$ by Lemma 2 and the definition, the same order holds for $R_h$. In particular, for $n\geq37$,

$$\frac{R_h(n)}{C_h(n)}\geq\frac{1}{96000000\cdot10^9}.$$

We used $n^2\leq4(n-1)^2$. The constant is deliberately conservative. No limiting fraction is asserted.

**Problem 5.3.** The ratio $C_h(n)/(n10^n)$ grows at least linearly, so neither of the proposed estimates in [1] holds. Determining a leading constant on the quadratic scale remains open here.

## 7   Formal verification and independent checks

**Definitions.** The predicate `Vertical.Mark` implements Definition 1.2 of [1]. It quantifies over both left and right digit blocks, enforces the exact length bounds and retains the position from the right. The equality of quotients uses integer cross multiplication with positive denominators. The type `Multiple` requires another mark for the same digit on the same pair and keeps the original mark in the count.

**Lean results.** In the namespace `Vertical`, `transfer` proves Lemma 2, `upper` proves Lemma 3, and `lower` proves Lemma 5 using `Sieve.enough` and `Lower.pack_inj`. The theorems `order` and `multiple_order` establish both estimates in (1). The negated little-o relation is `Vertical.counterexample`. The results `faster` and `no_constant` answer Problem 5.3.

**Enumeration.** A separate program groups integers by the digit at each position and the ratio of the original to the shortened integer, skipping zero shortened values. All $C_h,R_h$ counts through five digits agree with Tables 1 and 3 of [1]. For $h=1$ the counts are $(1,0),(159,2),(2387,317)$ at lengths three through five. The program also checked 3,464 instances of the injection.

A literature search through December 19, 2026 found no earlier resolution of Conjecture 5.1 or Problem 5.3. Priority remains uncertain.

### Reference

[1] M. Aliabadi. The exponential rarity of vertical cancellable fractions. Journal of Combinatorial Mathematics and Combinatorial Computing 131 (2026), 495–514. [DOI](https://doi.org/10.61091/jcmcc131-24) · [Definitions, p. 497](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf#page=3) · [Conjecture 5.1, p. 510](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf#page=16) · [Problems 5.3–5.4, p. 513](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf#page=19).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
