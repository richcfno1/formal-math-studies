# Proof guide for the vertical cancellation theorem

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

The published definitions and conjecture are on [p. 497](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf#page=3) and [p. 510](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf#page=16). All Lean names below are in `Vertical`.

## 1. Transfer between lengths

Given a mark $k$, write $B=10^k$ and $N=(10a+h)B+b$, with $0\le b<B$. The shortened numerator is $N'=aB+b$. Duplicating the digit gives $N^*=N+10(N-N')$. The denominator obeys the same rule. Consequently $ND'=DN'$ implies $N^*D=D^*N$. Either of two adjacent positions restores the original pair. Retain $k$ as the mark. Since deletion at $k$ recovers the original triple, `transfer` gives $C_h(n)\le R_h(n+1)$.

## 2. Uniform upper bound

For $D=(10c+h)B+d$ the drops upon deletion are $(9a+h)B,(9c+h)B$. The reduced ratio of $9a+h=tp$ to $9c+h=tq$ is $p/q=N/D$, hence $p\mid N$. The offset $9N-10tpB=9b-hB$ cannot vanish, because $9$ and $B$ are coprime and $h=9$ would force $b=B$. Record a sign and an integer $w>0$ so $9N=10tpB\pm pw$. Given $p,q,t,w$ and the sign, the original pair is determined.

For $j=\lfloor\log_{10}p\rfloor$, $p,q<10^{j+1}$, $t<10^{n-k-j}$ and $w<10^{k+1-j}$. Together with the sign these yield at most $2000\cdot10^n$ codes per pair $(k,j)$, proving `upper`.

## 3. Uniform lower bound

For $n\ge36$ put $L=\lfloor n/4\rfloor$. Use $L+4\le k\le2L+3$ and $0\le j<L$, independently. Write $m=n-k-1$, $K=10^j$, $Z=10^{m-j-4}$ and $Y=10^{k-j-4}$.

From $[1,K]^2$ discard the square of side $\lfloor K/4\rfloor$, pairs with $3\mid u$, pairs with both entries even, and pairs with a common divisor $d\ge4$. The costs are bounded by $K^2$ times $1/16,1/3,1/4,1/3$ respectively. The last estimate follows by summing $1/(d(d-1))$. Thus `Sieve.enough` gives at least $K^2/48$ surviving coprime pairs.

Take $p=100u+90v$, $q=91u+90v$ and $r=u^5h\bmod9$. Here $p,q$ may have a common factor. For $0\le i<Z, 0\le s<Y$ let $t=432Z+9i+r$ and $w=9(s+1)+r$. For $z=p,q$, the quantities $tz,wz$ are both congruent to $h$ modulo nine, $0.97\cdot10^m\le tz\le8.4\cdot10^m$ and $0<wz<B$. Use the row

$$A_z=(10a_z+h)B+b_z,\qquad a_z=(tz-h)/9,\qquad b_z=(hB-wz)/9.$$

It has exactly $n$ digits, $9A_z=(10tB-w)z$, and deletion decreases it by $tzB$. Thus $(A_p,A_q,k)$ is marked.

From the left blocks recover $tp,tq$ and hence $tu,tv$. Their gcd equals $t$. The recovered $u,v$ satisfy $K/4<\max(u,v)\le K$, determining the power of ten $K$. Now $r$ is known, the right blocks give $w$, and the parameters $i,s$ are forced. The injection `Lower.pack_inj` therefore contributes at least $K^2ZY/48=10^{n-9}/48$ marks per index pair. With $L^2\ge n^2/25$ this proves `lower`.

## 4. Consequences

For $n\ge37$, applying the lower bound at $n-1$ and transfer gives $n^2 10^n\le48000\cdot10^9 R_h(n)$. Combined with the upper bound, this proves `fraction` and `counterexample`. The asymptotic estimates in Problem 5.3 are impossible since $C_h(n)/(n10^n)$ grows at least linearly. The two leading constants and convergence of the fraction are not addressed.
