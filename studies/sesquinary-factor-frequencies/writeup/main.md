# Uniform factor frequencies of the Thue–Morse word in base 3/2

> Technical note for the Lean formalization. The main statement is [`SQ.conjecture7`](../lean/Conjectures.lean). This study has not undergone journal peer review.

**Result.** We establish Dekking’s Conjectures 7–9 for the parity of the unscaled base $3/2$ digit sum. Every finite binary word has a limiting frequency, unchanged by complementation or reversal. The limits for $00$ and $01$ are $1/10$ and $4/10$. Even along any fixed arithmetic progression the limits exist and are rational. Pairing consecutive terms on progressions yields a simultaneous contraction. A telescoping argument then controls all finite windows. The proofs have been checked in Lean.

## 1   Words and statements

Positions start at zero. Write $n=\sum_i d_i(3/2)^i$ with $d_i\in\{0,1,2\}$ and put $X_n=\sum_i d_i\bmod 2$. The first digit is $n\bmod 3$ by clearing powers of two and reducing modulo three. The remaining digits represent $2\lfloor n/3\rfloor$, strictly smaller for $n>0$. This gives existence and uniqueness up to leading zeros. In particular there is no overall factor of $1/2$ in the expansion [1]. Let $t_n=X_{2n}$. Then

$$X_{3n}X_{3n+1}X_{3n+2}=t_n\overline{t_n}t_n,\qquad t_{3n}t_{3n+1}t_{3n+2}=t_{2n}t_{2n}\overline{t_{2n+1}}. \qquad (1)$$

For $w=X,t$ and a binary word $v$ of length $l$, write $P_v(u)$ for the indicator that $u$ starts with $v$. For a test $P$ of the first $l$ bits, valued in $[0,1]$, set

$$A_{w,P}(p,d,N)=\frac{1}{N}\sum_{i=0}^{N-1} P(w_{pi+d}\,w_{pi+d+1}\cdots). \qquad (2)$$

**Theorem 1.** If $3\nmid p$, (2) converges uniformly over $d\geq0$ to a common value $\mu_w(P)$ independent of $p$. The distribution is invariant under complementation and reversal. For every positive $p$ and fixed $d$, convergence remains uniform under replacement of $d$ by $d+pu$ for any $u\geq0$. For $P_v$ these limits are rational with a common denominator depending only on $l$.

## 2   Ancestors and protected mismatches

Cassaigne, Espinoza, Rigo and Stipulanti [2] proved symbol balance for $t$ and studied recurrence and symmetries. Their §4 reports experiments for pairs and discusses the problem of longer factors. Our proof starts from a uniform estimate on arithmetic progressions. Put $F(n)=\lfloor2n/3\rfloor$, $R=F^k$ (iteration), $M=3^k$ and $q=2^k$. The second rule of (1) copies the bit at $F(n)$, flipping it just when $n\equiv2\pmod{3}$. For all $a,n\geq0$ this gives

$$R(Mn+a)=qn+R(a),\quad t_{Mn+a}=t_a\oplus t_{R(a)}\oplus t_{qn+R(a)}. \qquad (3)$$

Indeed, after one step the two indices $Mn+a$ and $a$ differ by $2\cdot3^{k-1}n$ and have used the same flip. Iteration proves both identities. The analogous bit identity for $X$ uses $M=3^{k+1}$ and $R(a)=F^k(\lfloor a/3\rfloor)$, with $X$ replacing the first two occurrences of $t$ in (3). In either case $R$ is nondecreasing and $R(a+M)=R(a)+q$. Cancellation of two shifted sums gives

$$\sum_{j<M} (R(j+h)-R(j))=\sum_{j<h}(R(M+j)-R(j))=hq. \qquad (4)$$

Fix $3\nmid p$ and use the profile for $t$. Call $j$ protected when $t_j\ne t_{j+p}$ and $R(j)=R(j+p)$. By (3) this mismatch persists at every $j+Mn$.

Every ten consecutive positions contain a mismatch at distance $p$. Indeed, adjacent bits agree at positions $a\equiv0\pmod{3}$ and disagree at $a\equiv1,5\pmod{9}$ by (1). Among nine successive candidate edges choose $a$ with $a+p\equiv1$ or $5$ modulo nine so that $3\mid a$. Agreement throughout the ten positions would preserve this edge, a contradiction.

There are at least $(M-9)/10$ mismatches. At most $pq$ fail protection by (4). Choose $k=80p$. The elementary induction $(k+2)2^k\leq2\cdot3^k$ gives $M\geq40pq$, so at least $M/40$ residues are protected.

## 3   Uniform cancellation

Write $f(n)=(-1)^{t_n}$. For $b\geq0$ let $B(b)$ assert that for each $3\nmid p$ there is $C_p\geq0$ such that for every $d,N\geq0$,

$$\left|\sum_{i<N} f(pi+d)\right|\leq bN+C_p. \qquad (5)$$

**Lemma 2.** $B(b)$ implies $B(39b/40)$.

Fix $p$ and take $k,M,q$ from §2 for this $p$. For $H(i)=f(pi+d)$ set $G(i)=H(i)+H(i+1)$. In $MB$ terms split $i=Ms+j$ with $0\leq j<M$ and $0\leq s<B$. Because $p$ is a unit modulo $M$, the residues $(pj+d)\bmod M$ run through all classes. On at least $M/40$ columns every $G(Ms+j)$ vanishes by protection.

On each remaining column the first summand has the form $f(Mps+a)$, $a=pj+d$, and the second uses $a+p$. Formula (3) gives

$$f(Mps+a)=(-1)^{t_a+t_{R(a)}} f(qps+R(a)).$$

The sign is independent of $s$. Thus the absolute column sum is at most $2(bB+C_{qp})$ since $3\nmid qp$. Summation now gives

$$\left|\sum_{i<MB}G(i)\right|\leq 2(39/40)bMB+2MC_{qp}.$$

At most $M$ leftover terms cost $2M$. The sum of $G$ differs from twice the sum of $H$ by $H(N)-H(0)$. Dividing by two proves the lemma with new constant $MC_{qp}+M+1$. The allowance for constants depending on $p$ is essential because the proof changes the common difference.

Starting with $B(1)$ and iterating yields $B(\varepsilon)$ for every $\varepsilon>0$. The Lean proof uses $(40+r)(39/40)^r\leq40$. The argument takes the number of contractions first and the sample length second, with no requirement that the constants remain bounded during iteration.

## 4   Passing to arbitrary windows

Use the appropriate $M,q,R$ from §2 for $w=t$ or $X$. Denote the suffix at $r$ by $u_r$ and put $\bar P(u)=P(\bar u)$, where the bar flips all bits. Define

$$a_r=\frac{P(u_r)+\bar P(u_r)}{2},\qquad c_M=\frac{1}{M}\sum_{r<M}a_r.$$

If $R(r+l)=R(r)$, monotonicity makes the ancestor constant throughout the window of length $l$. By (3) all bits are either copied or complemented. Thus the centered test on this column is

$$P(u_{Mn+r})-a_r=(-1)^{t_{R(r)}}\frac{P(u_r)-\bar P(u_r)}{2}f(qn+R(r)).$$

For (2) and $i=Ms+j$ write $pj+d=MD+r$. Then $n=ps+D$. Lemma 2 bounds the absolute centered sum on a good column by $\varepsilon B+C_{qp}$ for $B$ entries. On other columns we may add $(R(r+l)-R(r))B$ to this bound since each centered term is at most one in absolute value.

Sum over $j$. Permutation of residues replaces the centers by $c_M$, and (4) bounds the total extra cost by $lqB$. Choose $k$ so large that $lq\leq\varepsilon M$. Including the incomplete final block gives

$$N|A_{w,P}(p,d,N)-c_M|\leq2\varepsilon N+MC_{qp}+M. \qquad (6)$$

The same center works for $\bar P$. For each $\varepsilon$ the two sequences of averages therefore lie eventually within $3\varepsilon$ of a common point, uniformly in $d$. The sequence at $d=0$ is Cauchy. Completeness and (6) give the same limit for both tests uniformly in $d$. Finally $pA_{w,P}(1,0,pN)=\sum_{j<p}A_{w,P}(p,j,N)$ identifies it with the ordinary mean $\mu_w(P)$.

In particular $P_v$ and $P_{\bar v}$ have identical frequencies. Counting starts up to $N-1$ permits overlap with the end of a prefix. Restricting to occurrences wholly inside costs at most $l$ positions and has the same limit.

## 5   Exact recursion and rationality

For $w=t,X$ let $s=2,1$ respectively and $L(n)=\lfloor sn/3\rfloor$. Write $Q_d P$ for the test obtained by feeding $P$ the bits of $u$ at offsets $L(d+j)-L(d)$, flipped precisely when $(d+j)\bmod 3=s$. For $l\geq1$ this needs $m_d=1+L(d+l-1)-L(d)$ input bits. By (1), sampling $w$ at $3i+d$ uses this test on $t$ at $si+L(d)$. By §4,

$$3\mu_w(P)=\mu_t(Q_0 P)+\mu_t(Q_1 P)+\mu_t(Q_2 P). \qquad (7)$$

For now use $w=t$ and write $\nu=\mu_t$. At length two let $P_{ab}$ denote the test on $ab$. The three input pairs are $(u_0,u_0)$, $(u_0,\bar u_1)$ and $(\bar u_0,u_1)$. The last two have equal means by complement symmetry. The first uses a balanced single bit. Therefore

$$3\nu(P)=\frac{P_{00}+P_{11}}{2}+2\nu(Q_1P).$$

Since $Q_1^2P=P$, we solve this equation and its partner. Substituting into (7) for $X$, where the pairs are $(u_0,\bar u_0)$, $(\bar u_0,u_0)$ and $(u_0,u_1)$, yields

$$10\nu(P)=3P_{00}+2P_{01}+2P_{10}+3P_{11},$$

$$10\mu_X(P)=P_{00}+4P_{01}+4P_{10}+P_{11}. \qquad (8)$$

At length three for $t$, $Q_0,Q_2$ use only two bits and $Q_1$ flips just the middle bit. Put $b(P)=\nu(Q_0P)+\nu(Q_2P)$. Equation (7) and its partner imply $8\nu(P)=3b(P)+b(Q_1P)$. Thus every indicator has denominator dividing 80 at this width. For $l\geq4$, all widths are at most $\lfloor2l/3\rfloor+1<l$. This is a terminating recursion.

## 6   Denominators and progressions

Define $D(0)=D(1)=D(2)=10$, $D(3)=80$ and

$$D(l)=3D(\lfloor 2l/3\rfloor+1)\quad(l\geq4). \qquad (9)$$

By induction on the allowed width, the mean of every indicator of the first $l$ bits in $t$ has denominator dividing $D(l)$. A shorter test can always ignore extra bits. Since the three tests for $X$ have width at most $l$, their average has denominator dividing $3D(l)$.

For a general progression of step $3p$, write $Q_d$ using the actual offset $d\geq0$. The identity of sampled tests holds for every $N$ and every shift $u$,

$$A_{w,P}(3p,3pu+d,N)=A_{t,Q_dP}(sp,spu+L(d),N).$$

The step decreases strictly and the width does not increase. Pullback commutes with complementation. Iterating until the step is prime to three proves the uniformity, complement and denominator claims of Theorem 1 with $3D(l)$ valid in both words. The limit may depend on the chosen progression.

## 7   Reflection

Write $P^*$ for $P$ applied to the reversed length $l$ window, and $\Delta_w(P)=\mu_w(P)-\mu_w(P^*)$. For each $d=0,1,2$ choose $e$ in the same range satisfying

$$e+d+l-1\equiv 3-s\pmod{3}.$$

Then $d\mapsto e$ permutes the phases. In the two opposite windows the flip conditions agree since the residue $s$ is fixed by reflection. For $a+b=e+d+l-1$, the remainder of $s(a+b)$ is two modulo three. Thus $L(a)+L(b)=L(a+b)$. Comparing $a=e+l-1-j$ with $a=e$ shows that the two sampled offsets add to $m_d-1$. Consequently $Q_e(P^*)=(Q_dP)^*$, with reversal on the right taken at width $m_d$.

## 8   Completing the proof

Subtract the two versions of (7) and permute the three phases. For positive widths the result is

$$3\Delta_w(P)=\sum_{d=0}^{2}\Delta_t(Q_dP). \qquad (10)$$

For $t$ the discrepancy is zero in widths at most two by (8) or triviality. At width three the outer terms vanish and $3\Delta_t(P)=\Delta_t(Q_1P)$. Applying this twice gives $9\Delta_t(P)=\Delta_t(P)$ by the involution. All larger widths follow by induction. Equation (10) now handles $X$ as well. This proves Theorem 1.

For example, the recursion gives $\mu_X(010)=3/10$, $\mu_X(001)=1/10$, $\mu_t(010)=1/20$ and $\mu_t(001)=3/20$. An independent exact arithmetic implementation checks 96 distributions for the two words through width 48. These examples illustrate the recursion.

## 9   Scope of verification

The Lean project starts from the real value of a digit list. The theorem `SQ.original` identifies the bit for every valid expansion. The file [`Factors.lean`](../lean/Factors.lean) connects list equality and finite cardinalities to (2). Theorems `SQ.conjecture7`, `SQ.conjecture8` and `SQ.conjecture9` are the journal statements. `SQ.arithmetic` proves the progression theorem. The development uses Mathlib [3]. The script [`check.py`](../scripts/check.py) is supplementary.

The argument concerns these two words. It leaves the general block substitution questions from [2] open. Public searches cannot certify priority.

### References

[1] F. M. Dekking, [The Thue–Morse Sequence in Base 3/2](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf), Journal of Integer Sequences 26 (2023), Article 23.2.3, pp. 1–4.

[2] J. Cassaigne, B. Espinoza, M. Rigo and M. Stipulanti, [Symbols frequencies in the Thue–Morse word in base 3/2 and related conjectures](https://arxiv.org/pdf/2602.21895#page=35), arXiv:2602.21895 (2026), §4, pp. 35–36.

[3] Mathlib contributors, [Mathlib for Lean 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
