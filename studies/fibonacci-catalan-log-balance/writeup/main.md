# Strict log-balancedness of the Fibonacci–Catalan convolution

> Technical note for the Lean formalization. The main statement is [`CF.explicit_statement`](../lean/KowitzZhao.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 26 of Kowitz and Zhao on the binomial convolution of the Fibonacci and Catalan numbers. Both defining inequalities are strict. We split the convolution into two real translates of the Catalan sequence. An invariant interval for successive quotients separates the main translate from the smaller one. A second recurrence gives an explicit error bound for the normalized Turán difference, uniformly on a rectangle of real shifts. All the inequalities, including the finite initial range, have been verified in Lean 4.

## 1. The conjecture and the result

Let $F_0=0$, $F_1=1$, and $F_{k+2}=F_{k+1}+F_k$. Write $C_j=\binom{2j}{j}/(j+1)$ for the Catalan numbers. The sequence in [1, p. 20], also recorded as A277220 [2], is

$$a_n=\sum_{k=0}^n\binom{n}{k} F_k C_{n-k}.\qquad (1)$$

It starts with $0,1,3,11,43,180,790,3590$. The conjecture starts the sequence at index one. The term with $k=n$ in (1) already gives $a_n>0$ for every $n\geq 1$.

**Theorem 1.** The sequence $(a_n)_{n\geq 1}$ is strictly log-convex and $(a_n/n!)_{n\geq 1}$ is strictly log-concave. Equivalently, for every $n\geq1$,

$$1<\frac{a_n a_{n+2}}{a_{n+1}^2}<1+\frac{1}{n+1}.\qquad (2)$$

The upper bound follows from factorial normalization, since $n!(n+2)!/((n+1)!)^2=(n+2)/(n+1)$. This places the first comparison at the middle index two.

**Theorem 2.** For $n\geq 50$ we have the effective estimate

$$\left|n^2\left(\frac{a_n a_{n+2}}{a_{n+1}^2}-1\right)-\frac{3}{2}\right|\leq\frac{100}{n}.\qquad (3)$$

The proof gives the same bound for a two-parameter family introduced below. A leading asymptotic equivalent for $a_n$ by itself would leave open the sign of the small difference in (2). Our proof controls that difference directly.

## 2. A three-term recurrence for the translates

For a real shift $x$ and a sequence $z$, set

$$T_n(z)=\sum_{k=0}^n\binom{n}{k} x^{n-k}z_k,\qquad B_n(x)=T_n(C).$$

For two shifts define $D_n=B_n(x)-B_n(y)$. With $\varphi=(1+\sqrt{5})/2$ and $\psi=(1-\sqrt{5})/2$, Binet's formula and reversal of the index in (1) give

$$(\varphi-\psi)a_n=B_n(\varphi)-B_n(\psi).\qquad (4)$$

Throughout the proof the parameters vary independently over

$$\frac{3}{2}\leq x\leq\frac{5}{3},\qquad -1\leq y\leq-\frac{1}{2}.\qquad (5)$$

This includes $(\varphi,\psi)$. Multiplication of an entire sequence by a positive constant preserves all the ratios in (2) and (3).

**Lemma 3.** Write $A_n=B_n(x)$, $s=x+4$. Then $A_0=1$, $A_1=x+1$ and, for every real $x$ and $n\geq0$,

$$(n+3)A_{n+2}=[(2x+4)(n+1)+2x+2]A_{n+1}-xs(n+1)A_n.\qquad (6)$$

**Proof.** Define $(Sz)_k=z_{k+1}$ and $(Wz)_k=kz_k$. Pascal's identity and the identity $k\binom{n+1}{k}=(n+1)\binom{n}{k-1}$ for $k\geq1$ imply

$$T_{n+1}(z)=xT_n(z)+T_n(Sz),\qquad T_{n+1}(Wz)=(n+1)T_n(Sz).$$

Apply $T_{n+1}$ to the Catalan recurrence $(k+2)C_{k+1}=(4k+2)C_k$. This gives

$$(n+1)T_n(S^2C)+2T_{n+1}(SC)=4(n+1)T_n(SC)+2A_{n+1}.$$

Substitute $T_j(SC)=A_{j+1}-xA_j$ twice and collect the three coefficients to obtain (6).

For the rest of the proof write $H_n=B_n(y)$, so $D_n=A_n-H_n$. The last coefficient in (6) has opposite signs for the two shifts in (5). This allows a particularly simple upper bound for $H_n$.

## 3. Bounds for the two shifts

**Lemma 4.** Under (5), $A_n>0$ and, for $n\geq4$,

$$\frac{2n}{2n+3}\leq\frac{A_{n+1}}{sA_n}\leq\frac{2n+1}{2n+4}.\qquad (7)$$

**Proof.** Write $L_n=(2n+3)A_{n+1}-2nsA_n$ and $U_n=(2n+1)sA_n-(2n+4)A_{n+1}$. For $n=4$ expansion gives

$$L_4=14+18x+6x^2-4x^3-9x^4+3x^5,$$

$$U_4=6x+12x^2+12x^3+12x^4-3x^5.$$

For $L_4$, set $u=x-3/2\in[0,1/6]$. Terms of degree three and above in $u$ are positive multiples of powers of $u$. The remaining expression is $(583-1170u-1032u^2)/32>0$. Also $U_4>0$ since $x<4$. Inserting (6) gives the two identities

$$2n(n+3)L_{n+1}=(2n+5)x(n+1)L_n+[12n-3(n+5)x]A_{n+1},$$

$$(2n+1)(n+3)U_{n+1}=(2n+6)x(n+1)U_n+3(n+3)xA_{n+1}.$$

The bracket is at least $7n-25>0$ for $n\geq4$. Thus both bounds propagate.

**Lemma 5.** We have $A_n\geq(11/2)^n/n^2$ for $n\geq4$ and $0\leq H_n\leq(7/2)^n$ for $n\geq0$.

The first bound holds by evaluation at $n=4$ and $x=3/2$, since the coefficients of $A_4$ are positive. Induct using (7) and $2n/(2n+3)\geq n^2/(n+1)^2$. For the second, both right-hand coefficients of (6) at $y$ are nonnegative. With $b=7/2$ the surplus of the candidate upper bound, divided by $b^n$, is

$$(n+1)(-y-1/2)(7/2-y)+35/2-7y\geq0.$$

The cases $H_0=1$ and $H_1=y+1$ start the induction. In particular $H_n/A_n\leq n^2(7/11)^n$ for $n\geq4$. This separation will let us transfer second-order estimates to the difference of the shifts.

## 4. Proof of strict log-balancedness

Set $P=A_{n+1}^2$, $Q=A_nA_{n+2}$, $U=D_{n+1}^2$ and $V=D_nD_{n+2}$. Dividing the consecutive inequalities in (7) gives

$$1+\frac{3}{(2n+1)(2n+5)}\leq\frac{Q}{P}\leq1+\frac{9}{2n(2n+6)}.\qquad (8)$$

For $n\geq36$ put $M=5n^2$. Lemma 5 gives $MH_j\leq A_j$ at every $j\geq n$, since $5j^4(7/11)^j\leq1$. This last bound holds at $36$ and propagates by $(1+1/j)^4\leq(11/10)^4<11/7$. Consequently

$$(1-2/M)P\leq U\leq P,\qquad (1-2/M)Q\leq V\leq Q.\qquad (9)$$

Indeed each individual factor retains at least a proportion $1-1/M$. Lower and upper bounds on $V/U$ follow by multiplying the left side of (8) by $1-2/M$ and dividing the right side by the same quantity. Simplification gives

$$1+\frac{1}{4n^2}<\frac{V}{U}<1+\frac{3}{n^2}\qquad(n\geq36).\qquad (10)$$

After the positive denominators are cleared the required signs reduce to $8n^2-156n-89>0$ and $7n^4+156n^3-24n^2-72n>0$.

By (4), inequality (10) implies (2) since $3(n+1)<n^2$ in this range. For $1\leq n<36$ we evaluate (1) exactly. Define $p_n=a_na_{n+2}-a_{n+1}^2$ and $q_n=a_{n+1}^2-(n+1)p_n$. The first checks are

| $n$ | $p_n$ | $q_n$ |
| --- | --- | --- |
| 1 | 2 | 5 |
| 2 | 8 | 97 |
| 3 | 131 | 1325 |
| 4 | 1570 | 24550 |
| 5 | 22100 | 491500 |

Section 6 describes the kernel computation verifying $p_n,q_n>0$ for all 35 indices. This proves Theorem 1.

## 5. The sharp uniform limit

The gap in (7) has order $n^{-2}$, the same order as the quantity we want to estimate. To make this gap smaller, consider $v=8n+c$ and the residual $R_n=vsA_n-(v+12)A_{n+1}$. Substitution of (6) shows that the coefficient of $A_{n+1}$ on the right in the recurrence below would have slope $48(x+c-4)$ in $n$. Choosing $c=4-x$ cancels this term and gives

$$(n+3)vR_{n+1}=(v+20)x(n+1)R_n+30xsA_{n+1}.\qquad (11)$$

**Lemma 6.** For $n\geq4$, $0\leq n^2R_n\leq200A_{n+1}$.

At the initial index $R_4=10x+24x^2+30x^3+40x^4-15x^5$ is positive by (5). The upper bound follows by expanding $200A_5-16R_4$, whose coefficients are all positive. The lower bound propagates by (11). For the upper bound, (7) gives $A_{n+2}\geq4A_{n+1}$. It therefore suffices that

$$200(v+20)x(n+1)^3+30xs(n+1)^2 n^2\leq800(n+3)vn^2.$$

Use $8n\leq v\leq8n+4$, $30xs\leq300$, $x\leq5/3$ and $n+1\leq5n/4$. After division by $n^3(n+3)$ the left side is at most $200\cdot8\cdot(5/3)(5/4)^3+300(5/4)^2<6400$, as required.

Put $d=v(v+20)$ and $\Delta=d(Q-P)-96P$. Elimination of $s$ from consecutive residuals yields

$$\Delta=(v+8)R_n A_{n+1}-vR_{n+1}A_n.$$

By (8) we have $Q\leq2P$. Lemma 6, $v\leq9n$ and $v+8\leq11n$ give $-3600nP\leq n^2\Delta\leq2200nP$. Now $64n^2\leq d\leq64n^2+248n$. In the identity

$$d\left[n^3(Q-P)-\frac{3}{2} nP\right]=n^3\Delta-\frac{3}{2} n(d-64n^2)P$$

the right side has magnitude at most $(3600+372)n^2P$. Thus the bracket has magnitude at most $80P$.

## 6. Transfer, verification and sources

For $n\geq50$, use $M=n^3$ in (9). Lemma 5 now requires $j^5(7/11)^j\leq1$ for $j\geq n$. Verify at 50 and use $(21/20)^5<11/7$. For $E(P,Q)=n^3(Q-P)-\frac{3}{2} nP$ we have

$$E(U,V)-E(P,Q)=(n^3+\frac{3}{2} n)(P-U)-n^3(Q-V).$$

Each term on the right before subtraction lies between zero and $4P$ by (9) and $Q\leq2P$. Hence $|E(U,V)|\leq84P\leq100U$. Division by $nU>0$ gives (3) with $D$ in place of $a$. The estimate is uniform on (5). In particular the normalized difference tends to $3/2$, and (4) proves Theorem 2.

**Formal verification.** The Lean statement `CF.explicit_statement` uses the Mathlib definitions of the binomial coefficients and the Catalan and Fibonacci numbers. It tests log-convexity and factorial-normalized log-concavity separately over the reals. The strict integer comparisons are `CF.triple`. The quantitative estimates are `CF.window` and `CF.uniform_estimate`.

In [`Prefix.lean`](../lean/Prefix.lean) the identity `CF.quick_eq` proves a faster evaluation of (1) using factorial quotients and fast doubling. The command `decide +kernel` verifies every comparison for indices 1 through 35. No asymptotic input or external numerical oracle is needed. The uniform limit in `CF.uniform_limit` places the choice of the starting index before the quantifiers on both real shifts. Thus a single index works for the whole rectangle at any prescribed positive tolerance.

The [supplementary check](../scripts/check.py) verifies the first 100 comparisons by direct convolution.

### References

[1] K. Kowitz and F.-Z. Zhao, [The Log-Balancedness of the Sequences for the Product of Fibonacci and Some Combinatorial Numbers](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20), Journal of Integer Sequences 29 (2026), Article 26.5.8, 1–22. See p. 1 for the definition and p. 20 for Conjecture 26.

[2] OEIS Foundation Inc., [A277220, Exponential convolution of Fibonacci and Catalan numbers](https://oeis.org/A277220). The sequence entry supplies background and a check on the initial terms. The recurrence (6) is proved here directly.
