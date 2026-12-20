# Strict concavity of successive ratios for Sun polynomials

> Technical note for the Lean formalization. The main statement is [`Sun.journal`](../lean/Journal.lean). This study has not undergone journal peer review.

**Result.** We prove Brian Yi Sun’s Conjecture 4.7 on the ratios of a binomial sum. For every real weight $x\geq1$, the ratios are strictly concave from the fourth ratio onward. The negative second difference, after a fixed normalization, lies between explicit multiples of $n^{-3}$. We also locate the three parameter values at which the earlier log-concavity inequalities change sign. The arguments and finite certificates have been formalized in Lean 4.

## 1   The conjecture and its starting index

For $n\geq0$ put

$$R_n(x)=\sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\frac{x^k}{2k-1},\qquad r_n=\frac{R_{n+1}(x)}{R_n(x)}.\qquad (1)$$

We use ratios only for $n\geq1$. The constant term is $-1$. The next term $n(n+1)x$ makes the sum positive when $x\geq1$ and $n\geq1$.

**Theorem 1.** For every $x\geq1$ and every integer $n\geq4$,

$$r_n+r_{n+2}<2r_{n+1},\qquad r_n r_{n+2}< r_{n+1}^2.\qquad (2)$$

The first inequality implies the second by the arithmetic and geometric mean inequality. At $x=1$ the second is the strict form of [1, Conjecture 4.7]. The first triple is $(r_4,r_5,r_6)$. In the preceding triple the sign reverses, since

$$\left(\frac{329}{87}\right)^2 < \frac{87}{25}\cdot\frac{1359}{329}.$$

Zhi-Wei Sun introduced the underlying sequence [2]. Brian Yi Sun [1] proved monotonicity of its ratios. The issue here is the change of their increments. We control these increments by evolving two successive differences of the reciprocal ratio.

## 2   From the sum to a normalized recurrence

Write $R_n=R_n(x)$ and take binomial coefficients outside their range to be zero. Put $c_k=\binom{2k}{k}/(2k-1)$ and $g_{nk}=\binom{n+k}{2k}$. Choosing nested subsets gives $R_n=\sum_k c_k g_{nk}x^k$. Two uses of Pascal’s identity give

$$g_{n+2,k+1}-2g_{n+1,k+1}+g_{n,k+1}=g_{n+1,k}.$$

Write $\Delta^2 R_n=R_{n+2}-2R_{n+1}+R_n$. Thus $\Delta^2 R_n=x\sum_k c_{k+1}g_{n+1,k}x^k$. To eliminate the shift in $c$, use

$$(k+1)c_{k+1}=(4k-2)c_k,\quad (n+2-k)g_{n+2,k}=(n+2+k)g_{n+1,k}.$$

Indeed the coefficient of $x^{k+1}$ in the difference between the sides of (3), multiplied by $k+1$, is $-6c_k$ times the difference in the second identity. This proves

$$(n+3)\Delta^2 R_{n+1}-(n+1)\Delta^2 R_n=x[(4n+6)R_{n+2}-(4n+10)R_{n+1}].\qquad (3)$$

This also derives [1, Eq. (1.4)] at $x=1$ directly from the sum. Set

$$z=4x+2,\quad y=1/z,\quad F_n=r_n/z,\quad U_n=1/F_n,\quad V_n=U_n U_{n+1}.$$

The scale $z$ makes $0<y\leq1/6$. The following constants and coefficient functions depend only on $y$.

$$A=3/2-y,\quad B=y/2+3y^2,\quad b=y+y^2,$$

$$J_s=b-B/s,\qquad L_s=y^3(1-2/s).$$

Dividing (3) by $(n+3)z R_{n+2}$ after expansion yields the equation used throughout the proof, for $n\geq1$.

$$F_{n+2}=1+y-\frac{A}{n+3}-J_{n+3}U_{n+1}+L_{n+3}V_n.\qquad (4)$$

The product $V_n$ retains the dependence on the earliest of the four terms. Its coefficient is at most $1/216$, which will allow estimates with slack.

## 3   Scaled differences

Use the same sign convention for every sequence $w$.

$$D_n w=(n+1)(n+2)(w_n-w_{n+1}),$$

$$E_n w=(n+1)(n+2)(n+3)(w_n-2w_{n+1}+w_{n+2}).$$

Write $H=A-BU_{n+1}+2y^3V_n$, $g_a=(n+a)/(n+2)$ and $h_a=(n+a-1)(n+a)/[(n+1)(n+2)]$. Subtracting two copies of (4) gives

$$-D_{n+2}F=H+J_{n+4}g_4 D_{n+1}U-L_{n+4}h_4 D_n V.\qquad (5)$$

Subtracting once more, with the correct weights, gives

$$-E_{n+2}F=2H+J_{n+5}g_5 E_{n+1}U-L_{n+5}h_5 E_n V$$

$$-\frac{2B}{n+2} D_{n+1}U+\frac{4y^3(n+3)}{(n+1)(n+2)}D_n V.\qquad (6)$$

For example, the two correction terms arise from the change of $J_s$ and $L_s$ over the three indices. Both identities follow by collecting the coefficients of $U$ and $V$ separately. Taking reciprocals in the form $F_n U_n=1$ gives

$$D_n U=V_n(-D_n F),\qquad E_n U=V_n(-E_n F)+U_{n+1}(-D_{n+1}F)T_n,\qquad (7)$$

where $T_n=(n+1)(U_n-U_{n+2})$. Direct expansion of the product gives

$$D_n V=U_{n+1}\left(D_n U+\frac{n+1}{n+3}D_{n+1}U\right),\qquad (8)$$

$$E_n V=U_{n+1}E_n U+\frac{n+1}{n+4}U_{n+2}E_{n+1}U$$

$$+\frac{2(n+1)}{(n+2)(n+3)}(D_{n+1}U)^2.\qquad (9)$$

The square in (9) is nonnegative. This permits separate inductions for the two orders of differences.

## 4   Bounding the first difference

**Lemma 2.** For $n\geq10$ we have $0<U_n\leq5/4$ and $0\leq D_n U\leq4$. For $n\geq12$,

$$4/5\leq -D_n F\leq 5/2.\qquad (10)$$

**Proof.** Section 6 supplies the bounds on $U$ and $D U$ at 10 and 11. For $s\geq2$, the range of $y$ gives $0\leq B\leq1/6$, $B\leq b$, $0\leq J_s\leq b\leq1/5$ and $0\leq L_s\leq1/200$.

Suppose the bound on $U$ holds at $n,n+1$ with $n\geq10$. From (4),

$$F_{n+2}\geq 1+y-\frac{3}{26}-\frac{5}{4}(y+y^2)\geq\frac{4}{5}.$$

For the last inequality take $y\leq1/6$ in $y/4+5y^2/4$. This completes the first induction and gives $0<V_n\leq25/16$. Consequently

$$1\leq H\leq38/25.$$

Now suppose $0\leq D_i U\leq4$ at $i=n,n+1$. By (8), $D_n V$ lies in $[0,10]$. For $n\geq10$, $g_4\leq6/5$ and $h_4\leq2$. Thus (5) is bounded below by $1-2\cdot10/200$ and above by

$$\frac{38}{25}+\frac{1}{5}\cdot\frac{6}{5}\cdot4=\frac{62}{25}<\frac{5}{2}.$$

This proves (10) at $n+2$. Equation (7) gives $0\leq D_{n+2}U\leq125/32<4$, closing the induction. Finally

$$T_n=\frac{1}{n+2}\left(D_n U+\frac{n+1}{n+3}D_{n+1}U\right)\in[0,1]$$

for all $n\geq10$. This estimate will control the extra term in the reciprocal identity for the second difference.

## 5   Curvature on the infinite tail

**Theorem 3.** For all $x\geq1$ and $n\geq12$,

$$1\leq (n+1)(n+2)(n+3)(2F_{n+1}-F_n-F_{n+2})\leq9.\qquad (11)$$

**Proof.** We maintain $0\leq E_n U\leq20$, starting at $10,11$. Suppose these bounds hold at $n$ and $n+1$. Equation (9) and Lemma 2 yield

$$0\leq E_n V\leq \frac{5}{4}\cdot20+\frac{5}{4}\cdot20+\frac{1}{4}\cdot4^2=54,$$

using $2(n+1)/[(n+2)(n+3)]\leq1/4$. We have $g_5\leq5/4$, $h_5\leq2$. The unsigned coefficients of the last two terms of (6) satisfy

$$\frac{2B}{n+2}\leq\frac{1}{36},\qquad\frac{4y^3(n+3)}{(n+1)(n+2)}\leq\frac{1}{400}.$$

In particular the latter follows from $y^3\leq1/200$ and $8(n+3)\leq(n+1)(n+2)$. The right side of (6) is at least

$$2-\frac{2\cdot54}{200}-\frac{4}{36}>1,$$

and at most $76/25+(1/5)(5/4)20+10/400<9$. We obtain (11) at $n+2$. To pass back to $U$, use (7) at $i=n+2$. The second term has nonnegative factors and $T_i\leq1$. Hence

$$0\leq E_i U\leq\frac{25}{16}\cdot9+\frac{5}{4}\cdot\frac{5}{2}<20.$$

This completes the induction. Multiplication by $z>0$ proves strict concavity on the tail. Section 6 covers the remaining eight indices and proves both initialization statements, thereby completing Theorem 1.

## 6   Polynomial certificates for the initial indices

Let $t=x-1\geq0$ and $P_i=R_i(1+t)$. For a fixed index $i$ abbreviate the four consecutive polynomials by $a,b,c,d$, and write $z=6+4t$. The notation $p\preceq q$ means that all coefficients of $q-p$ are nonnegative. Write $p\prec q$ when its constant term is also positive.

**Concavity.** Clearing positive denominators in the first inequality in (2) reduces the check at each $4\leq i\leq11$ to

$$b^2c+abd\prec 2ac^2.$$

For $i=4$ the difference has constant coefficient $2491152$ and leading coefficient $1344$. All intermediate coefficients are positive as well.

**Initialization.** For $i=10,11$ put $k=(i+1)(i+2)$, $j=k(i+3)$, $s=z(acd+bc^2)$ and $w=2zb^2d$. We check

$$4za\preceq5b,\qquad b^2\preceq ac,\qquad kzac\preceq kzb^2+4bc,$$

$$w\preceq s,\qquad js\preceq jw+20bcd.$$

Indeed $D_i U=kz(ac-b^2)/(bc)$ and $E_i U=j(s-w)/(bcd)$. All the required bounds follow, including at $t=0$.

**Verification.** The file [`Initial.lean`](../lean/Initial.lean) supplies coefficient lists through $P_{14}$. It computes $P_1,P_2,P_3$ from (1) and checks (3) for the remaining rows. Each polynomial is a finite list evaluated in increasing degree order by Horner’s rule. [`Horner.lean`](../lean/Horner.lean) proves that addition, scaling, convolution and coefficient comparisons preserve the intended real identities and inequalities.

The closed Boolean checks in [`Seeds.lean`](../lean/Seeds.lean) use `decide +kernel`. Thus the parameter ranges over the whole half-line even in this finite step.

## 7   Exact transition of the first three tests

Define $G_i(x)=R_i R_{i+2}^3-R_{i+1}^3 R_{i+3}$. Its sign is that of $r_{i+1}^2-r_i r_{i+2}$ because the multiplier $R_i R_{i+1}^2 R_{i+2}$ is positive. Theorem 1 gives $G_i>0$ from $i=4$ on.

**Theorem 4.** For $i=1,2,3$ there is exactly one root $u_i$ of $G_i$ in $[1,\infty)$. The sign changes from negative to positive there. The table gives open isolating intervals, and the first and last degrees of the positive part in $t=x-1$.

| $i$ | Interval for $u_i$ | First degree | Last degree |
| --- | --- | --- | --- |
| 1 | $(5,9)$ | 8 | 10 |
| 2 | $(2,3)$ | 6 | 14 |
| 3 | $(33/32,17/16)$ | 1 | 18 |

**Proof.** Expansion gives $G_i(1+t)=t^m Q(t)-P(t)$, where $m$ is the first positive degree in the table, $P,Q$ have nonnegative coefficients, $P(0)>0$ and $\deg P<m$. For example the first row has

$$Q=504+432t+48t^2,\quad P(0)=14216,\quad [t^7]P=9344.$$

All coefficients and endpoint signs are checked by rational arithmetic in [`Phase.lean`](../lean/Phase.lean). Continuity gives a root in each interval. For $0\leq s<t$,

$$s^m P(t)<t^m P(s),\qquad Q(s)\leq Q(t).$$

The first inequality follows termwise with strictness from the constant term. Hence $G_i(1+s)\geq0$ forces $s>0$ and $G_i(1+t)>0$. This proves the claim. The three disjoint intervals determine the earliest strictly log-concave tail for every weight, including the change points.

## 8   Formal statement and reproducibility

The principal statement `Sun.journal` uses the unweighted sum directly and quantifies over every integer $n\geq4$. In particular the inequality is centered at ratio index $n+1$. The polynomial form (1) and the unweighted form are identified by `Sun.raw_eq`. The strict failure for the triple beginning at $3$ is `Sun.sharp`.

The structural part is split across [`Recurrence.lean`](../lean/Recurrence.lean), [`Dynamics.lean`](../lean/Dynamics.lean) and [`Differences.lean`](../lean/Differences.lean). The estimates in Sections 4 and 5 correspond to `Sun.du_bound`, `Sun.eu_bound` and `Sun.curvature`. The passage to unscaled ratios is `Sun.strict_concavity` followed by `Sun.strict_log`.

For the parameter classification, `Sun.gap_id` verifies the denominator factor. `Sun.classification` includes the three strict sign transitions of Section 7 and positivity for all later indices. Its auxiliary result `Sun.Poly.single_cross` proves the one-crossing criterion by induction on coefficient lists.

The independent script [`check.py`](../scripts/check.py) regenerates the finite inequalities from (1) with exact rational arithmetic.

**Scope.** The adjacent question [1, Conjecture 4.8] concerns iteration of a different operator and is outside the theorem. The literature search did not locate an earlier resolution of 4.7. The formal verification concerns mathematical validity.

### References

[1] B. Y. Sun. [On a ratio monotonicity conjecture of a new kind of numbers](https://doi.org/10.1186/s13660-018-1614-1). Journal of Inequalities and Applications 2018, 24. See [Conjecture 4.7, p. 9](https://journalofinequalitiesandapplications.springeropen.com/counter/pdf/10.1186/s13660-018-1614-1.pdf#page=9).

[2] Z.-W. Sun. [Two new kinds of numbers and related divisibility results](https://arxiv.org/pdf/1408.5381). Colloquium Mathematicum 154 (2018), 241–273.
