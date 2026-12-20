# The exact minimum of a four-variable Jacobsthal–Tverberg sum

> Technical note for the Lean formalization. The main statement is [`Floors.four_conjecture`](../lean/Four.lean). This study has not undergone journal peer review.

**Result.** We prove the lower-bound conjecture in Section 4 of Thanatipanonda and Wong [1], determine the minimum for every modulus and classify all tuples attaining it. The proposed bound is sharp except for moduli exceeding one that are congruent to one modulo three. The proof treats the length of summation as a fifth step of a finite difference. A slope bound confines optimizers to a box, where the excesses of pair sums control the contribution of triples.

## 1   The problem and the result

Let $m$ be a positive integer. Choose $a_1,\ldots,a_4,K$ independently from $\{0,\ldots,m-1\}$. Repeated values have distinct indices. For $I=\{1,2,3,4\}$ put

$$S=\sum_{k=0}^K\sum_{J\subseteq I}(-1)^{4-|J|}\left\lfloor\frac{k+\sum_{j\in J}a_j}{m}\right\rfloor.\qquad (1)$$

Just before Theorem 15, [1, p. 15] conjectures $S\geq-3\lfloor m/3\rfloor$. Write $m=3q+r$, with $0\leq r\leq2$, and $X=(a_1,a_2,a_3,a_4,K+1)$.

**Theorem.** For $m\geq3$, the minimum and all equality cases are given below. In the third column choose five entries from $\{q,q+1\}$ with exactly $j$ entries equal to $q+1$. Use any permutation, and optionally replace every entry $x$ by $m-x$.

| Remainder $r$ | Minimum of $S$ | Allowed $j$ |
|---|---|---|
| $0$ | $-m$ | $0$ |
| $1$ | $2-m$ | $1,2$ |
| $2$ | $2-m$ | $3,4$ |

For $m=1,2$ the minimum is zero, attained precisely when $X$ contains $0$ or $m$. Thus the conjecture holds in its full stated range. When $3\mid m$, the two constant tuples also give the $n=4$ case of [1, Conjecture 17(1)]. The larger dimensions in that conjecture are outside the scope of this theorem.

## 2   Symmetry and the slope at a short step

For a function on the integers let $\Delta_a f(x)=f(x+a)-f(x)$ and write $\Delta_X$ for the product of the commuting differences. Let $F(0)=0$ and $F(x+1)-F(x)=\lfloor x/m\rfloor$. Telescoping the sum in (1) gives

$$E(X)=-\Delta_X F(0)=-S.\qquad (2)$$

The identities $F(x+m)=F(x)+x$ and $F(-x)=F(x)+x$ follow by taking unit differences and evaluating at zero. A difference of order at least two kills affine functions, so replacing any step of (2) by a congruent integer preserves $E$. Negating all steps replaces $F$ by $F(-\,\cdot\,)$ at the origin. Consequently

$$E(m-X)=E(X),\qquad m-X=(m-x)_{x\in X}.\qquad (3)$$

We can now work in $[0,m]^5$. A boundary entry $0$ or $m$ gives zero. For the small moduli the sole remaining possibility is $m=2$ with all entries one, giving $E=-4$. Henceforth take $m\geq3$ and let $B$ be the negative of the tabulated minimum. Sort the steps as $a\leq b\leq c\leq d\leq e$.

**Lemma 1.** We have $E\leq3\min(a,m-e)$.

Suppose $a+e\leq m$. For each integer $0\leq i<a$ set

$$g(x)=\left\lfloor\frac{x+e}{m}\right\rfloor-\left\lfloor\frac{x}{m}\right\rfloor.$$

This function takes only the values zero and one, and $g(i)=0$. Of the four negative terms in $\Delta_b\Delta_c\Delta_d g(i)$ the term $-g(i)$ vanishes. The difference is therefore at least $-3$. Summing in $i$ and using (2) proves $E\leq3a$. When $a+e>m$, apply this argument to the reflected tuple, whose smallest and largest entries are $m-e$ and $m-a$.

Since $B\geq3q-1$, any tuple with $E\geq B$ lies in $[q,m-q]^5$. Reflect once more if needed so that $t=a+b+c+d+e\leq5m/2$, and sort again. This preserves the box.

## 3   Pair sums and positive parts

Write $P(u)=\max(u,0)$ and denote the five entries by $x_i$ in sorted order. Assume the box and total constraints at the end of Section 2. Define

$$J(s)=\sum_{i<j} P(x_i+x_j-s),\qquad U(s)=\sum_{i<j}P(s-x_i-x_j),$$

$$L(s)=\sum_i P(s-x_i),\qquad U(s)=J(s)+10s-4t.\qquad (4)$$

The last identity follows by subtraction. Since $F(u)=P(u-m)+P(u-2m)$ for $0\leq u\leq3m$, expansion of (2), pairing triples and quadruples with their complements, gives

$$E=J(m)-U(t-m)-U(t-2m)+L(t-m)+L(t-2m)$$

$$\qquad{}-P(t-m)-P(t-2m).\qquad (5)$$

**Lemma 2.** Under these constraints,

$$J(m)\leq P(t-m-3q)+P(t-2m-q).\qquad (6)$$

If $c+d\leq m$, positive terms must involve $e$. There are none unless $d+e>m$. In that event keep $d+e-m$ and bound each other term $P(x+e-m)$ by $x-q$. Their sum is at most $t-m-3q$.

Suppose $c+d>m$ and $b+c\leq m$. The three pairs on $c,d,e$ contribute $2(c+d+e)-3m$. The remaining terms come from joining $a,b$ to $d,e$. They contribute at most $2(a-q)+2(b-q)$. The total is at most $2t-3m-4q$, bounded by the right side of (6).

Finally let $b+c>m$. The last four entries contribute $3(t-a)-6m$. Adding at most $4(a-q)$ gives $3t+a-6m-4q$. Since $a\leq t/5$ and $2t\leq5m$, this is at most $2t-3m-4q$, proving the lemma.

**Lemma 3.** If $v=t-2m\geq0$, then $L(v)\leq2P(v-q)$. This is immediate if at most two terms are positive. If exactly three are positive, their sum is at most $3v-t+2(m-q)=2(v-q)$. For four the bound is $4v-t+(m-q)\leq2(v-q)$ since $v+q\leq m$. Five positive terms would imply $2m+v<5v$.

## 4   Confining the total and the largest entry

For $t=2m+v$, $v\geq0$, substitute $L(t-m)=5(t-m)-t$ into (5) and use (4). This gives

$$E=J(m)-J(m+v)-U(v)+L(v)-4v.$$

At $v=0$ the value is zero. For $v\geq1$, Lemmas 2 and 3 give

$$E\leq r-3v+3P(v-q)\leq r-3<B.\qquad (7)$$

It remains to consider $t<2m$. If $a+b+c+d<m$ then $4q<m$ forces $q=1,m=5$ and $a=b=c=d=1$. Directly from (5), the choices $e=1,2,3,4$ give $E=0,-1,2,-1$ respectively. In all other cases $e\leq t-m$, so $L(t-m)=5(t-m)-t$ and the terms at $t-2m$ vanish. Consequently

$$E=3t-4m+J(m)-U(t-m)$$

$$\qquad{}=6m-3t+J(m)-J(t-m).\qquad (8)$$

Suppose $E\geq B$. By (6), $J(m)\leq P(t-m-3q)$. If $t\leq m+3q$ this gives $J(m)=0$, and (8) implies $|3t-5m|\leq2$ because $B\geq m-2$. Otherwise write $t=m+3q+h$, $1\leq h<r$. Now $E\leq3r-2h$ by the second line of (8). The only possibility is $r=2,h=1,q=1$, giving $m=5,t=9$, again with $|3t-5m|\leq2$.

In particular $J(m)\leq1$. The four pairs incident to $e$ give

$$J(t-m)\geq t+3e-4(t-m),\qquad E\leq2m+1-3e.$$

For $e\geq q+2$ the last upper bound is $3q+2r-5<B$. Hence all five entries are either $q$ or $q+1$. The constraint $|3t-5m|\leq2$ with $t=5q+j$ gives exactly the possibilities in the table.

## 5   Attainment and verification

For every row, $q\geq1$ makes the indicated steps strictly between zero and $m$. We have $t\leq2m$, $a+b+c+d\geq m$ and $J(m)=0$. Indeed, the two largest entries add to at most $2q+\min(j,2)$, which is at most $m$ in these cases.

To evaluate $U(t-m)$ in (8), take the complementary triple for each pair. A triple with $u$ entries equal to $q+1$ contributes $P(u-r)$. The only nonzero contributions occur for $r=1,j=2$ and $r=2,j=3,4$. In the former case the triple must contain both larger entries, leaving three choices. In the latter it must consist entirely of larger entries.

| $(r,j)$ | $U(t-m)$ | $E=3t-4m-U(t-m)$ |
|---|---|---|
| $(0,0)$ | $0$ | $3q$ |
| $(1,1)$ | $0$ | $3q-1$ |
| $(1,2)$ | $3$ | $3q-1$ |
| $(2,3)$ | $1$ | $3q$ |
| $(2,4)$ | $4$ | $3q$ |

This proves attainment. Symmetry (3) and the necessity argument give all minimizers. For example, $m=7$ gives minimum $-5$, attained when one or two of the five entries are three and the others two, or after reflection. The conjectured lower bound in that case is $-6$.

**Formalization.** The Lean 4 files prove (1) by expanding the differences in `Floors.four_expansion`. The conjectured inequality is `Floors.four_conjecture`. The stronger bound with an equivalence for equality is `Floors.sharp_bound`, and `Floors.attained` proves existence. Independent computation with the sixteen subsets checks every admissible input through $m=12$.

### References

[1] T. Thanatipanonda and E. Wong. [Curious Bounds for Floor Function Sums](https://cs.uwaterloo.ca/journals/JIS/VOL21/Wong/wong7.pdf#page=15). Journal of Integer Sequences 21 (2018), Article 18.1.8, pp. 2 and 14–17.

[2] K. Onphaeng, T. Khemaratchatakumthorn and P. Pongsriiam. [Inequalities for Inclusion-Exclusion-Like Sums Involving the Ceiling and the Nearest Integer Functions](https://math.colgate.edu/`integers/z45/z45.pdf#page=3). INTEGERS 25 (2025), A45. Page 3 reviews the unresolved extremal cases for floor sums.
