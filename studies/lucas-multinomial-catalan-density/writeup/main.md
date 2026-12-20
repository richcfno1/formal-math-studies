# A power saving for nonintegral Lucas multinomial Catalan numbers

> Technical note for the Lean formalization. The main statement is [`Cera.conjecture28`](../lean/CeraResult.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 28 of Cera da Conceição. For any regular Lucas sequence the multinomial Catalan numbers of each fixed order are integral on a set of natural density one. The number of exceptions up to $N$ is $O(N^{1-\delta})$ for some $\delta>0$, even if we simultaneously require divisibility by a fixed generalized factorial in each of finitely many orders. The proof counts residue classes modulo ranks of appearance of prime powers. A contraction estimate works for arbitrary unbounded chains of ranks. Bounding the jumps between successive ranks yields the power saving.

## 1   Statement and scope

Write $U=U(P,Q)$ for the sequence given by $U_0=0$, $U_1=1$ and

$$U_{j+2}=P U_{j+1}-Q U_j,\qquad P,Q\in\mathbb{Z}\setminus\{0\}.\qquad (1)$$

Following [1, pp. 11–12], call it regular when $\gcd(P,Q)=1$ and $U_j\neq0$ at every positive index, and $\Delta$-regular if also $P^2\neq4Q$. We allow either sign of $P$. With $0!_U=1$ set

$$n!_U=\prod_{j=1}^n U_j,\qquad C_{U,\ell}(n)=\frac{((\ell+1)n)!_U}{(n!_U)^{\ell+1} U_{n+1}^{\ell}}.\qquad (2)$$

**Conjecture 28 of [1].** For every $\Delta$-regular $U$ and each integer $\ell\geq1$,

$$\lim_{N\to\infty}\frac{\#\{1\leq n\leq N:C_{U,\ell}(n)\in\mathbb{Z}\}}{N}=1.\qquad (3)$$

The paragraph before the conjecture on [page 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25) specifies the density interpretation. Infinitely many exceptions can occur.

**Theorem 1.** For regular $U$ and fixed nonnegative integers $L,m$, let $E(N)$ count the positive $n\leq N$ such that $C_{U,\ell}(n)\notin (m!_U)\mathbb{Z}$ for some $1\leq\ell\leq L$. For some integer $t>0$ and $C>0$, all sufficiently large $N$ satisfy

$$E(N)^{t+1}\leq C N^t.\qquad (4)$$

Taking $m=0$ and $L=\ell$ proves (3). The saving in the exponent is $1/(t+1)$.

## 2   Prime powers and ranks of appearance

We first give a general condition for the density result. We will need the extra upper bound on successive rank ratios only for the rate in (4).

**Definition.** Let $U$ be an integer sequence indexed from zero with each $U_j\neq0$ for $j\geq1$. A prime $p$ appears if $p\mid U_j$ for some $j\geq1$. Call $U$ admissible if for every appearing prime and every $i\geq0$ there is a positive integer $d_i=d_i(p)$ such that

$$p^{i+1}\mid U_n\quad\Longleftrightarrow\quad d_i\mid n\qquad(n\geq0).\qquad (5)$$

For example, $U_j=j$ has $d_i=p^{i+1}$. We shall prove $E(N)=o(N)$ for every admissible $U$ with (2) as the definition, without assuming a recurrence.

**Lemma 2.** Every regular Lucas sequence is admissible.

**Proof.** An appearing prime $p$ cannot divide $Q$, since otherwise $U_{n+1}\equiv P^n\pmod{p}$ and $p\nmid P$. Put $q=p^{i+1}$. Among the pairs $(U_n,U_{n+1})$ modulo $q$ a pair repeats. Since $Q$ is invertible modulo $q$, (1) determines the preceding pair uniquely. Tracing back gives a return to the initial state, hence $q\mid U_r$ for some $r>0$.

If $q\mid U_r$, then $p\nmid U_{r+1}$, since consecutive zeros modulo $p$ would trace back to $U_1\equiv0$. The recurrence and the first two terms give

$$U_{r+n}\equiv U_{r+1}U_n\pmod{q}\qquad(n\geq0).\qquad (6)$$

Thus $q\mid U_{r+n}$ exactly when $q\mid U_n$. Taking the least positive such $r$ and repeatedly subtracting it proves (5). $\square$

Write $F(s)=|s!_U|$. For any admissible $U$, (5) gives $d_i\mid d_{i+1}$. Moreover $d_i\leq s$ forces $p^{i+1}\leq |U_{d_i}|\leq F(s)$. In particular $d_i\to\infty$, though consecutive values may coincide. By counting multiples of each rank in $1,\ldots,s$ we get

$$v_p(F(s))=\sum_{i\geq0}\left\lfloor\frac{s}{d_i}\right\rfloor.\qquad (7)$$

All terms with $i\geq F(s)$ vanish. Only finite sums are needed below.

## 3   A uniform bound for local losses

Fix $\ell\geq1$, $m\geq0$ and an appearing prime $p$. Formula (7) expresses the valuation of (2) as a sum over layers indexed by $i$. At the layer with $d=d_i$ and $x=n\bmod d$, the summand is

$$\left\lfloor\frac{(\ell+1)x}{d}\right\rfloor-\ell\,\mathbf{1}_{d\mid n+1}.\qquad (8)$$

Indeed the quotient part of $n$ upon division by $d$ cancels, and (5) gives the term for $U_{n+1}$. If $d\mid n+1$, then $x=d-1$. For $d>\ell$ the floor in (8) is exactly $\ell$. For $d\leq\ell$ the expression is at least $-\ell$. Outside this last residue class (8) is always nonnegative.

A layer will be counted as a **hit** if

$$d\leq2x,\qquad x+1<d.\qquad (9)$$

On a hit, (8) is at least one for every $\ell\geq1$. Excluding the last residue class in (9) is essential, since there the entire gain may go toward the denominator.

**Lemma 3.** Put $H=F(\ell)$, $w=F(m)$, $K=\ell H+w$. If every appearing prime $p\leq H+w$ has at least $K$ hits among its layers at $n$, then $C_{U,\ell}(n)\in (m!_U)\mathbb{Z}$.

**Proof.** A loss requires $d_i\leq\ell$, hence $p^{i+1}\leq H$, so $p\leq H$ and $i<H$. At a given prime the sum of all losses is at most $\ell H$. Thus $K$ hits imply that the total valuation is at least $w\geq v_p(w)$. For larger primes there is no loss and $v_p(w)=0$. Primes that never appear divide none of the factors. These inequalities for every prime yield

$$F(n)^{\ell+1}|U_{n+1}|^\ell F(m)\ \mid\ F((\ell+1)n).\qquad (10)$$

All denominators in (2) are nonzero. Clearing them gives the equivalence of (10) and the desired divisibility of the signed quotient. $\square$

The deliberately coarse $K$ makes the number of required hits independent of $n$. Theorem 19 of [1] already isolates small ranks as the only possible sources of nonintegrality. Here the same calculation supplies a fixed target even with the extra factor $F(m)$.

## 4   Counting misses in a divisibility chain

Let $d_0,d_1,\ldots$ be any unbounded sequence of positive integers with $d_i\mid d_{i+1}$. A hit at $i$ means (9) for $d_i$. Write $M_{i,j}$ for the set of integers $n\geq0$ with no hit at any index in $[i,j]$. This event has period $d_j$. Denote its proportion over that period by $\mu_{i,j}$.

**Lemma 4.** If $i\leq j<k$ and $d_k=a d_j$ with $a\geq8$, then

$$\mu_{i,k}\leq\frac{3}{4}\mu_{i,j}.\qquad (11)$$

**Proof.** For each $0\leq x<d_j$ consider the $a$ representatives $x+b d_j$ with $0\leq b<a$. All have the same status for $M_{i,j}$. Each representative with

$$\left\lceil\frac{a}{2}\right\rceil\leq b\leq a-2$$

has a hit at layer $k$. Indeed it lies at or above $d_k/2$, and adding one gives at most $(a-1)d_j<d_k$. Among the representatives of each surviving $x$ at most $\lceil a/2\rceil+1\leq3a/4$ remain. Summing and dividing by $d_k$ proves (11). $\square$

Starting at any $i$ we may apply the lemma $r$ times by unboundedness. At the resulting endpoint $j$ the proportion of misses is at most $(3/4)^r$. For $N\geq d_j$, cover $[0,N)$ by $\lceil N/d_j\rceil$ complete periods, of total length at most $2N$. Thus

$$\#(M_{i,j}\cap[0,N))\leq2(3/4)^r N.\qquad (12)$$

**Corollary 5.** For every fixed $K$, the set of $n$ with fewer than $K$ hits in total has density zero.

**Proof.** Take $K$ disjoint intervals of layers, each constructed as above, starting the next one just after the previous endpoint. If there are fewer than $K$ hits, some interval has none. For all $N$ at least the largest endpoint period, the union bound gives a proportion at most $2K(3/4)^r$. Let $r$ tend to infinity. $\square$

Applying Lemma 3 for each of the finitely many orders and taking the finite union over the relevant primes gives $E(N)=o(N)$ for every admissible sequence. Replacing $[0,N)$ by $[1,N]$ changes a count by at most one.

## 5   Growth of the Lucas ranks

For a power saving we need to control the endpoint periods in (12). One lifting congruence suffices even for $p=2$.

**Lemma 6.** For a regular Lucas sequence and any appearing prime $p$,

$$d_{i+1}\mid p d_i,\qquad d_{i+1}\leq p d_i.\qquad (13)$$

**Proof.** The recurrence gives the following two identities, by induction on $n$ with $r$ fixed.

$$U_{r+n}=U_{r+1}U_n+U_r U_{n+1}-P U_r U_n,$$

$$U_{r+n+1}=U_{r+1}U_{n+1}-Q U_r U_n.\qquad (14)$$

Let $z$ be a positive divisor of $U_r^2$ and put $A=U_{r+1}$. For $k\geq1$ these identities imply

$$U_{kr}\equiv k A^{k-1}U_r,\qquad U_{kr+1}\equiv A^k\pmod{z}.\qquad (15)$$

For $k=1$ both congruences are equalities. Substituting $n=kr$ in (14) gives, modulo $z$, the two expressions $(k+1)A^k U_r$ and $A^{k+1}$, since each term containing $U_r^2$ vanishes. This proves (15) by induction.

Take $r=d_i$, $z=p^{i+2}$ and $k=p$. We have $p^{i+1}\mid U_r$ so $z\mid U_r^2$, and now $z\mid U_{pr}$ by (15). Apply (5) at layer $i+1$. $\square$

## 6   Bounding the last period

At a step of (11), choose the first $k>j$ with $d_k\geq8d_j$. Then $d_{k-1}<8d_j$ and (13) yields $d_k\leq8p d_j$. After $r$ steps the period has grown by a factor at most $(8p)^r$. Moving to the first layer of the next interval costs a further factor at most $p$.

Start at layer zero. After $K$ disjoint intervals of $r$ steps each the rank of the next unused layer is bounded above by

$$d_0(8p)^{K(r+1)}\leq B_p^{\,r+1},\qquad B_p=2+d_0(8p)^K.\qquad (16)$$

This bounds each period used in (12) and thereby makes the dependence of the sample size on $r$ explicit.

## 7   From geometric decay to a power saving

For an event $A$ on nonnegative integers write $A[0,N)$ for the number of occurrences in that interval. Consider the property that for some integer $B\geq2$ and real $c>0$,

$$r\geq0,\quad N\geq B^{r+1}\quad\Longrightarrow\quad A[0,N)\leq c(3/4)^r N.\qquad (17)$$

For a single appearing prime and a fixed $\ell$, the failure to achieve $K$ hits satisfies (17) with $B=B_p$ from (16) and $c=2K+1$ by (12). Property (17) passes to subsets. It is preserved by a finite union, since we can add the bases $B$ and add the constants $c$. The empty event has (17) as well. Applying Lemma 3, we get (17) for the full exceptional event defining $E$, with fixed $B,c$ depending on $U,L,m$.

Choose a positive integer $t$ with $B(3/4)^{t+1}\leq1$. For $N\geq B$ select the unique $r\geq0$ with

$$B^{r+1}\leq N<B^{r+2}.$$

For the positive indices up to $N$ we may use (17) with length $N+1\leq2N$. Therefore $E(N)\leq2c(3/4)^r N$. Raising to the power $t+1$ gives

$$E(N)^{t+1}\leq (2c)^{t+1} N^t\left((3/4)^{t+1}\right)^r N$$

$$E(N)^{t+1}\leq (2c)^{t+1}B^2N^t.\qquad (18)$$

This proves Theorem 1. $\square$

**Why the exceptional set can be infinite.** Take $U=U(3,2)$, so $U_j=2^j-1$, and $\ell=2$. The prime $3$ has rank $2$. By Lemma 20 of [1], $n=2\cdot3^j-1$ is exceptional for every $j\geq0$. In particular eventual integrality would be false here. Formula (18) is compatible with this family and covers every positive index through its counting function.

The bounds in this proof favor uniformity of the argument. The large value of $K$ in Lemma 3 generally gives a very small exponent saving. Neither optimality nor uniformity of the exponent across sequences or orders is claimed.

## 8   Verification and comparison with prior work

The Lean statement **Cera.conjecture28** asserts (3) as a real limit of the cardinality ratio. It uses an integer recurrence and the rational quotient in (2). The proof of (10) is transferred back to this quotient by `Valid.multiple_iff` with the nonzero denominator hypotheses proved explicitly.

| Lean modules | Main conclusion |
|---|---|
| `Rank`, `Layers`, `Budget` | Prime powers, (5)–(9), valuation bound |
| `Periodic`, `Sieve`, `Sparse` | Contraction and density zero |
| `Integrality`, `CeraResult` | Formula (10), simultaneous density one |
| `Lift`, `Speed` | Rank growth and period bounds |
| `Exceptional`, `Saving` | Finite unions and inequality (4) |

The stronger theorem **Cera.power_saving** is proved in the integer-exponent form (4).

For a check independent of the rank argument, [`check.py`](../scripts/check.py) evaluates (2) with exact rational arithmetic. Up to $60$, the example of Section 7 gives the four exceptions $1,5,17,53$, each with reduced denominator $3$. Requiring divisibility by $3!_U=21$ instead gives 25 failures. These counts play no role in the proof.

Ballot [2, Lemma 36 and Theorem 37] proves a density theorem for a two-part Lucasnomial divided by one linearly indexed term. Our denominator contains $\ell$ copies of $U_{n+1}$ and the numerator is multinomial. The prime-power ranks let us sum the losses directly before applying (11). A search by title, conjecture number and Lucasnomial density terms on 19 December 2026, including indexed arXiv and ProbXiv results, found no earlier full solution. Priority remains subject to independent checking.

### References

[1] J. Cera da Conceição. [Multinomial Catalan Numbers and Lucas Analogues](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf). Journal of Integer Sequences 26 (2023), Article 23.9.7, pp. 11–12, 17, 25. See also [arXiv:2410.04857](https://arxiv.org/pdf/2410.04857#page=25).

[2] C. Ballot. [Lucasnomial Fuss-Catalan Numbers and Related Divisibility Questions](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf#page=29). Journal of Integer Sequences 21 (2018), Article 18.6.5, pp. 29–31.
