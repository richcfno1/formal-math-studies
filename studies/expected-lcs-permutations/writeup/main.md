# The minimum expected LCS of two i.i.d. random permutations

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Bukh and Zhou asked whether two independent permutations sampled from the same law on $S_n$ always have expected longest common subsequence length at least $\sqrt{n}$. We construct a law on $S_{2048383}$ with expectation at most $804$. We also prove that the smallest achievable expectation has order $n^{1/3}$. The construction adds two independent binary masks to a finite-field ordering of Bukh and Zhou. Products of these orders give the asymptotic upper bound. Lean 4 verifies the counterexample and the bounds, including the previously known lower bound.

## 1   The conjecture and the result

Read a permutation $\pi$ as the word $\pi(1),\ldots,\pi(n)$. Write $L(\pi,\tau)$ for the largest $m$ for which increasing lists of positions $i_1<\cdots<i_m$ and $j_1<\cdots<j_m$ satisfy $\pi(i_a)=\tau(j_a)$ for every $a$. Given a probability mass function $q$ on $S_n$, define

$$ E(q)=\sum_{\pi,\tau\in S_n}q(\pi)q(\tau)L(\pi,\tau),\qquad F(n)=\inf_q E(q). \qquad (1) $$

The infimum is attained by continuity on the finite probability simplex. The conjecture $F(n)\geq\sqrt{n}$ is Conjecture 9 of Bukh and Zhou [1] and the first assertion of Conjecture/Question 1 of Houdré and Xu [2]. The law may be arbitrary. In particular it need not be invariant under conjugation, a condition studied by Kammoun [3].

**Theorem 1.** Put $N=127^3=2\,048\,383$. An explicit law satisfies $E(q)\leq804<\sqrt{N}$. For all sufficiently large $n$,

$$ n^{1/3}\leq F(n)\leq20n^{1/3}. \qquad (2) $$

**Theorem 2.** For every odd prime $p$, integer $k\geq0$ and positive $n$ with $p\leq N^k$ and $n\leq p^3$, some law on $S_n$ satisfies

$$ E(q)\leq 4p+804^{2k}. \qquad (3) $$

In particular $F(p^3)\leq(4+o(1))p$ as $p$ runs through the primes.

## 2   Quadratic symbols and binary masks

Section 7 of [1] orders the triples in $\mathbb{F}_p^3$ by evaluating quadratics and their derivatives. Two different evaluation points give short common subsequences. Uniform sampling of the evaluation point alone has a serious cost. With probability $1/p$ the two permutations coincide, contributing $p^2$ to the expectation. We keep the middle coordinate of their key and vary the first and last coordinates independently.

Take $p=127$. Identify a triple $(a,b,c)$ with the polynomial $f(X)=aX^2+bX+c$. This includes constants and linear polynomials. Fix any bijection from these triples to the $N$ symbols. For $x\in\mathbb{F}_p$ let $[x]$ denote its unique representative in $\{0,\ldots,126\}$. For a seven-bit mask $u$ let

$$ R_u(x)=[x]\oplus u, $$

where $\oplus$ is bitwise exclusive-or. Each $R_u$ is injective, with values from $0$ to $127$. One possible rank is unused.

**Sampling rule.** Choose $z=(t,u,v)$ uniformly from the product of $\mathbb{F}_p$ and two sets of all seven-bit masks. The permutation $W_z$ lists the polynomials in increasing lexicographic order of

$$ K_z(f)=\left(R_u(f(t)),[f'(t)],R_v(a)\right). \qquad (4) $$

Equality of two keys gives equality of $a$ and $f'(t)$, hence of $b$. Equality of $f(t)$ now gives equality of $c$. Thus sorting produces a permutation. The implementation stores (4) as a base-$128$ integer.

The law $q(\pi)$ equals the fraction of the $127\cdot128^2=2\,080\,768$ seeds yielding $\pi$. Distinct seeds need not give distinct permutations. Drawing two independent seeds $z,w$ gives exactly the product probabilities in (1). We prove an upper bound after fixing any first seed $z$ and averaging over all second seeds $w$.

**Chains.** A common subsequence of $W_z,W_w$ is a list of symbols whose two keys both increase strictly. Each first coordinate is then nondecreasing. Within a fixed first coordinate, the second coordinate is nondecreasing, and similarly for the last one.

## 3   Distinct evaluation points

Let $z=(t,u,v)$ and $w=(s,u',v')$ with $t\neq s$. We isolate the argument that makes the first and third coordinates available for randomization.

**Lemma 3.** For every choice of the four masks, $L(W_z,W_w)\leq512$.

**Proof.** On a common chain assign to $f$ the two integers

$$ I=R_u(f(t))+R_{u'}(f(s)),\qquad J=\left\lfloor\frac{[f'(t)]+[f'(s)]}{127}\right\rfloor. \qquad (5) $$

They belong respectively to $\{0,\ldots,255\}$ and $\{0,1\}$. We have rounded the first range up by one. Consider two symbols $f,g$ in chain order with identical labels $(I,J)$. Each summand of $I$ is nondecreasing, so equality forces both summands to agree. Injectivity gives $f(t)=g(t)$ and $f(s)=g(s)$. Both derivative representatives are therefore nondecreasing between these symbols.

The following polynomial identity holds in the field.

$$ (s-t)\left(f'(s)+f'(t)\right)=2\left(f(s)-f(t)\right). \qquad (6) $$

Since $s-t\neq0$, the two derivative sums agree modulo $127$. Equality of $J$ also gives equal quotients upon division by $127$. The integer sums must be equal. Monotonicity of both summands now forces the two derivative values to agree separately at each point.

Finally $f'(s)-f'(t)=2(s-t)a$. The multiplier is nonzero, so $f$ and $g$ have the same leading coefficient. Reconstruction from the data at $t$ gives $f=g$. The labels in (5) separate all symbols in the chain. Their number is at most $256\cdot2=512$. $\square$

This is the two-per-bin argument of [1, Theorem 6], expressed using the carry $J$. It uses only injectivity of the first ranks and the usual order of derivative representatives. For any odd prime $p$, if the first ranks lie in $\{0,\ldots,p-1\}$, the same encoding uses at most $4p$ labels.

## 4   Equal evaluation points

Write $C(u,u')=2^{d(u,u')}$, where $d$ counts positions at which the two masks agree. Define $P_{u,u'}(x)$ by retaining just those bits of $[x]$, in their original order.

**Lemma 4.** If $R_u(x)\leq R_u(y)$ and $R_{u'}(x)\leq R_{u'}(y)$, then equality of the retained strings implies $x=y$.

**Proof.** Otherwise the most significant bit where $[x]$ and $[y]$ differ must lie outside the retained positions. Exactly one mask flips that bit. Higher bits coincide within each comparison, so the two comparisons go in opposite directions. This contradicts their assumed order. $\square$

For example, the masks $0010110$ and $1110100$ agree at four positions. On a chain the retained four-bit strings separate all distinct first values, giving at most $16$ values.

**Lemma 5.** For $z=(t,u,v)$ and $w=(t,u',v')$,

$$ L(W_z,W_w)\leq C(u,u')\,p\,C(v,v'). \qquad (7) $$

**Proof.** Encode a symbol $f$ on a common chain by

$$ \left(P_{u,u'}(f(t)),f'(t),P_{v,v'}(a)\right). $$

If the first components agree, Lemma 4 forces a common value at $t$. Equality of the second components then puts the two symbols in the same first two coordinates of each key. Their leading coefficients are ordered by both last ranks. Lemma 4 applied to these ranks gives equality of leading coefficients whenever the third components agree. Reconstruction proves injectivity and counting gives (7). $\square$

For fixed $u$ the total of $C(u,u')$ over $u'$ is $3^7$. At each bit the agreeing choice contributes a factor $2$ and the disagreeing choice contributes $1$. This total also counts the term $u'=u$. Using both masks independently will give the square of the corresponding average.

## 5   The expectation and a finite certificate

Fix $z$ and draw $w$ uniformly. We may charge $512$ to every pair and add the bound in (7) whenever the evaluation points coincide. This overcounts some terms and includes all diagonal pairs. The resulting row average satisfies

$$ \frac{\sum_w L(W_z,W_w)}{127\cdot128^2} \leq 512+\frac{127\cdot3^7\cdot3^7}{127\cdot128^2} =\frac{13\,171\,577}{16\,384}<804. \qquad (8) $$

Averaging over $z$ gives $E(q)\leq804$. As $804^2=646\,416<2\,048\,383$, this disproves the proposed square-root bound. The argument also supplies a stronger certificate than a bound on the single average.

**Definition 6.** Write $D(n,m)$ if there exist a set $A$ of $n$ symbols, a nonempty finite set $B$ of seeds, an injective integer key $r_b$ on $A$ for each $b\in B$, and integers $c_{bd}\geq0$ with these properties.

**Separation.** For each pair $b,d$ there is a map from $A$ to a set of size $c_{bd}$ that is injective on every common chain for $r_b,r_d$.

**Row bound.** For every $b$, one has $\sum_d c_{bd}\leq m|B|$.

The maps must work simultaneously for all chains of a given pair. Equations (5) and (7) provide such maps. The upper bound in (8) works for every $z$, hence

$$ D(N,804). \qquad (9) $$

For $n'\leq n$, restricting every order to the same $n'$ symbols preserves separation. We may replace each restricted key by its zero-based position in that order. Sorting and sampling a uniform seed therefore yields a law on $S_{n'}$ with $E(q)\leq m$. Lean calls the certificate `Rated` and the passage to a distribution `realize`.

## 6   Products and a second finite-field construction

**Lemma 7.** If $D(n,m)$ and $D(h,l)$ hold, then $D(nh,ml)$ holds.

**Proof.** Form the product of the symbol sets and of the seed sets. Order $(x,y)$ lexicographically, using the first seed on $x$ and the second on $y$. Use the pair of the original separating labels. On a common chain, equality of first labels forces equality of the $x$ coordinates. The $y$ coordinates are now ordered in both second orders. Equality of their labels gives equality of $y$. Label counts multiply, and the row sum over a product of seeds factors into the two original row sums. $\square$

The one-element order gives $D(1,1)$. By (9) and repeated products, $D(N^k,804^k)$ holds for all $k\geq0$.

**Lemma 8.** If $p$ is an odd prime, $p\leq h$ and $D(h,m)$ holds, then $D(p^3,4p+m^2)$ holds.

**Proof.** Restrict the given orders to $\mathbb{F}_p$ and compress all ranks into $\{0,\ldots,p-1\}$. Use (4) with these orders in the first and last slots, keeping the ordinary derivative order. A seed is now $(t,b,d)$ in $\mathbb{F}_p\times B\times B$.

For different points, the last observation in Section 3 gives a code of size at most $4p$. For equal points and seeds $(t,b,d),(t,b',d')$, the proof of Lemma 5 applies with the two supplied separating maps and gives a code of size at most $p\,c_{bb'}c_{dd'}$. The average code size in each row is at most

$$ 4p+\frac{p}{p|B|^2}\left(\sum_{b'}c_{bb'}\right)\left(\sum_{d'}c_{dd'}\right)\leq4p+m^2. $$

This proves the lemma. $\square$

Substitute $h=N^k$ and $m=804^k$, then restrict to $n\leq p^3$. This proves Theorem 2.

## 7   Passing from the finite bound to all sizes

Let $g$ be a positive integer and let $K$ satisfy $gN\leq2^K$. For $p>N^K$ choose $k$ minimal with $p\leq N^k$. Then $K<k$ and $N^{k-1}<p$. Since $2\cdot804^2\leq N$, we have

$$ gN\cdot804^{2k}\leq 2^k\cdot804^{2k}\leq N^k < Np. \qquad (10) $$

Equation (3) gives a law with $gE(q)\leq(4g+1)p$ for every $n\leq p^3$. Given $\varepsilon>0$, taking $g>1/\varepsilon$ proves the asserted prime-cube upper bound with coefficient $4+\varepsilon$.

For general $n$, let $t$ be the least positive integer with $n\leq t^3$. Bertrand’s postulate gives a prime $t<p\leq2t$. When $t\geq2$, we have $p\leq4(t-1)$, so $n\leq p^3\leq64n$. Set $g=1,K=21$ in (10). For $n>(N^{21})^3$ the chosen prime is large enough and $E(q)^3\leq125p^3\leq8000n$.

## 8   The matching lower bound

We include the argument of [2, Proposition 8], based on the three-permutation method of Beame and Huynh-Ngoc [4]. For two orders $\pi,\tau$ let $h_{\pi\tau}(x)$ count the maximum length of a common subsequence strictly preceding $x$ in both. Appending $x$ shows $0\leq h_{\pi\tau}(x)<L(\pi,\tau)$. This height strictly increases between any two symbols ordered alike by the two permutations.

For three orders $\pi,\tau,\sigma$, any two distinct symbols are ordered alike by some two of the three orders. Their three heights therefore separate them. Thus

$$ n\leq L(\pi,\tau)L(\pi,\sigma)L(\tau,\sigma). \qquad (11) $$

The arithmetic mean of the three lengths is at least $n^{1/3}$. Taking three independent samples with the same law $q$, the expected arithmetic mean equals $E(q)$. This proves the lower bound in (2) and completes Theorem 1.

## 9   Verification and scope

The Lean development uses zero-based positions. `Common` takes two strictly increasing functions on a finite interval and requires equality of the selected letters. The proof of `lcs_attained` guarantees the maximum belongs to the feasible set. `Probability` requires nonnegative real weights summing to one. The double sum `expected` includes coincident samples. The final negative statement is `Permutations.conjecture9_false`.

| Lean declaration | Mathematical statement |
|---|---|
| `small_expected` | $E(q)\leq804$ for the explicit law |
| `finite_bound` | Equation (3) for every odd prime |
| `prime_cube_upper` | Coefficient $4+\varepsilon$ on prime cubes |
| `cube_root_order` | Both bounds in (2), cubed |

The last statement quantifies over each law for the lower bound and produces a law for the upper bound. This directly implies the infimum formulation in (2).

As an independent check, `scripts/check.py` inverts (4) in one order and scans the second order’s keys by patience sorting. With $z=(13,22,65)$ and $w=(47,116,1)$ it finds $411$ on the full set of $N$ symbols. Taking $w=(13,116,1)$ gives $130\,048$, attaining the corresponding bound in (7).

The leading asymptotic constant remains undetermined. The optimality of the uniform distribution was a separate question already answered negatively in [2, Theorem 3] for $n\geq4$. The present result concerns the square-root lower bound.

### References

[1] B. Bukh and L. Zhou. Twins in words and long common subsequences in permutations. Israel J. Math. 213 (2016), 183–209. [Journal](https://doi.org/10.1007/s11856-016-1323-8) · [Author version, Conjecture 9](https://arxiv.org/pdf/1307.0088#page=4).

[2] C. Houdré and C. Xu. A note on the expected length of the longest common subsequences of two i.i.d. random permutations. Electron. J. Combin. 25 (2018), P2.50. [Journal](https://doi.org/10.37236/6974) · [Question 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i2p50/pdf/#page=2).

[3] M. S. Kammoun. On the longest common subsequence of conjugation invariant random permutations. Electron. J. Combin. 27 (2020), P4.10. [Journal](https://doi.org/10.37236/8669).

[4] P. Beame and D.-T. Huynh-Ngoc. On the value of multiple read/write streams for approximating frequency moments. ECCC TR08-024 (2008). [Report](https://eccc.weizmann.ac.il/report/2008/024/).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
