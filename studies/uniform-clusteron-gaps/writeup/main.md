# The terminal law of random two-sided dispersion

**Overview.** Start with one chip in each of $n$ consecutive rooms. Choose a uniformly random occupied adjacent pair and move its two chips to the nearest vacant rooms on opposite sides. At termination, all successive chips have a single empty room between them except for one gap of size two. We prove that the position of this gap is uniform, resolving Khovanova and Wang's Conjecture 7.1. A product of rational functions has constant mean under every occupied run separately. We use it to find the joint distribution of the gap position and the leftmost occupied room, and show why the choice of run can be biased without changing the result.

## 1   The question and the answer

Index rooms by the integers, and take the initial occupied set to be $0,\ldots,n-1$ with $n\geq 2$. In the notation of [Khovanova and Wang, §7.1](https://ecajournal.haifa.ac.il/Volume2024/ECA2024_S2A20.pdf#page=11), this is a flat clusteron. A shadow identifies states up to translation. For $1\leq r<n$, the shadow $F_{n,r}$ has its double gap after chip $r$, counting from one on the left.

**Theorem 1.**  With uniform selection among all legal pairs at every step, the terminal shadow satisfies

$$\Pr(F_{n,r})=\frac{1}{n-1}\qquad (1)$$

The paper reports a check up to thirteen chips. Reflection only pairs $r$ with $n-r$. Even a count of all paths to each shadow would need an adjustment for the numbers of legal choices along different paths. Our proof uses the conditional mean at each move, so the path weights enter automatically.

## 2   Encoding the moves

List occupied rooms as $x_0<\cdots<x_{n-1}$. Work in coordinates

$$h_i=2i-x_i,\qquad g_i=h_i-i=i-x_i.$$

The keys $g_i$ are weakly decreasing. Equality of successive keys means adjacency of rooms. A maximal occupied run therefore consists of all indices with a fixed key, an interval $a,\ldots,b$. Its legal choices are the cuts $a\leq k<b$. At such a cut raise $h_a,\ldots,h_k$ by one and lower $h_{k+1},\ldots,h_b$ by one. Write $h^{(k)}$ for the result.

The left part of the run shifts one room left and the right part shifts one room right. The new occupied set loses precisely $x_k,x_{k+1}$ and gains $x_a-1,x_b+1$. These are the nearest vacancies since every room strictly between them was filled. This proves equivalence for the unlabeled chips even when the move joins two runs.

**Invariant.**  Initially $h_i=i$. The heights stay nonconstant and satisfy

$$0\leq h_i<n,\qquad g_i\geq g_j,\quad h_i\leq h_j+1\quad(i\leq j).$$

On the run, the heights increase by one at each step, so both changed parts stay within the old bounds. At its exterior boundaries the strict key gaps absorb unit changes. The new keys decrease across the cut, where the height drops by exactly one. This also keeps the heights nonconstant.

For the drop bound, a pair straddling the cut inside the run initially rose by at least one. For $i<a$ and $k<j\leq b$ use $h_i\leq h_a+1\leq h_j$. For $a\leq i\leq k$ and $b<j$ use $h_i\leq h_b-1\leq h_j$. All other pairs retain or improve the old bound.

## 3   Finite recursion and the terminal data

Define a nonnegative integer rank by $z_0=0$ and

$$z_{i+1}=2z_i+n-h_i,\qquad \rho(h)=z_n.$$

At the first changed index the new digit $n-h_i$ decreases by one. Each later digit can increase by at most one. Doubling the accumulated difference before each successive addition keeps the advantage at least one. Thus $\rho$ decreases strictly at every move, with a uniform bound on play length for any fixed start.

At a terminal state, the keys decrease strictly and the heights are weakly decreasing. By the invariant their range has size two. With $m=n-1$, let $d=h_0$ and let $r$ count occurrences of $d$. We have $1\leq d,r\leq m$ and

$$x_i=-d+2i+\mathbf{1}_{i\geq r}.\qquad (2)$$

Conversely this list has no adjacent pair. Its shadow forgets exactly the coordinate $d$. Subtracting the initial sum of positions, the centered sum in the original paper is $K=n^2-nd-r-n(n-1)/2$. Modulo $n$ this is $M-r$, where $M=0$ for odd $n$ and $M=n/2$ for even $n$. Equation (1) therefore also gives the stated uniformity of all allowed fractional parts of the centroid.

Let $p_h(d,r)$ be the joint terminal probability from $h$. At a terminal state take the indicator of the data in (2). Otherwise, for the set $C(h)$ of legal cuts, set

$$p_h(d,r)=\frac{1}{|C(h)|}\sum_{k\in C(h)}p_{h^{(k)}}(d,r).$$

This uniquely defines rational probabilities by induction on rank. Write $p(d,r)$ for the flat start and $\mathbb{E}$ for a finite sum against these weights.

## 4   A product preserved by averaging

Use an indeterminate $x$ and work in $\mathbb{Q}(x)$. For integer $u$ put $w(u)=1/(x+u)$, and set

$$H_h(x)=\prod_{i=0}^{n-1} w(h_i).$$

Consider one run with at least two chips and write $s=h_a$, $t=h_b$. Its heights form the interval $s,\ldots,t$. A cut at $k$ changes this multiset by removing $s,t$ and adding $h_k,h_k+1$. In fact the two new lists run from $s+1$ to $h_k+1$ and from $h_k$ to $t-1$. Thus

$$H_{h^{(k)}}(x)w(s)w(t)=H_h(x)w(h_k)w(h_k+1).$$

Sum over cuts in this run. Consecutive reciprocals have product equal to their difference, giving

$$\sum_{u=s}^{t-1}w(u)w(u+1)=w(s)-w(t)=(t-s)w(s)w(t).$$

After cancellation we obtain the mean identity for this run. Summing over all runs gives the same identity for the uniform rule. At each terminal state the product is one of the functions

$$B_{d,r}(x)=\frac{1}{(x+d)^r(x+d-1)^{n-r}}.$$

By rank induction $H_h$ is the linear combination of these functions with coefficients $p_h(d,r)$. For the flat start this says

$$U(x)=\prod_{i=0}^{m}\frac{1}{x+i}=\mathbb{E}\,B_{d,r}(x).\qquad (3)$$

The identity holds with $x$ replaced by any integer translate. We use translations to separate the two terminal statistics.

## 5   Removing the depth coordinate

Define $A(x)$ by omitting the last factor of $U(x)$. Then

$$A(x)-A(x+1)=m U(x).$$

For each admissible pair split a finite sequence of translates at zero. Extend the first index of $B$ to arbitrary integers by the same formula and write

$$P_{d,r}(x)=\sum_{j=1}^{d-1}B_{j,r}(x),\qquad Q_{d,r}(x)=\sum_{j=d-n}^{0}B_{j,r}(x).$$

Here and below an empty sum is zero. Summing the difference of $A$ at $x-n,\ldots,x-1$ and using (3) yields

$$A(x-n)-A(x)=m\,\mathbb{E}(P_{d,r}(x)+Q_{d,r}(x)).$$

In particular a single rational function has two descriptions,

$$V(x)=A(x)+m\,\mathbb{E}P_{d,r}(x)=A(x-n)-m\,\mathbb{E}Q_{d,r}(x).\qquad (4)$$

Taking one forward difference of the first expression gives the desired simplification. Indeed,

$$P_{d,r}(x)-P_{d,r}(x+1)=B_{1,r}(x)-B_{d,r}(x).$$

The final term cancels against the difference of $A$ by (3). Writing $q_r=\sum_{d=1}^m p(d,r)$ we have proved

$$V(x)-V(x+1)=m\sum_{r=1}^{m}q_r B_{1,r}(x).\qquad (5)$$

Only the gap position remains. The two expressions in (4) will determine $V$ without requiring a single individual probability.

## 6   Coprime denominators force uniformity

Call a rational function strictly proper if its numerator has smaller degree than its denominator, and include zero. The sum of two such functions is strictly proper by putting them over a common denominator. A strictly proper function with two representations having coprime denominators must vanish. Indeed cross multiplication shows that each denominator divides its own numerator.

Apply this observation to $x^m V(x)-1$. In the first expression of (4), $x^m A(x)-1$ is strictly proper by cancellation of leading terms. After cancellation of powers of $x$, its denominator uses only $x+j$ with $j>0$. The terms $x^m B_{j,r}$ for $j\geq1$ are strictly proper since $m<n$. At $j=1$ the exponent $n-r$ is at most $m$, so the same denominator restriction holds.

The second expression gives strictly negative shifts. Indeed the shifts of $A(x-n)$ range from $-n$ to $-2$, and at $j=0$ the factor $x^r$ cancels. The two denominators are coprime, so $V(x)=x^{-m}$. Now

$$V(x)-V(x+1)=x^{-m}-(x+1)^{-m}=\sum_{r=1}^m B_{1,r}(x).$$

The last sum telescopes by differencing $x^{-(m-i)}(x+1)^{-i}$ for consecutive $i=0,\ldots,m$. Comparing with (5) it remains to show independence over $\mathbb{Q}$. Multiplication by $x^m(x+1)^m$ gives the polynomials

$$x^{r-1}(x+1)^{m-r},\qquad 1\leq r\leq m.$$

In a linear relation, evaluation at zero kills all but the first term. Cancel $x$ and repeat to kill every coefficient. Hence $m q_r=1$, proving Theorem 1.

## 7   The whole distribution

**Theorem 2.**  For the flat start, let $d$ be the negative of the first terminal room and $r$ the number of chips before the double gap. For $1\leq d,r\leq m=n-1$ we have

$$p(d,r)=\sum_{j=0}^{d-1}\lambda_j (d-j)^{r-1}(d-1-j)^{m-r},\qquad (6)$$

$$\lambda_j=\left(\prod_{0\leq i\leq m,\ i\ne j}(i-j)\right)^{-1}=\frac{(-1)^j}{j!(m-j)!}.$$

Use the convention $0^0=1$. Terms with zero probability are allowed. We first show that (3) determines all $m^2$ coefficients uniquely.

**Lemma.**  The rational functions $B_{d,r}$ for $1\leq d,r\leq m$ are linearly independent over $\mathbb{Q}$.

**Proof.**  In a nontrivial relation take the least $D$ with a nonzero coefficient. Put $z=x+D$ and multiply the relation by $z^m$. The whole row for $d=D$ is now a sum of strictly proper terms

$$\frac{z^{m-r}}{(z-1)^{n-r}}.$$

Only the negative shift $-1$ can occur in their denominators. For $d>D$ each scaled term is strictly proper with only positive shifts after cancellation of any powers of $z$. Thus the scaled row for $D$ equals a strictly proper function with coprime denominator. It vanishes by the argument of §6. Cancel $z^m$ and translate to the family $B_{1,r}$, already proved independent. This contradicts the choice of $D$.

The question now is how to write $U$ in this basis for its span. A polynomial interpolation gives a convenient intermediate decomposition.

## 8   Interpolation and successive differences

Interpolate the degree $m$ polynomial $(x+m)^m$ at the $m+1$ points $-j$, for $0\leq j\leq m$. We obtain

$$(x+m)^m=\sum_{j=0}^m\lambda_j (m-j)^m\prod_{0\leq i\leq m,\ i\ne j}(x+i).$$

Both sides have degree at most $m$ and agree at each node. Divide by $(x+m)^m\prod_{i=0}^m(x+i)$. With

$$T_j(d)=\frac{1}{x+j}\left(\frac{d-j}{x+d}\right)^m,$$

the result reads $U(x)=\sum_{j=0}^m\lambda_j T_j(m)$. Since $m\geq 1$, $T_j(j)=0$. For $d>j$ put $u=(d-j)/(x+d)$ and $v=(d-1-j)/(x+d-1)$. Direct subtraction gives

$$\frac{u-v}{x+j}=\frac{1}{(x+d)(x+d-1)}.$$

Factor $u^m-v^m$ as $(u-v)\sum_{r=1}^m u^{r-1}v^{m-r}$. Then

$$T_j(d)-T_j(d-1)=\sum_{r=1}^m (d-j)^{r-1}(d-1-j)^{m-r}B_{d,r}(x).$$

Sum from $d=j+1$ to $m$, multiply by $\lambda_j$ and sum over $j$. For any fixed $d,r$, the coefficient of $B_{d,r}$ receives contributions exactly from $0\leq j<d$. Its value is the right side of (6). The lemma and (3) finish the proof.

This derivation only uses finite sums and identities in the field of rational functions. All denominators of the form $x+i$ are nonzero in this field.

## 9   A choice of run and a permutation statistic

**Theorem 3.**  In any nonterminal valid state, give each cut a nonnegative rational weight, equal within each run, with total weight one. The weights may depend on the state. This rule gives the same terminal law as uniform choice among all cuts.

**Proof.**  Let $C_g$ be the cuts of a single run of key $g$. Use the run mean from §4 and substitute the expansion of every $H$ in terminal functions. The lemma in §7 gives, for every $d,r$,

$$\sum_{k\in C_g}p_{h^{(k)}}(d,r)=|C_g|\,p_h(d,r).$$

For fixed $h$, multiply each identity by the per-cut weight of its run and sum. The probabilities $p_h(d,r)$ satisfy the resulting weighted recursion and agree with its terminal indicators. Uniqueness by rank induction proves the claim. In particular it suffices always to choose the first run with an available cut, then choose uniformly inside that run.

**Comparison with permutations.**  After multiplication by $m!$, (6) agrees with [Conger, Theorem 1](https://arxiv.org/pdf/math/0508112#page=2) for the number of permutations of $1,\ldots,m$ with exactly $d-1$ ordinary descents and first letter $n-r$. To check, put $a=d-1-j$. His summand becomes

$$(-1)^j\binom{m}{j} a^{m-r}(a+1)^{r-1}.$$

Thus a uniform permutation supplies a second interpretation of the joint law. This last comparison uses a published counting identity outside our formal proof. The special descent statistic and recursive trees of §§7–8 in the original paper are distinct formulations. We have used neither a tree enumeration nor an assumed relation between trees and the chip process.

## 10   Verification and scope

The Lean 4.37.1 development has 27 proof modules. `physical` proves the exact update of the occupied set. `valid_move` and `termination` justify the probability recursion. `shadow_iff` identifies its stopping event. `uniform_exists` supplies a hitting function, and `Clusteron.journal` applies to every function satisfying `UniformRule`. Thus the conclusion holds without a supplied formula for the terminal weights.

The joint law `exact_law` uses the product definition of $\lambda_j$. The theorem `run_law` verifies its statewise run identity. The formal policy theorem `extension` states the resulting shadow marginal. The package records a kernel replay and the axiom dependencies of all 123 theorems. Permutation comparisons and numerical checks are separate from the Lean argument.

Independently, `scripts/check.py` scans raw rooms for vacancies and propagates exact fractions along the finite graph. It checks both selection rules, every entry of (6) and every marginal for $2\leq n\leq14$. Counts below refer to visited states, including terminal ones.

| Chips | All legal cuts | First active run |
|---|---|---|
| 5 | 72 | 58 |
| 10 | 32,418 | 6,965 |
| 14 | 2,481,101 | 166,649 |

### Sources and scope of the search

T. Khovanova and R. Wang, [Ending States of a Special Variant of the Chip-Firing Algorithm](https://doi.org/10.54550/ECA2024V4S3R20), Enumerative Combinatorics and Applications 4:3 (2024), S2R20, pp. 1–2, 6 and 11–18. The target here is Conjecture 7.1. We make no separate claim for 7.2 or 7.3.

M. Conger, [A Refinement of the Eulerian Numbers …](https://arxiv.org/abs/math/0508112), Theorem 1. See §9 for the parameter correspondence.

A search through 19 December 2026 by title, DOI, authors and model terminology, including the [preprint](https://arxiv.org/abs/2302.11067), [Ryvkin's gap analysis](https://arxiv.org/abs/2306.11655) and [Dong's enumeration](https://arxiv.org/abs/2306.11836), located no earlier proof of the random hitting law. This is a search result, with no guarantee of priority.
