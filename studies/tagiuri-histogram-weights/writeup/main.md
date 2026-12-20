# Extremal weights in Tagiuri index histograms

*Technical note accompanying the Lean formalization.*

**Result.** Hendel asked whether every one-parameter Tagiuri family admits a uniform bound on the number of distinct histogram weights. We give two counterexamples. For one product with all factors paired, we find the exact maximum at each size. With just one substitution per copy, a nested array of distinct pairs gives linearly many weights. Both use the even substitution of the original conjecture.

## 1. The extremal problem

Let $q\geq 1$ and take the product of $F_{n+a}$ over the offsets

$$I_q=\{-q,\ldots,-1,1,\ldots,q\}.\qquad (1)$$

Pair the offsets, apply Tagiuri’s identity to every pair and expand. Count each occurrence of $F_{n+x}$ on the right, before combining terms. Let $D$ be the number of different positive counts and $M(q)$ its maximum over perfect matchings of (1).

**Theorem 1.** We have $M(1)=1$. For every $q\geq 2$,

$$M(q)=1+\left\lfloor\frac{\sqrt{8q+1}-1}{2}\right\rfloor.\qquad (2)$$

One explicit family attains all these maxima. In particular, Conjecture 5.1 of [1] fails already for a single copy.

## 2. The original conventions

For integers $n,a,b$, the replacement is

$$F_{n+a}F_{n+b}=F_nF_{n+a+b}+(-1)^n F_a F_b.\qquad (3)$$

Here the Fibonacci recurrence extends to all integers. To check (3), expand both shifted factors involving $b$ by the addition formula. The difference of the left side and the first term on the right becomes

$$F_b(F_{n+a}F_{n-1}-F_nF_{n+a-1}).$$

Expanding again in $a$ gives $F_aF_b(F_{n-1}^2-F_n F_{n-2})$, as required by Cassini’s identity.

In [1, Definitions 2.1–2.2] there are $K+1$ positive and $K$ negative copies of the product on the right. Within each copy one selects one or more disjoint pairs. Formula (1) uses substitution (2.5) of [1], up to reordering. Its distinct offsets identify positions uniquely. Taking $K=0$ and selecting $q$ pairs in that copy is permitted.

Each pair contributes a choice of two terms. Constants, signs and numerical coefficients carry no index. Repeated factors contribute repeatedly, even in terms that later cancel. Since neither endpoint is zero, $F_a F_b$ never vanishes. Indices refer to symbolic shifts of $n$, so a special numerical evaluation of $n$ cannot erase a term from the histogram.

## 3. Multiplicities and the upper bound

For a perfect matching $P$, write $m_x$ for the number of pairs whose sum is $x$. Write $H_x$ for the count at $n+x$. The expansion has $2^q$ terms. A fixed pair takes the first branch of (3) in exactly $2^{q-1}$ terms. In each of them it supplies one central index and one index at its sum. Therefore

$$H_x=2^{q-1}(m_x+q\,\mathbf{1}_{x=0}).\qquad (4)$$

A pair with zero sum supplies two central occurrences. This explains why adding such pairs preserves the ratios among positive noncentral weights.

Suppose the positive noncentral counts take $d$ different values. By (4), after division by the common power of two these give $d$ distinct positive integers. Choose one offset for each. Their multiplicities sum to at most $q$, because every pair has a unique sum. Thus

$$T_d=\frac{d(d+1)}{2}\leq q,\qquad d\leq r(q)=\max\{s:T_s\leq q\}.\qquad (5)$$

The center adds at most one value. Solving the quadratic inequality gives the upper bound in (2). At $q=1$ the only pair sums to zero, with weight two. For $q=2$ choose $(1,-2)$ and $(2,-1)$. Their noncentral weights are equal and smaller than the central weight, giving equality.

## 4. Rotations of consecutive blocks

We now realize the distinct multiplicities $1,\ldots,r$ using exactly $T_r$ pairs whenever $r\geq 2$. All pairs will have the form $(i,-\pi(i))$, where $\pi$ is a permutation. An interval of new positive labels and its negative copy may be used independently of earlier labels.

Take consecutive blocks of sizes $u$ and $v$ following the label $b$. On their union use the cyclic shift

$$\pi(b+i)=b+i+v\quad(1\leq i\leq u),$$

$$\pi(b+u+j)=b+j\quad(1\leq j\leq v).\qquad (6)$$

The two image intervals fill the same union in reverse block order. There are $u$ occurrences of the sum $-v$ and $v$ of the sum $u$. The choice $u=1,v=2$ realizes multiplicities one and two on three pairs.

For three distinct multiplicities use the permutation with image list

$$(2,5,4,1,6,3).$$

The ordered differences are $-1,-3,-1,3,-1,3$. Their multiplicities are three, one and two at $-1,-3,3$, respectively. All sums in the two initial constructions lie between $-r$ and $r$ and none is zero. This control over the location of sums allows the construction to continue without collisions.

## 5. Exact attainment and unboundedness

Assume the construction for $r$ has all its sums in $[-r,r]$. Apply (6) after $b=T_r$ with $u=r+1$ and $v=r+2$. The new sums $-(r+2)$ and $r+1$ lie outside the old interval. Their multiplicities are $r+1$ and $r+2$. The new total is

$$T_r+(r+1)+(r+2)=T_{r+2}.$$

Starting separately at two and three proves the assertion for every $r\geq2$. For a prescribed $q\geq 3$, take $r=r(q)$ and pair each remaining $i$ with $-i$. These extra pairs have sum zero. For each $1\leq k\leq r$ some noncentral weight is now $k2^{q-1}$. The central weight is at least $q2^{q-1}$ and $q>r$. This proves Theorem 1.

As an example, for $q=11$ the initial rotation gives sums $-2,1,1$. A second rotation supplies three copies of $-4$ and four copies of $3$. The last pair contributes zero. Dividing all weights by $2^{10}$ leaves $1,2,3,4,12$.

For any candidate bound $B$ and starting point $N$ take $q=T_B+N+2$. The same family has at least $B+1$ weights there. This disproves even a bound required only from some point onward. Allowing the bound to depend arbitrarily on the family does not affect the argument.

## 6. A nested family with one pair per copy

**Theorem 2.** There is a family using a single pair in each copy, with all pairs distinct, such that the list of pairs for $q$ is a prefix of that for $q+1$. For every $q=4b+2$, $b\geq 0$, the histogram has at least $q$ distinct positive weights.

**Proof.** Write the following infinite list row by row. In row $i$ list

$$(-i,1),(-i,2),\ldots,(-i,i).$$

At stage $q$ use the longest prefix of odd length in the first $q$ rows. Its length $s$ is either $T_q$ or $T_q-1$. This length is nondecreasing, the pairs are distinct, and all offsets lie in (1). Take $K=(s-1)/2$ so that the start identity has the required number of positive and negative copies. Use the pairs in order, one in each copy.

For $q=4b+2$ we have $T_q=2(4b^2+5b+1)+1$, so all rows through $q$ are present. Fix $1\leq j\leq q$. The sum in each selected pair is nonpositive. Consequently the first branch of (3) never introduces $n+j$. The offset $j$ disappears in precisely $q+1-j$ copies. In every other copy it survives in both branches. Hence

$$H_j=2(T_q-q-1+j).\qquad (7)$$

These $q$ numbers are strictly increasing and positive since $q\geq2$. This proves the theorem.

## 7. Scope of the negative answer

The histogram method in [3] and the examples in [1] exhibit families with very few distinct weights. Our constructions separate two ways of going beyond those examples. Formula (4) controls repetitions of pair sums in a single product. Formula (7) counts the copies in which a given factor escapes substitution.

This distinction matters when reading [2]. Its Theorem 15.1 assumes a bound independent of $q$ on three auxiliary counts $c_x,C_x,z_x$. It also works with one replacement in each copy. Theorem 2 respects that last restriction. In the notation of [2], the number of selected pairs containing the positive offset $1$ on our full triangular array is

$$c_1=q\quad(q=4b+2).$$

Thus the additional hypothesis of Theorem 15.1 fails. Its conditional conclusion remains intact. Section 5 of [2] discusses compatibility between successive lists. The prefix property in Theorem 2 makes their dependence on a single infinite list explicit.

In [1, p. 148] the proposed constant may depend on the chosen family. Both constructions define a single rule for all $q\geq1$ and exceed every fixed bound. Both use exactly the allowed substitution (2.5), so allowing (2.6) as well cannot restore the universal claim. Inserting zero as an additional weight would only increase the number of values counted.

## 8. Finite checks and a worked example

For $q=6$ the permutation of Section 4 yields six pairs and $64$ terms. At offsets $-3,3,-1,0$ the respective counts are $32,64,96,192$. The single-replacement construction uses $21$ copies. Its positive offsets have weights $30,32,34,36,38,40$, giving six distinct values just on this side of the origin.

For an independent check we generated every matching by fixing the first unused offset, choosing its partner and recursing on the remainder. This visits each matching once. The final column counts matchings attaining (2), including the separate one-pair case.

| Size | Matchings | Maximum | Attaining |
| --- | --- | --- | --- |
| 1 | 1 | 1 | 1 |
| 2 | 3 | 2 | 2 |
| 3 | 15 | 3 | 2 |
| 4 | 105 | 3 | 26 |
| 5 | 945 | 3 | 374 |
| 6 | 10395 | 4 | 54 |
| 7 | 135135 | 4 | 1764 |

The program also expands all terms for every matching through size five, evaluates both sides at four integers and compares the occurrence counts with (4). The general proofs use none of these finite checks.

## 9. Formal verification

In Lean 4 the theorem **identity** evaluates the expanded product for every integer $n$. The theorem **no_zero** verifies that the constant factors never vanish. Theorem **formula** proves twice (4) directly by recursion on lists. Theorem **sharp** proves the optimum, including the one-pair case.

The predicate **Conjecture25** restricts the original assertion to substitution (2.5). Each copy records a list of pairs and all untouched offsets. A permutation check accounts for every input exactly once. The theorem **bridge** compares the literal list of occurrences with the support used for optimization. Theorem **journal** refutes the restricted assertion.

For the second family **nested** verifies the prefix relation, **legitimate** the copy conditions, and **linear** and **no_bound** the growth.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] R. J. Hendel. [Towards Formulating a Tagiuri Generating Method Conjecture](https://www.fq.math.ca/Papers1/56-2/hendel01202018Mar1218.pdf#page=7). The Fibonacci Quarterly 56 (2018), 142–152. Conjecture 5.1.

[2] R. J. Hendel. [Proof of the Tagiuri Histogram Conjecture](https://www.fq.math.ca/Papers1/57-5/hendel.pdf#page=10). The Fibonacci Quarterly 57 (2019), 54–66. Theorem 15.1.

[3] R. J. Hendel. [Proof and Generalization of the Cassini-Catalan-Tagiuri-Gould Identities](https://www.fq.math.ca/Papers1/55-5/Hendel.pdf). The Fibonacci Quarterly 55 (2017), 76–85.
