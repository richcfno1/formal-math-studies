# Separating families and a universal frequency constant

## The finite question

Let $F$ be a finite union-closed family on its nonempty union $V$. Put $M=|F|$, $n=|V|$ and $D=\max_{i\in V}|\{X\in F:i\in X\}|$. The family is separating if each pair of distinct points is distinguished by some row. Write $c\le1$ for a number such that every finite union-closed family with at least two distinct rows has some point in at least a fraction $c$ of its rows.

How much can separation improve this bound at a prescribed size? We prove that for any integer $2\le h\le M-D$,

$$
 n+h\le M,\qquad (h-1)^2\log h\le (1-c)h(M-n-1)\log M. \tag{1}
$$

All logs are natural. Only the universal premise uses families on other ground sets. For $M-D\le1$ the elementary bound $D\ge M-1$ applies directly.

Here is the issue with a simple deletion argument. Removing one distinguished row per point and the top row leaves few rows and can reduce every column degree. Closure may disappear. We will use closed slices to sample almost entirely from those remaining rows. We first choose how often each slice is sampled. A separate product argument then transfers the universal premise to that mixture.

## Closed slices

Complement the rows to obtain an intersection-closed family $B$ with $\varnothing\in B$. All point degrees in $B$ are at least $h$. Put $q=1-c$. Complementation of an arbitrary intersection-closed family of at least two rows gives the following rule, called `Cap q` in Lean. Some point has relative degree at most $q$. Unused points are allowed in this rule.

Write $S_i$ for the rows of $B$ containing $i$. Their intersection $m_i$ belongs to $B$, contains $i$ and is contained in every row of $S_i$. In particular $m_i$ determines $S_i$, so separation makes these $n$ rows distinct. Remove them and the empty row to obtain $R$ of size $r=M-n-1$.

For each $i$, choose $j$ minimizing $|S_j|$ among $S_j\subseteq S_i$. If $m_k$ contains $j$, then $S_k\subseteq S_j$. Minimality and separation force $k=j$. Thus $S_j$ has just one row outside $R$. Each of its rows contains $i$. Shrink $S_j$ to an intersection-closed family $C_i$ of size $h$ by repeatedly deleting a largest row. A deleted row cannot be the intersection of two remaining rows since either would have to contain it. Choose $A_i\subseteq C_i\cap R$ of size $d=h-1$. This proves $r\ge h-1$ and the first part of (1).

## An integer choice of weights

Fix a positive integer $a$. Choose a list $f(1),\ldots,f(a)$ of points, allowing repetitions, that minimizes the squared Euclidean norm of

$$
 v=\sum_{t=1}^a \mathbf 1_{A_{f(t)}}\in\mathbb R^R.
$$

Replacing entry $t$ by $j$ changes $v$ by a vector of squared norm at most $2d$. Expanding the square at the minimum gives

$$
 \langle v,\mathbf 1_{A_{f(t)}}\rangle
 \le \langle v,\mathbf 1_{A_j}\rangle+d.
$$

Sum over $t$ and use Cauchy–Schwarz with $\sum_X v_X=ad$. Every row in $A_{f(t)}\cap A_j$ is a row of $C_{f(t)}$ containing $j$. Hence the **same** list works for every $j$,

$$
 a d^2 \le r\left(\sum_{t=1}^a \deg_{C_{f(t)}}(j)+d\right). \tag{2}
$$

This discrete Gram matrix argument avoids any rationality assumption on optimal real weights.

## Mixing slices by products

We prove the following special case of the comparison for subfamilies discussed under [related work](#related-work). Take any list of $a$ intersection-closed subfamilies of $B$, each of size $h$. Pad the list with $b$ copies of $\{\varnothing\}$, giving $k=a+b$ families $V_i$. Suppose

$$
 a\log M < k\log h.
$$

Then some $x$ satisfies

$$
 \sum_{i=1}^a \deg_{V_i}(x)\le qkh. \tag{3}
$$

**Symmetrization.** Form a product $P_i=\prod_{\sigma\in S_k} V_{\sigma(i)}$ on disjoint point blocks, one block for each permutation. Its rows are tuples and intersections act blockwise. Every $P_i$ has the same size $N$, with $\log N=k!\,(a/k)\log h>0$.

For two distinct indices $i,j$, let $D_{ij}$ be the product with factor $B$ where both slots are unpadded and $\{\varnothing\}$ elsewhere. Every meet between $P_i$ and $P_j$ lands in $D_{ij}$. Further meets with any row of the ambient product of copies of $B$ stay in $D_{ij}$.

For $k\ge2$, the log size of $D_{ij}$ is $k!\,a(a-1)\log M/(k(k-1))$, strictly below $\log N$ by the hypothesis and $a\le k$. In Lean, `pair_lt` averages a matrix whose diagonal costs are $\log |V_i|$. Its off-diagonal costs are $\log M$ when both slots are live and zero otherwise. The sum of all costs is at most $a^2\log M<ka\log h$. Subtracting the diagonal gives the same strict comparison. The padding hypothesis rules out $k=1$ here.

**Power amplification.** For $s\ge1$ take the union $U_s$ of all $P_i^s$ and all $D_{ij}^s$. It is intersection-closed by the absorption property. The union $E_s$ of the latter terms has at most $k(k-1)(N-1)^s$ rows. It also contains every overlap of two different primary powers, since any common row is its own meet. Thus for every coordinate $y$,

$$
 N^s\le |U_s|\le kN^s+|E_s|,\qquad
 \sum_i\deg_{P_i^s}(y)\le \deg_{U_s}(y)+k|E_s|.
$$

Apply `Cap q` to $U_s$, of size at least two. The sum of relative frequencies at the selected coordinate equals $\sum_i p_{V_i}(x)$ for some original point $x$, since each permutation just reorders the slots. Here $p$ denotes relative degree. The minimum of this sum over the original points is independent of $s$. It is at most $qk+(q+k)|E_s|/N^s$ for every $s$, and hence at most $qk$. The padded slots contribute zero, giving (3).

## Finite conclusion

Use the list from (2) in (3) and choose $k=\lfloor a\log M/\log h\rfloor+1$. We have $k\ge a$ since $M\ge h$. The point produced by (3) is covered by (2). Consequently

$$
 a(h-1)^2\le r\big(qkh+h-1\big).
$$

Divide by $a$ and let $a$ grow. Since $k/a\to\log M/\log h$, this proves (1). The formal proof chooses a single sufficiently large integer $a$ if the proposed inequality fails.

Using $(h-1)^2/h\ge h-2$ gives

$$
 (h-2)\log M \le qr\log M+(h-2)\log(M/h)
 \le qr\log M+M,
$$

where $\log t\le t-1$. Thus $h\le qr+2+M/\log M$. A separate test in `half_test` gives a half-frequency point whenever $M\ge2$ and

$$
 (1-c)(M-n-1)\log M < (M/2-2)\log(M/2). \tag{4}
$$

Indeed a failure of the half-frequency conclusion would allow $h=\lfloor M/2\rfloor+1$. Inequality (1) then contradicts (4), using $h\ge M/2\ge1$.

The dual description in Lean allows any finite nonempty point type and requires the top row in the original family. The top is automatic on the union of a nonempty finite union-closed family. Subtractions in (1) take place in the reals. The deletion proof exhibits the nonnegative integer residual cardinality before it is used. The floor formula in the test uses integer division by two. All divisions by logarithms concern sizes at least two.

## The opposite construction

The formal theorem `crown_bound` starts with a union-closed family $H$ containing its top on $t\ge1$ points. Let $n\ge2t$. Map the $n$ points onto the old points with all fibers of size at least two. Replace each old row by its preimage and adjoin all $n$ co-singletons. Every preimage omitting a point omits its entire fiber. The two kinds of rows therefore do not overlap. The union of any new row with any row is either that co-singleton or the top. The co-singletons separate the points. Each new column has its old degree plus $n-1$ and the row count is $|H|+n$.

## Consequences outside the Lean statements

Let $c_*$ be the infimum of maximum frequencies over all finite union-closed families with at least two rows. This is a universal lower bound directly by definition. A one-row family on a nonempty union has frequency one. The power set shows $c_*\le1/2$. Hence Frankl's conjecture is equivalent to $c_*=1/2$.

For integer pairs with $M\to\infty$ and $n/M\to\alpha\in(0,1)$, the smallest possible maximum frequency of a separating family with exactly those two parameters tends to

$$
 c_*+(1-c_*)\alpha. \tag{5}
$$

The same holds at $\alpha=0$ if $n/\log M\to\infty$. The lower estimate follows from `frequency_linear` with $h=M-D$, treating $h\le1$ directly. Here is the full size adjustment for the upper estimate.

Fix $\varepsilon>0$ and choose a finite family with maximum frequency $u<c_*+\varepsilon$ and $s\ge2$ rows. A product of $k$ copies has $m+1=s^k$ rows and the same maximum frequency. Fix $k$ so large that $m\ge2$ and $u(1+1/m)^2<c_*+\varepsilon$. Deleting a smallest row preserves union closure, since no two surviving rows can have union equal to that row. This makes a second building block of size $m$, with maximum frequency at most $u(1+1/m)$.

For $L=M-n$ choose $\ell$ with $m^\ell\le L<m^{\ell+1}$. Eventually $\ell\ge m^2$ and $(1+1/m)^\ell\ge1+\ell/m>m$. The $\ell$-fold products using $j$ larger blocks have sizes $m^{\ell-j}(m+1)^j$ for $0\le j\le\ell$. The first size at least $L$ is at most $(1+1/m)L$. Delete smallest rows until exactly $L$ remain. The top remains, the maximum frequency is below $c_*+\varepsilon$, and the ground set has size $O_\varepsilon(\log L)$. It can be doubled within the prescribed $n$ points for all large pairs in the stated range. The opposite construction now gives

$$
 D\le (c_*+\varepsilon)(M-n)+n-1.
$$

Let $\varepsilon$ decrease to zero. This proves (5) with the specified quantifiers. Without a growth assumption at $\alpha=0$, the pairs $M=2^n$ would already require deciding whether $c_*=1/2$.

For any universal $c<1/2$, a sequence of separating counterexamples with $M\to\infty$ must satisfy

$$
 \liminf M/n\ge\frac{1-c}{1/2-c}=1+\frac{1}{1-2c}. \tag{6}
$$

If $c_*<1/2$, (5) conversely provides counterexamples along every fixed limiting ratio $M/n$ strictly larger than (6) evaluated at $c_*$. Nothing here decides the boundary case.

[Sawin, Theorem 1](https://arxiv.org/pdf/2211.11504#page=1) gives $c=(3-\sqrt5)/2$ on the nontrivial families considered here, yielding $3+\sqrt5$ in (6). Using the computer-assisted bound $2807169/6944990$ stated in [Shao and Zhou, Theorem 1](https://aixiv.online/html/2612.04396v1) would give about $6.219238$. These numerical inputs are external. The formalization proves the transfer for any supplied universal bound and does not check the cited frequency proofs or computations.

## Related work

* [Falgas-Ravry, Lemma 2](https://arxiv.org/pdf/1101.2589#page=5) constructs distinguished rows for separating families. [Long's residual count](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/entropy-cubes/README.md) and [Mira-Cult's first deletion](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/union-closed-families/manuscripts/projection-entropy.md) analyze what remains after removing maximal avoiding rows. The latter note also obtains a stronger ratio restriction under an additional projection hypothesis. [Gebendorfer's study of minimal regular counterexamples](https://www.researchgate.net/publication/411040817_Structure_Residual-Degree_Bounds_and_Target_Capacity_for_Minimal_Regular_Counterexamples_to_Frankl%27s_Union-Closed_Sets_Conjecture) uses a universal frequency bound on an avoiding section.
* [Mira-Cult, equation (3)](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/union-closed-families/manuscripts/entropy-below-infimum.md) gives the subfamily comparison behind (3) above. [Long, Section 1, equation (1)](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/tensor/amplification/descent/weights/README.md) gives a comparison via independent labels, including the use of an absorbing row. [Long's conditional transfer](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/entropy-cubes/transfer.md) discusses a related asymptotic ratio under additional entropy estimates. Our proof takes the uniform universal frequency bound as its only outside premise. We use equal-size closed slices and a single list chosen by minimizing a quadratic form. This gives the explicit finite remainder in (1).
* [Hu's theorem, proof note, Theorem 1](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/HuResult.pdf) uses replicated columns and co-singletons to relate a separating-family threshold to a universal frequency guarantee. The upper construction here replicates every point and counts the rows exactly.
* Our companion workspace's product and permutation arguments in `Frankl/transport/Blocks.lean`, `Frankl/transport/Schedule.lean` and `Frankl/dual/Shuffle.lean` are adapted in Products and Balance. The power argument also draws on `Frankl/dual/Pool.lean` and the exact-size discussion uses the product and deletion argument from `Frankl/dual/Sizes.md`. All proofs used by the formal results are included in this directory.

The parent question is [Bruhn and Schaudt, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1). The finite question (1) is posed here. The search did not settle priority. The comparison and the construction have clear antecedents.
