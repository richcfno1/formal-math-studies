# Extremal sums and the sharp threshold for distance k − 2

*Technical note accompanying the Lean formalization.*

**Result.** We prove Conjecture 2.9 of Dantas e Moura et al. We first construct two sequences independently of the least missing value rule. One predicts the weights and the other predicts the maximum legal sum. A strict comparison at a displacement of two verifies both predictions. We also prove the precise first failure at parameter seven.

## 1. Two sharp boundaries

Let $k\geq7$, $g=k-2$ and $S=\{1,\ldots,k\}\setminus\{g\}$. A finite set of positive indices is legal if its pairwise distances lie outside $S$. Write $[m]=\{1,\ldots,m\}$. Define $a_n$ as the least positive value missing from sums over legal subsets of $[n-1]$ [1, Definitions 1.9 and 1.10].

**Theorem 1.** For every $k\geq8$ we have

$$a_{n+1}=a_n+a_{n-k}\quad(n\geq k+2). \qquad (1)$$

Equality fails at $n=k+1$. For $k=7$ it holds from $n=9$ through $21$, but $a_{23}=205$ whereas $a_{22}+a_{15}=203$.

The printed conjecture has $n>k+2$. Our theorem proves that assertion, sharpens its starting point and explains the lower cutoff on $k$. The computational range reported immediately after the conjecture in [1] is too broad. The failure at $k=7$ lies inside that range.

## 2. The initial values

Each term exists since there are only finitely many subsets of the preceding indices. The empty set gives zero. Before adding index $i$, all values below $a_i$ are attainable, and the singleton supplies $a_i$ itself. The weights therefore increase strictly.

We claim that for $k\geq7$ the initial values are

$$a_i=i\ (1\leq i<k),\quad (a_k,a_{k+1},a_{k+2})=(k+1,k+2,k+4). \qquad (2)$$

On $[k-2]$ at most one index can be selected, giving the initial run of consecutive integers. On $[k+1]$ the only possible pairs are

$$\{1,k-1\},\quad\{2,k\},\quad\{3,k+1\}.$$

No triple is possible since $2g>k$. The first pair supplies $k$, so the next missing value is $k+1$. The second pair then supplies $k+3$, leaving $k+2$ missing. With the next singleton present, the third pair supplies $k+5$, and $k+4$ is missing. This proves (2) and excludes equality in (1) at $n=k+1$.

For every $n>k$, adjoining $n$ to legal subsets of $[n-k-1]$ covers the entire interval from $a_n$ through $a_n+a_{n-k}-1$. All new distances exceed $k$. As in Proposition 1.11 of [1], we conclude

$$a_{n+1}\geq a_n+a_{n-k}. \qquad (3)$$

## 3. A comparison independent of the missing sums

Define $b_0=0$. Give $b$ the initial values (2), and define all later terms using (1) with $b$ in place of $a$. Also define $H_j=0$ for $j\leq0$ and

$$H_m=b_m+H_{m-g}\quad(m\geq1). \qquad (4)$$

Suppose the actual weights agree with $b$ through index $m$. Every legal sum on $[m]$ is at most $H_m$. Indeed, the largest selected weight is at most $b_m$. After deleting it all remaining indices are at most $m-g$, so induction gives the bound.

**Lemma 2.** For $k\geq8$ and all $m\geq0$ one has

$$H_m<b_{m+2}. \qquad (5)$$

Here is why this suffices. Assume agreement through $n\geq k+2$ and consider a legal sum equal to $b_{n+1}=a_n+a_{n-k}$ on $[n]$. If it uses $n$, the rest sums to $a_{n-k}$. All indices above $n-k$ would contribute too much. Index $n-k$ itself is forbidden at distance $k$. A sum on $[n-k-1]$ cannot equal $a_{n-k}$ by definition.

Omitting $n$ gives at most $H_{n-1}<b_{n+1}$ by (5). Thus the candidate is missing, and (3) forces equality. This inductive argument uses agreement only below the new index. The next two sections prove (5) using exclusively the prescribed sequence $b$.

## 4. A four-step comparison

Write $F(d)=b_d+b_{d+1}-b_{d+4}$. We first prove

$$F(d)\geq0\quad(k\geq9,\ d\geq3)\quad\mathrm{or}\quad(k=8,\ d\geq14) \qquad (6)$$

When $d\geq k+3$, applying the defining recurrence at each of the three indices gives

$$F(d)=F(d-1)+F(d-1-k). \qquad (7)$$

For $k\geq9$ it suffices to verify $3\leq d\leq k+3$. When $d+4<k$, we have $F(d)=d-3$. In the remaining eight cases use the following consecutive weights beginning with $b_k$, each written as an increment over $k$.

$$(b_{k+j}-k)_{j=0}^7=(1,2,4,6,9,13,18,24).$$

Substitution at $d=k-4,\ldots,k+3$ gives $F(d)$ equal to $k$ minus, respectively,

$$8,\ 7,\ 7,\ 6,\ 6,\ 7,\ 8,\ 9.$$

At $k=8$ the comparison fails at $d=11,12,13$. We restart the induction with nine values. At $d=14,\ldots,22$ the values of $F(d)$ are $0,1,3,5,6,6,5,4,3$. Equation (7) now proves the second part of (6).

## 5. The maximal sum

**Proof of Lemma 2.** For $m+2<k$ we have $H_m=m$. For $m=k-2,\ldots,k+2$ use $H_m=b_m+m-g$ to obtain successive differences $b_{m+2}-H_m$ of $3,2,1,1,1$.

For $k=8$ we further evaluate (4) directly at $m=11,\ldots,21$. The corresponding differences are

$$2,\ 3,\ 3,\ 2,\ 3,\ 3,\ 3,\ 3,\ 2,\ 1,\ 2.$$

In all remaining cases put $d=m-k$. We have $d\geq3$ for $k\geq9$ and $d\geq14$ for $k=8$. Apply strong induction at the smaller index $m-g=d+2$ and then (6). This yields

$$H_m=b_m+H_{d+2}<b_m+b_{d+4}\leq b_m+b_d+b_{d+1}=b_{m+2}.$$

The final equality uses two consecutive steps of the prescribed recurrence. This proves Lemma 2 and therefore (1).

**Theorem 3.** For $k\geq8$ the maximum legal sum on $[m]$ is $H_m$ and is attained uniquely. The positive indices among $m,m-g,m-2g,\ldots$ realize it since all distances beyond the first gap exceed $k$. The sequence $H_m$ is strictly increasing by (4) and strict increase of $b_m$. Hence a maximizer must contain $m$ when $m>0$, and after deletion must maximize on $[m-g]$, taken empty for $m\leq g$. Induction proves uniqueness.

## 6. When the maximum overshoots by one

Set $k=7$ and keep the same prescribed weights. We verify agreement through index 22. Direct use of (2) and the recurrence gives the following terms, starting at index one.

$$1,2,3,4,5,6,8,9,11,13,16,20,25,31,39,48,59,72,88,108,133,164.$$

For $8\leq m\leq16$ the differences $b_{m+2}-H_m$ are $1,1,2,2,1,2,2,2,1$. For $17\leq m\leq20$, however, $H_m=b_{m+2}+1$. It remains to exclude the single value $H_m-1$.

**Claim.** For $0\leq m\leq20$, if $m$ is not congruent to 1 modulo 5 and the set omits $m-1$, no legal sum using weights $b$ on $[m]$ equals $H_m-1$.

For $m=0$ the target is negative. For $m\geq2$ omitting $m$ gives at most $H_{m-2}$, which is strictly less than $H_m-1$ since $H$ increases strictly in integers. Selecting $m$ confines the remaining indices to $[m-5]$ and forbids $m-6$. The same claim at $\max(0,m-5)$ applies by induction. This proves the claim.

For $17\leq m\leq20$, direct substitution shows $H_{m-1}<H_m-1$. Thus $m$ is forced and $m-1$ unavailable. The claim applies. The argument of Section 3 therefore works through $m=20$, proving agreement through index 22.

## 7. The exact first failure

At the next step the predicted value is $a_{22}+a_{15}=164+39=203$. It is attained by the legal set $\{6,11,16,21\}$. Adding index 1 is legal and supplies 204. By (3) all smaller nonnegative values were already available.

We show that 205 is missing. Since $H_{21}=204$, any representation on $[22]$ must contain 22. The remainder would be 41. The next possible index is at most 17, but $a_{17}=59$ is too large. Distances six and seven are prohibited, so the next index is at most 14.

Since $H_{13}=37$, index 14 must be present. Its weight is 31, leaving 10. Index 9 has weight 11 and cannot be used. Again excluding the two forbidden distances leaves at most index 6, with $H_6=7$. This contradicts the required remainder. We have proved

$$a_{23}=205\ne203=a_{22}+a_{15}. \qquad (8)$$

This completes Theorem 1. The overshoots in Section 6 explain why a failed comparison of maximal sums need not immediately imply failure of a recurrence for missing values. At index 23 the residue class changes and the last weight in a maximizing chain on $[21]$ is one. Deleting it supplies exactly the predicted value.

## 8. Formal statements and checks

In Lean, **Source** is a least-element condition over sums of finite index sets. Existence, uniqueness on positive indices and strict increase are proved from the definition. The equivalence with the absolute difference formulation is **ordered**.

The objects **term** and **chain** are the independent sequences $b$ and $H$. The theorem **span** establishes (5) and **agreement** converts the absence of successive targets to agreement of the two weight sequences. **journal** states the result with the published quantifiers. The theorem **maximum_unique** verifies the maximizing set is unique.

The proof of **sharp_parameter** uses **exact_failure**, which establishes both values in (8), and the full prefix result. All finite numerical comparisons in Lean use kernel reduction or arithmetic proofs.

An independent program tests every distance when extending subsets. It checked 3,208 terms and the unique maximizing sets on the corresponding preceding prefixes for $7\leq k\leq40$, stopping at term 23 for $k=7$.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] G. Z. Dantas e Moura, A. Keisling, A. Lilly, A. Mauro, S. J. Miller, M. Phang and S. Velazquez Iannuzzelli. [Recurrence Relations for S-Legal Index Difference Sequences](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9). The Fibonacci Quarterly 61 (2023), 257–274. Conjecture 2.9, p. 265.

[2] The same authors. [Preprint, arXiv:2210.10577](https://arxiv.org/abs/2210.10577).

[3] G. Z. Dantas e Moura et al. [S-LID sequences, computational repository](https://github.com/ZeusDM/S-LID-sequences).
