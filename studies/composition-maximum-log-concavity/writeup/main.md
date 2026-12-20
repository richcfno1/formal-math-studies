# Log-concavity of the largest part in fixed-length compositions

> Technical note for the Lean formalization. The main statement is [`FixedParts.conjecture4_unimodal`](../lean/Li.lean). This study has not undergone journal peer review.

**Result.** We prove the unimodality assertion in Li's Conjecture 4. For every total and length, the counts of compositions by largest part form a log-concave sequence. This remains true after weighting each composition according to the last position where its maximum occurs. The proof compares interval sums for two ordered lists of upper bounds. Raising every bound by one and reducing the total by one gives a product inequality that persists when we sum over the positions of the maximum.

## 1   Statement and scope

A composition of $k$ into $n$ parts is an ordered list of positive integers of length $n$ and sum $k$. Write $A_q$ for the number with maximum exactly $q$, for $q\geq1$. Put $P_q(z)=1+z+\cdots+z^{q-1}$ and $P_0=0$. Subtracting one from each part gives, for $k\geq n\geq1$,

$$A_q=[z^{k-n}]\left(P_q(z)^n-P_{q-1}(z)^n\right).\qquad (1)$$

Li [1, Conjecture 4] conjectured that for $k=(c+1)n$, $c$ a positive integer, these counts are unimodal in $q$. The separate prediction for the location of a maximum has a known counterexample [3]. The earlier preprint [2, Conjecture 4.4] asks for a combinatorial proof of unimodality.

**Theorem.** Let $A_{q,i}$ count the compositions whose last occurrence of the largest part $q$ is at position $i$, numbering from zero. For all $1\leq q<r$ and $0\leq i,j<n$,

$$A_{q,i} A_{r+1,j}\leq A_{q+1,i} A_{r,j}.\qquad (2)$$

Consequently, for arbitrary nonnegative integer weights $w_i$, the totals $H_q=\sum_i w_i A_{q,i}$ satisfy $H_qH_{r+1}\leq H_{q+1}H_r$ for $1\leq q\leq r$. In particular $H_q$ is log-concave and unimodal. All weights equal to one give (1) for every length and total, including Li's parameters.

## 2   Comparing bounded compositions

For a list $C$ of nonnegative integers let $W_C(x)$ count positive parts with sum $x$, one per entry, each at most the corresponding entry. A zero bound makes the count zero. The empty list contributes one at zero and zero elsewhere. Allow $x$ to be any integer. Removing the first part gives

$$W_{(u,C)}(x)=R_u W_C(x),\qquad R_u f(x)=\sum_{i=1}^u f(x-i).\qquad (3)$$

The order of the bounds has no effect, by permuting the parts. For functions on the integers taking nonnegative integer values, write $f\preceq g$ if

$$f(x+d)g(y)\leq f(x)g(y+d)\qquad(x\geq y,\ d\geq0).\qquad (4)$$

**Lemma 1.** If $f\preceq g$ and $0\leq u\leq v$, then $R_u f\preceq R_v g$.

First take $u=v$. Fix $x\geq y$ and write $h(t)=f(t+x-y)$. Applying (4) with increment $b-a$ shows that $h(b)g(a)\leq h(a)g(b)$ whenever $a\leq b$. Let $I=[y-u,y)$ and $J=[y+d-u,y+d)$, intersected with the integers. We need

$$\sum_{b\in J}h(b)\sum_{a\in I}g(a)\leq \sum_{a\in I}h(a)\sum_{b\in J}g(b).$$

In the expansion, the terms with both indices in $I\cap J$ give equal sums by exchanging the indices. All remaining pairs have $a\leq b$ and satisfy the termwise inequality.

For $v>u$, each extra term of $R_v g$ pairs with every term of $R_u f$. Its indices satisfy $1\leq i\leq u<j\leq v$, hence $x-i\geq y-j$. Apply (4) at these two integers and sum to finish the proof.

**Corollary.** If $C,D$ have the same length and $C\leq D$ coordinatewise, then $W_C\preceq W_D$. Indeed, the empty-list count satisfies (4) against itself, since a nonzero left side requires $x=y=d=0$. Induct on length using (3) and Lemma 1.

## 3   Increasing the bounds

Write $C^+$ for the list obtained by adding one to each entry. Assume throughout this section that $C\leq D$ coordinatewise and $x\geq y$.

**Lemma 2.** If $0\leq u\leq v$, then

$$W_{(u,C)}(x)W_{(v+1,D)}(y)\leq W_{(u+1,C)}(x)W_{(v,D)}(y).\qquad (5)$$

Set $f=W_C$, $g=W_D$, $a=x-u-1$ and $b=y-v-1$. Raising the first bound adds $f(a)$ to one count and $g(b)$ to the other. Cancel the common product in (5). Reading the sums (3) from the opposite end, we are left with

$$\sum_{i=1}^u f(a+i)g(b)\leq\sum_{i=1}^v f(a)g(b+i).$$

This follows from $a\geq b$ and the corollary to Lemma 1, with nonnegative extra terms on the right.

**Lemma 3.** The simultaneous change satisfies

$$W_C(x)W_{D^+}(y-1)\leq W_{C^+}(x-1)W_D(y).\qquad (6)$$

First raise corresponding bounds one pair at a time, keeping $x,y$ fixed. At each step move the chosen entry to the front of both lists. Their remaining entries stay ordered, so (5) applies at every step. Let $a_i,b_i$ be the successive counts. Then $a_i b_{i+1}\leq a_{i+1}b_i$ and $a_i\leq a_{i+1}$.

Here is the cancellation argument, including zeros. Given $ad\leq cb$, $cf\leq ed$ and $a\leq c$, we have $af\leq eb$. If $c=0$, then $a=0$. If $c>0$ but $d=0$, then $f=0$. Otherwise multiply the inequalities and cancel $cd$. Iteration gives $W_C(x)W_{D^+}(y)\leq W_{C^+}(x)W_D(y)$.

Finally, $C^+\leq D^+$, so the corollary applied at $x-1,y-1$ with $d=1$ supplies one further product inequality. Compose it with the preceding one using $W_C(x)\leq W_{C^+}(x)$. This proves (6).

## 4   Selecting the last maximum

Delete the last occurrence of the largest part $q$ at position $i$. The $i$ earlier parts can be as large as $q$. All $n-1-i$ later parts must be smaller. Conversely the deleted entry can be reinserted uniquely between these two lists. Write $C(q,i)$ for the list of these $n-1$ bounds in order, where $[u]^a$ denotes $a$ copies of $u$ and juxtaposition means concatenation. Then

$$C(q,i)=[q]^i[q-1]^{n-1-i},$$

$$A_{q,i}=W_{C(q,i)}(k-q).\qquad (7)$$

When $q<r$, every entry of $C(q,i)$ is at most $q$ and every entry of $C(r,j)$ is at least $r-1\geq q$. This works even when $i$ and $j$ are unrelated. In (6) take

$$C=C(q,i),\quad D=C(r,j),\quad x=k-q,\quad y=k-r.$$

We have $C^+=C(q+1,i)$ and $D^+=C(r+1,j)$. Equation (7) now gives (2).

Multiplying (2) by $w_i w_j$ and summing over all ordered pairs gives $H_qH_{r+1}\leq H_{q+1}H_r$. This inequality holds with equality for $q=r$. Taking $r=q+1$ proves log-concavity.

**Unimodality.** The weighted sequence vanishes for $q>k$, so choose a maximum at $p$. If $H_p=0$ the assertion is trivial. Otherwise, for $1\leq q<p$ use

$$H_qH_p\leq H_{q+1}H_{p-1}\leq H_{q+1}H_p.$$

For $r\geq p$ we have

$$H_pH_{r+1}\leq H_{p+1}H_r\leq H_p H_r.$$

Dividing by $H_p$ proves weak increase up to $p$ and weak decrease afterwards. This argument also handles initial and terminal zeros. In particular it needs no assumption about the support of the position weights.

## 5   Examples and verification

When $n=3,k=6$, the positive-part counts at maxima $1,2,3,4$ are $0,1,6,3$. Thus unimodality holds even though the two predicted positions for $c=1$ and $n=3$, namely $1$ and $2$, both miss the maximum. This example is already recorded in [3]. Ties can occur, as the next table shows.

| $n$ | $k$ | Nonzero counts |
|---|---|---|
| $3$ | $6$ | $1,6,3$ |
| $4$ | $8$ | $1,18,12,4$ |
| $5$ | $10$ | $1,50,50,20,5$ |

**Lean 4 formalization.** All names below are in `FixedParts`. The file [`Parts.lean`](../lean/Parts.lean) gives an explicit finite set of lists. Theorem `compositions_spec` characterizes membership by length, positivity, total and maximum. The files [`PolynomialCount.lean`](../lean/PolynomialCount.lean) and [`Li.lean`](../lean/Li.lean) identify the cardinality with (1) and check the difference in the integers. The auxiliary index in `exactAt` starts at zero, and `li_shift` restores $q$ as the actual maximum.

Theorems `compare_counts`, `compare_raise` and `lift_step` prove the comparison lemmas. The position counts are verified in `marked_spec` and `term_card`. The proof also recovers their sum by telescoping the successive replacements of a bound $q-1$ by $q$. The weighted result is `weighted_strong`. Theorems `li_log_concave` and `conjecture4_unimodal` work directly with Li's coefficient difference for every positive $q$.

As an independent check, the [Python script](../scripts/check.py) enumerates all 262143 positive compositions through total 18 by cuts, compares with inclusion-exclusion and checks (2) for every pair of positions in that range.

### References

[1] J. Li. [Asymptotic Estimate for the Multinomial Coefficients](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.pdf#page=3). Journal of Integer Sequences 23 (2020), Article 20.1.3, pp. 1–3, Conjecture 4.

[2] J. Li. [Asymptotic estimate for the polynomial coefficients](https://arxiv.org/pdf/1405.1803#page=8). arXiv:1405.1803, 2014, p. 8, Conjecture 4.4.

[3] trureturing. [Li's fixed-length composition mode](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.html), Theorem 1.4 and discussion, accessed 19 December 2026. See also [OEIS A180281](https://oeis.org/A180281).
