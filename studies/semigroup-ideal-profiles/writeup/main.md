# The extremal inclusion profile of normalized ideals

## 1. Problem and result

A numerical semigroup $S$ is a cofinite additive submonoid of $\mathbb N$ including zero. Its genus $g$ is the number of missing nonnegative integers and its multiplicity $m$ is its least positive element. A normalized ideal $I$ contains zero and satisfies $I+S\subseteq I\subseteq\mathbb N$. In particular $S\subseteq I$.

Casabella, D'Anna and García-Sánchez ask for bounds on width under inclusion in [Question 6.3](https://arxiv.org/pdf/2302.09647#page=19). Their [coordinate description and product bound](https://arxiv.org/abs/2302.09647) in Theorem 4.4 and Corollary 4.5 control the total size. We study how many ideals can be selected under a restriction on chains. This order matters. The relation defined by being a summand of another ideal, studied for example by [Bonzio and García-Sánchez](https://arxiv.org/abs/2407.21697), poses a different problem.

The [trureturing solution by The Omega Institute](https://the-omega-institute.github.io/trureturing-mdbook/Problems/casabella-danna-garcia-sanchez-ideal-width.html) already gives the ordinary central coefficient bound, its fixed-parameter optimization, a cutoff maximizer and a Boolean lower bound. It also discusses the example in Section 5 below. We give an independent Lean development and ask which semigroups attain the optimum, how the answer changes with a bound on chain length, and what can be gained by accounting for small ranks individually.

Let $W_h(S)$ denote the greatest size of a family with no chain of $h+2$ distinct members. Thus $W_0$ is width. Take $m=d+1$ with $d>0$. Write $g=dq+r$ with $0\le r<d$. Necessarily $q\ge1$. Put $P_t=1+z+\cdots+z^t$. Define

$$
C_h(k)=[z^{\lfloor(h+\sum_i k_i)/2\rfloor}]\,P_h\prod_{i=1}^d P_{k_i}.
$$

Let $b$ have $r$ entries $q+1$ followed by $d-r$ entries $q$. Let $k$ be the Kunz vector of $S$. Then

$$
W_h(S)\ \le\ C_h(k)\ \le\ C_h(b)
   \ =\ W_h\big(m\mathbb N\ \cup\ \{n:n>mq+r\}\big).
$$

**Equality with the last value** holds precisely for the displayed semigroup, with one exception. If $d=2$ and $h=0$, equality holds exactly when $k$ is a permutation of $b$. In fact for every multiplicity-three semigroup the ordinary width is $1+\min(k_1,k_2)$. For $d=0$, the sole semigroup and its only normalized ideal are $\mathbb N$, giving one for all $h$.

[Extremizers](../lean/Extremizers.lean) proves the general statement in `envelope`. [Main](../lean/Main.lean) removes the auxiliary coordinate for ordinary width. The coefficient notation above denotes a count of bounded integer vectors of the indicated sum. Lean uses that count directly. `Exact` combines attainment with a universal upper bound.

## 2. Residue coordinates and a family that realizes full boxes

For any $I$ containing zero and closed under addition of $m$, each nonzero residue column is a tail as soon as it is nonempty. In our case cofiniteness follows from $S\subseteq I$. Index residues by $1,\ldots,d$ and put

$$
x_i(I)=\min\{t\in\mathbb N: mt+i\in I\}, \qquad k_i=x_i(S).
$$

The complement of $I$ contains exactly $x_i(I)$ points of residue $i$. Multiples of $m$ always belong. Thus $g=\sum k_i$ and $0\le x(I)\le k$. The coordinates determine $I$ and reverse inclusion. For $S$ each $k_i\ge1$ by minimality of $m$. [Residues](../lean/Residues.lean) and [Genus](../lean/Genus.lean) prove these claims starting with subsets of the naturals. Lean uses zero-based indices shifted by one for residues.

For $T=m\mathbb N\cup\{n:n>mq+r\}$ the first permitted heights are $b$. Every $x\le b$ determines a normalized ideal by taking all column tails and all multiples of $m$. Indeed addition of a multiple of $m$ preserves the tails and any other summand from $T$ already exceeds the threshold. This is the full-box construction in [Staircase](../lean/Staircase.lean).

## 3. Why the central count controls chains

In an admissible family tag an ideal by the maximum number of strict steps in a chain ending there. This is between $0$ and $h$, and it increases strictly with inclusion. The pairs $(t(I),x(I))$ form an antichain in the ordinary coordinate order. This accounts for the extra factor $P_h$ in [Families](../lean/Families.lean).

For a full box, project the central layer in the enlarged box back to the ideals. The omitted tag is determined by the remaining sum, so projection preserves cardinality. Along any strictly increasing chain of projected ideals the sums strictly decrease and hence the tags strictly increase. At most $h+1$ such ideals can occur. See [Realization](../lean/Realization.lean).

Here is the box argument used for the upper bound. It is a recursive version of the classical de Bruijn–Tengbergen–Kruyswijk symmetric chain construction, discussed by [Srinivasan](https://arxiv.org/abs/1001.0280). Pick two positive spans $a,b$ and denote the corresponding coordinates by $u,v$. Partition the rectangle by the label

$$
c=\min(a-u,v),\qquad 0\le c\le\min(a,b).
$$

Each part is a chain with parameter $w=u+v-c$ running from $0$ to $a+b-2c$. Its inverse is

$$
u=\min(a-c,w),\qquad v=c+\max(0,w-(a-c)).
$$

Keep all other coordinates. Compressing each part reduces the rank by $c$ and total span by $2c$. Thus a middle layer splits exactly into the middle layers of the smaller boxes. Within each part the inverse is order preserving, so an antichain compresses to an antichain. Induct on the number of positive spans. At most one positive span gives a chain and the middle count is one. This proves the bound in [Sperner](../lean/Sperner.lean) and the recursion in [Slices](../lean/Slices.lean).

## 4. Balancing and rigidity

Replacing $a,b$ by $a+1,b-1$ for $b\ge a+2$ preserves every old summand of the middle-count recursion and adds one nonempty middle layer. If $b=a+1$ it just interchanges the spans. To compare any vector to a specified balanced vector of the same sum, move units from coordinates above their targets to coordinates below. Every such donor is strictly larger than the recipient before the move, and the total deficit drops by one. If the initial vector has spread at least two we can first balance its extreme coordinates strictly and then compare to the target. This proves [Balance](../lean/Balance.lean), including necessity of spread at most one. The auxiliary tag span is never moved.

Balanced coordinates may be out of order. Suppose $i<j$ but $k_i<k_j$ and set $u=j-i$. If an ideal had $x_u=0$, it would contain $u$. Adding $mk_i+i\in S$ forces $x_j\le k_i$, so the edge $x_u=0,\ x_j=k_j$ is missing from every family, regardless of the tag.

Apply the rectangle recursion to $a=k_u$ and $b=k_j$. Balance implies $a=b$ or $b=a+1$. In the final part $c=a$ the first coordinate must be zero. For equal spans that whole part is missing. For consecutive spans only the bottom of the compressed unit chain can remain. A new unit span strictly increases the middle count of a box of positive total span, since the new count adds a nonempty neighboring rank to a middle rank. Consequently this final part falls strictly short whenever a positive span remains outside the pair. The last condition fails only for two residues and zero tag span. [Omission](../lean/Omission.lean) proves the strict box loss and [Inversions](../lean/Inversions.lean) applies it to semigroups.

In the exceptional case the square with both spans $\min(k_1,k_2)$ comes from a semigroup containing $S$. Every ideal of that larger semigroup is an ideal of $S$. The middle count of the square is already the middle count of the entire rectangle. This proves the exception and the multiplicity-three formula. More generally every staircase lying coordinatewise below $k$ yields a lower bound by the same containment argument. In particular the all-ones staircase always works. See [Lower](../lean/Lower.lean).

## 5. Lower bounds from rank capacities

Let $N$ be the number of normalized ideals and $a_t$ the size of rank $t$ in the full box with spans $k$. If $W_0(S)\le B$, each rank contributes at most $\min(B,a_t)$, so

$$
N\le\sum_{t=0}^g \min(B,a_t).
$$

[RankBudget](../lean/RankBudget.lean) proves this without assuming rank unimodality of the ideal poset. For $g\ge2$ the two end ranks contribute at most one each. Replacing all other capacities by $B$ recovers the average bound of Remark 4.19. Keeping the small ranks can improve it.

For the source example $S=\langle5,11,17,18\rangle$, the nonzero residue minima are $11,17,18,29$. Thus $k=(2,3,3,5)$ and $g=13$. There are 167 ideals. Using the formula in [Remark 4.19 of arXiv v2](https://arxiv.org/pdf/2302.09647v2) gives $\lceil165/12\rceil=14$. The paragraph immediately before Question 6.3 on page 19 uses 11 as the denominator. The trureturing note already points out this difference, which does not change the reported width of 25.

The box ranks are

$$
1,4,10,19,29,38,43,43,38,29,19,10,4,1.
$$

Capping at 17 gives 166, so width is at least 18. The box bound is 43 and the largest width for these parameters is 50. These calculations are repeated in the [independent test](../scripts/check.py).

To determine the actual width, [Example](../lean/Example.lean) reduces stability under all generators to a finite predicate on four heights. [Cover](../lean/Cover.lean) uses kernel reduction to check the enumeration, a witness of size 25 at coordinate weight five (inclusion rank eight) and a cover by 25 ordered chains. An antichain uses at most one point of each chain. [ExampleWidth](../lean/ExampleWidth.lean) transfers both certificates to subsets of the naturals. No assumption about the existence of symmetric chains in the ideal poset enters this argument.

## 6. Checks and limits

The separate matching test enumerates 369 profiles with $1\le d\le5$, $d\le g\le8$ and $0\le h\le2$. Of those, 93 attain the predicted envelope. It computes width in a product with the tag chain. An antichain there projects injectively and distinct comparable projections force strict tag changes, justifying the reverse interpretation of this test.

The sharp formula optimizes over semigroups. It leaves open how to calculate the width of an arbitrary nonspecial semigroup efficiently and whether further families admit a rank formula. The literature search is recorded in [metadata](../metadata.json). The claims of proof concern the formal statements. Priority has not been established.
