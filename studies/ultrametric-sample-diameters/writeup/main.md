# What diameter observations retain about a genealogy

## Two observation models

On a rooted tree with unlabeled leaves, place height zero at the leaves and number the internal vertices in increasing order from descendants toward ancestors. There are no ties. The distance between two distinct leaves is the height of their least common ancestor. Suppose that each draw selects a leaf independently and uniformly, with replacement.

First consider a **binary** tree on $n$ leaves. For each $k>0$ we observe the law of the diameter of a $k$-sample. We retain only the marginal laws. In particular, there is no information coupling the diameters of a pair and of a triple extending that pair. These data determine exactly the chronological sequence of unordered child-size pairs. We prove a sharp rule for the order of merges producing the largest ambiguity and bound the largest possible ambiguity on $n$ leaves between $n!/16^n$ and $(n-2)!$, for every $n\ge2$.

Next consider an arbitrary finite ultrametric space with at least two points and with a single branching ball per positive distance. Vertices may have more than two children. Besides the pair law, retain the set of $0<i<j$ which occur as
$$
 (d(X,Y),d(X,Z))=(i,j).
$$
Only the positivity of each such triple count is needed. These data determine the space up to isometry.

The proofs use different representations. The first part formalizes chronological merge histories and actual counts of tuples crossing a merge. The second starts from an ultrametric distance matrix. We explain the standard identification below. The Lean results in the two models are independent.

## Recovering the merge schedule

A schedule $T=(p_1,\ldots,p_{n-1})$ specifies the sizes $p_t=(a_t,b_t)$, with $1\le a_t\le b_t$, joined at each rank. At a given rank, let the two child sets have $a,b$ leaves. An ordered sample has diameter exactly that rank if it lies inside their union and meets both children. For $k>0$, the all-left and all-right sets of tuples are disjoint. Thus the jump at that rank, multiplied by $n^k$, is
$$
 J_k(a,b)=(a+b)^k-a^k-b^k .
$$
The zero-diameter count is always $n$. We use integer counts at fixed $n$, so no floating-point likelihoods or estimates enter the proof. In `UTData` the actual tuple type is the functions from `Fin k` into the disjoint sum of two finite sets. The identity is proved in additive form with no truncated subtraction.

Now $J_2=2ab$ and $J_3=3ab(a+b)$. The product is positive, so these two counts give the sum and product, hence the ordered values of $a,b$. This proves the equivalence of all marginal observations, the observations at $k=2,3$, and equality of the schedule.

The pair law alone loses information. On nine leaves take four consecutive merges of type $(1,1)$, followed by $(2,2)$. In the next two ranks choose either order of $(1,4),(2,2)$, then join $(4,5)$. Both middle products equal four, yet the sums are five and four. Lean verifies both schedules, equality of pair counts, inequality of triple counts, and fiber sizes six and twelve in the two orders.

## Counting the remaining ambiguity

### State, history and unlabeled leaves

Keep a set $P_z$ of active internal ranks for every size $z$. All sets start empty. After a merge, remove the chosen children and place the new rank in $P_{a+b}$. Leaves have no rank and are supplied where needed. A record is a list of choices, each a pair of finite sets. The first set contains the selected ranks of size $a$, and the second contains those of size $b$. For $a=b$ put both internal children in the first set to forget their order. Each leaf contributes no rank.

Write $s_z=|P_z|$. A legal step has the indicated positive ordered sizes and enough internal ranks in each required set. A complete schedule has length $n-1$, all outputs at most $n$, and leaves just one rank of size $n$ in the final inventory for $n>1$. The empty schedule on one leaf has an empty inventory.

These conditions protect against overcounting. In `UTRank` a live identifier has exactly one size and predates its use. A legal child record determines the whole schedule, even if the sizes are erased. A nonempty first group identifies its size from the live ranks, while an empty first group implies size one. A missing second group implies a tie. Every internal rank except the last occurs exactly once as a child, and all other identifiers occur zero times. The proof tracks any one identifier through the updates. When one step remains, a surviving earlier rank would contradict the final stock of one, since that step creates a fresh rank. Also there are exactly $n$ leaf slots for $n>1$, by summing stock balance over all sizes. Indeed $n-1$ births leave one internal rank, so $n-2$ internal children fill the $2(n-1)$ slots apart from the leaves.

To interpret the record, attach the specified smaller ranks at each vertex and fill the remaining slots with new leaves. Every edge goes up in rank and each vertex other than the root has a unique parent. Child sizes agree by induction. Conversely, reading a tree in rank order gives the record, independent of its leaf labels or planar drawing. This is also the bridge to distance matrices. Cutting the tree at each height partitions the leaves into balls. The first common ball of two leaves gives their distance. In reverse, taking these partitions in increasing order recovers the merges. This interpretation of the two finite models is in prose. Lean proves the individual rank, tuple and distance assertions directly.

### Exact formula

Let $W(T)$ denote the size of the fiber of the full system of marginal diameter laws. Multiply the following quantities, using the inventories immediately before each step.

| Merge | Number of choices |
|---|---:|
| $a=b=1$ | $1$ |
| $a=1<b$ | $s_b$ |
| $1<a<b$ | $s_a s_b$ |
| $1<a=b$ | $\binom{s_a}{2}$ |

This product equals $W(T)$. The choices are products of finite sets of subsets of prescribed cardinality. Distinct first choices give disjoint sets of histories, and prepending a fixed choice is injective. Though different choices alter the available identifiers, they always induce the same next inventory. Induction proves the product rule and gives existence whenever the schedule is complete. A fiber is a singleton exactly when every factor is one. The formal statement `formula` counts a subtype of `Ranked n` satisfying equality of all positive-sample observations. An explicit equivalence with the finite set of records proves the count.

This counting problem has a classical formulation in terms of the sequence of numbers of families of each size at each epoch, usually called an $f$-sequence. At a binary merger, two sizes disappear and their strictly larger sum is added. The vector changes thus give the child pairs. Conversely the pairs determine all the vectors from the initial singleton population. The count agrees with Sainudiin, Stadler and Véber, cited below.

## The optimal order of a prescribed multiset of merges

Keep the multiset of merges fixed, including the two child sizes of each merge, but allow their chronological order to vary over complete schedules. Write $B_z$ for the number of outputs of size $z$, and $e$ for the number of steps $a=b>1$. Then
$$
 \boxed{\quad W(T)\,2^e\ \le\ \prod_{z=2}^n B_z!\quad}
$$
with equality exactly when every production of size $z$ precedes every use of size $z$ as a child, simultaneously for all $z$. Sorting by nondecreasing output size always realizes equality.

For the proof, temporarily pool the available ranks with all future births, counted by size. At inventory $s$ with remaining schedule $U$, write $r_z=s_z+B_z(U)$. If the first step requires $d_z$ internal children of size $z$, the next pooled inventory is exactly $r_z-d_z$. The newly created rank was already counted. For each size,
$$
 \binom{r_z}{d_z}\,d_z!\,(r_z-d_z)!=r_z!.
$$
The product of $d_z!$ at this step is two in the tied internal case and one otherwise. Thus replacing actual stocks by the pooled ones in the choice factors telescopes all factorials. The final factorial product is one. The replacement is strict whenever some required positive $d_z$ has $s_z<r_z$, by strict increase of the binomial coefficient for legal choices. Sizes of one never have future births. The same argument rules out all other equality cases.

To see attainability, for each size compare initial stock plus births with demands plus final stock. This balance is invariant under permutation of the merges. In order of nondecreasing output, none of the first step's required sizes can be produced at that step or later. All needs are therefore met by current stock. Updating preserves the balance and induction gives a legal schedule with the same final state. The proof works for every ordering satisfying the equality condition. The formal theorem `maximize` produces an actual ranked tree with the sorted schedule and compares its fiber with every tree realizing any permutation.

## The worst case has factorial scale

The final size $n$ is produced exactly once, since it can never be consumed. The other birth counts sum to $n-2$. Combining factorials via $a!b!\le(a+b)!$ gives $W(T)\le(n-2)!$.

For a lower bound that works at odd sizes too, first consider $m$ blocks of common size $a>1$, each with a distinct root rank. We claim that some schedule reducing them to one block has weight at least $(m!)^2/16^m$. For $m=1$ this is immediate. Write $m=2q+r$ with $r\in\{0,1\}$. Pair $2q$ blocks in $q$ successive merges. Their choice factors multiply to $m!/2^q$, because the remaining block count is zero or one. Apply induction to the $q$ new blocks of size $2a$. An extra unused block can only increase available choices. If $r=1$, join the leftover block to the result. The last factor is at least one.

The numerical inequality closing the induction is
$$
 m!\,2^q\,16^q\ \le\ (q!)^2 16^m .
$$
Indeed $\binom mq\le 2^m$ and $(q+r)!\le 2^q q!$ since $q+1\le2^q$. Their product gives the inequality by $m=2q+r$.

For $n=2q+r$ singletons the same construction begins with weight one, since pairs of leaves are indistinguishable. The subsequent $q$ blocks have weight at least $(q!)^2/16^q$, which by the numerical inequality is at least $n!/16^n$. Lean constructs the legal schedules by concatenation and lifts them to ranked trees. Thus the logarithm of maximal ambiguity differs from $\log n!$ by at most a linear term. The exponential constant and the unrestricted exact maximum remain open here.

## Sparse reconstruction with a shared sample

Let $d$ be a finite ultrametric with natural-number distances. Suppose that whenever $d(x,y)=d(z,w)=i>0$, we have $d(x,z)\le i$. This is the single-branching-ball hypothesis. Write
$$
 C_i=\{x:\exists y,\ d(x,y)=i\},\qquad
 P_i=\#\{(x,y):d(x,y)=i\}.
$$
For a pair of positive levels write $j\sim i$ if $C_j\cap C_i\ne\varnothing$. This is exactly the support condition on shared triples. If $x\in C_i$, then $C_i$ is the entire closed $i$-ball around $x$. One inclusion uses the hypothesis. Conversely, for $d(x,y)\le i$, either $x$ witnesses membership of $y$ or any point at distance $i$ from $x$ does, by the ultrametric inequality. Thus $C_j\subseteq C_i$ when $0<j\le i$ and $j\sim i$.

The size $m_i=|C_i|$ follows from
$$
 m_i^2=m_i+\sum_{\substack{0<j\le i\\j\sim i}}P_j .
$$
Count ordered pairs in the ball, separating the diagonal. At each smaller positive distance all endpoints belong to the ball or none do. The diagonal support $i\sim i$ is known from $P_i>0$, which also resolves the zero-versus-one ambiguity of $m(m-1)$.

Every point $x$ has a smallest positive attained distance $p(x)$ when there are at least two points. The point belongs to $C_i$ precisely if $p(x)=i$, or $p(x)<i$ and $p(x)\sim i$. If $A_i$ counts points with $p(x)=i$, it follows that
$$
 m_i=A_i+\sum_{\substack{0<j<i\\j\sim i}}A_j.
$$
This triangular recursion recovers every $A_i$. Match the points of two spaces bijectively within corresponding fibers of $p$. All memberships in all $C_i$ are preserved. Distinct points have distance equal to the smallest positive $i$ at which they belong to the same $C_i$, so this matching is an isometry.

Lean also proves equivalence with the full shared-triple histogram. Its $(i,j)$ entry sums over $x$ the product of the two sphere sizes around $x$. Its zero column gives $P_i$. Positivity gives exactly $i\sim j$. Conversely isometries preserve the histogram. The proof uses counts, which are equivalent to probabilities at fixed population size.

The hypothesis on positive heights matters. Take eight leaves in two groups of four, with cross-group distance three and usual within-group distance two. Give two disjoint pairs distance one. Putting both pairs in one group or placing one in each yields the same multiset of sphere-size rows, hence identical shared-triple counts. Isometries must preserve the two groups up to interchange, so the distributions of close pairs among groups distinguish these spaces. This boundary example is illustrated by the Python script.

## Verification, experiments and sources

The [independent enumeration](../scripts/check.py) constructs chronological identifiers, forgets the recorded sizes, builds a distance matrix from the identifiers and directly counts ordered pairs and triples. It checks the product formula, the extremal bound and all ties, and injectivity of the sparse observations.

| Leaves | Histories | Marginal laws | Largest fiber |
|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 |
| 3 | 1 | 1 | 1 |
| 4 | 2 | 2 | 1 |
| 5 | 5 | 4 | 2 |
| 6 | 16 | 11 | 3 |
| 7 | 61 | 33 | 6 |
| 8 | 272 | 116 | 12 |
| 9 | 1,385 | 435 | 24 |

A second enumeration allows every branching degree from two upward. With two through eight leaves it finds $1,2,5,15,54,228,1108$ histories respectively, with no sparse-observation collisions. In contrast, the repeated-height example has equal full shared-triple counts.

No enumeration is an input to Lean. `collision_five` verifies the ambiguous schedule $(1,1),(1,1),(1,2),(2,3)$. The two possible rank choices attach the remaining leaf to one or the other of two earlier cherries. `pair_insufficient` checks the nine-leaf example by finite arithmetic after reducing the tuple counts. Stock subtractions have explicit availability conditions. All factorial estimates use multiplication in natural numbers.

The motivating work is [Max Grieshammer, *Family size decomposition of genealogical trees* (2019), Definition 2.1 and Theorems 3.11 and 3.17](https://arxiv.org/pdf/1903.02782#page=16). Its reconstruction statements use additional identifiability conditions. Uniform finite masses permit repeated family sizes. An additional search under the term $f$-sequence identified the prior count in [Raazesh Sainudiin, Tanja Stadler and Amandine Véber, *Finding the best resolution for the Kingman–Tajima coalescent: theory and applications*, J. Math. Biol. 70 (2015), 1207–1247](https://doi.org/10.1007/s00285-014-0796-5). See [the author manuscript, p. 19, Proposition 13, equation (3.34), and Table 2](https://www.researchgate.net/publication/262307450_Finding_the_best_resolution_for_the_Kingman-Tajima_coalescent_theory_and_applications). The count and the five-leaf collision are prior results. The direct proof from internal records here supports the order optimization and factorial bounds.

Priority for the extremal and observation results remains unverified. These AI-generated research notes have not been peer reviewed. The [theorem map](../README.md) and [Lean audit](../lean/Audit.lean) specify the scope of the checked claims.
