# Word identities in three modular Weyl quotients

## 1. The question

Let $K$ be any field of characteristic $p>0$. The Weyl algebra has generators $U,D$ and defining relation $DU=UD+1$. [Grinberg, Roby, Wagner and Yin, *Monomial identities in the Weyl algebra*, arXiv:2405.20492v4, §10.2, Question 10.5, pp. 62–63](https://arxiv.org/pdf/2405.20492v4#page=63) ask for a combinatorial criterion for equality of monomials in each of three quotients. The added relations are $U^p=0$, $D^p=0$, or both. A monomial here is a word with coefficient one. It can become the zero element.

The authors already describe faithful modules on [p. 62](https://arxiv.org/pdf/2405.20492v4#page=62). Those observations suggest evaluating on polynomial monomials. We give a test on $p$ starting positions, prove it directly from the relations and study the number of observations actually needed. In particular, a long enough net ascent makes *every* proposed set of zero columns feasible on the available positions. This produces matching lower bounds for sampling. The double quotient behaves differently. Its surviving inputs always form an interval, and there is an exact length spectrum for every pair of input and output intervals.

Write $W_{A,B}$ for the presentation with added relations $U^A=0$ when $A>0$ and $D^B=0$ when $B>0$. A zero subscript omits that relation. We treat $W_{N,p}$ and $W_{p,N}$ for **every** nonnegative multiple $N$ of $p$. The three cases in the question have $N=0$ or $N=p$.

## 2. The walk test

Read a monomial **from right to left**, in order of action. Lean lists have this order, so the list $[U,D]$ denotes the product $DU$. For each $i=0,\ldots,p-1$ initialize the height $j=i$ and weight $b=1$. All weight calculations may be made modulo $p$.

* The letter $U$ raises $j$ by one. With a positive wall $N$, reaching $N$ kills the walk.
* The letter $D$ multiplies $b$ by the current $j$ and lowers $j$ by one. A zero residue kills the walk.

Return the symbol zero for any killed walk. Otherwise return $(j,b)$. The final height is an **integer**, even when weights are residues. This observation at one input will be called a column. In the [Lean scan](../lean/Scan.lean) the height is kept nonnegative by saturating subtraction, and the machine keeps scanning even after a zero weight. These choices have no effect on the reported column. Reaching zero by a downward step from one is allowed. A downward step *from* zero kills the walk.

**Equality theorem.** In $W_{N,p}$ two words are equal exactly when they agree at every one of the $p$ inputs. In $W_{p,N}$ use the same criterion after reversing each word and interchanging $D$ and $U$. The proof appears in [`word_tests` and `dual_tests`](../lean/Presented.lean), with the three requested cases collected in [`classify`](../lean/Main.lean). The operation count is linear in the total word length for fixed $p$, counting each single step as one operation.

**Example from the question.** The two products

$$
U^{p-1} D U D^{p-1},\qquad U^{p-1}D^{p-1}
$$

differ by $U^p D^p$. They coincide in all three quotients. For instance in $W_{0,p}$ all inputs except $p-1$ die during the first $p-1$ downward steps. The surviving input reaches zero, and the extra up-down excursion there contributes a factor of one. In the original Weyl algebra the difference is nonzero. To see this, represent $U$ by the ordinary upward shift and $D$ by differentiation plus the identity. Then $D$ fixes the constant 1 and $U^pD^p$ sends it to degree $p$. See [`motivating_pair`](../lean/Main.lean).

### Why the test is necessary

For $W_{N,p}$ use the vector space of all sequences over $K$, with a vector $e_i$ supported at each position $i$. These vectors need only span the finitely supported subspace. Let

$$
(Df)_j=(j+1) f_{j+1},\qquad
(Uf)_0=0,\qquad
(Uf)_{j+1}=\begin{cases}
0&N\mid j+1,\\
f_j&\text{otherwise}.
\end{cases}
$$

A zero $N$ divides no positive integer. At every cut of the shift, the missing coefficient in the commutation formula is zero in $K$ because $p\mid N$. Thus $DU-UD=1$. A product of $p$ consecutive integers vanishes in $K$, giving $D^p=0$. For $N>0$ the upward shift stops within each block of $N$ positions, giving $U^N=0$.

Acting on $e_i$ returns zero or the reported scalar times $e_j$. Distinct surviving heights give distinct vectors. Two natural integers yield equal scalars in $K$ precisely when congruent modulo $p$. This proves [`necessary`](../lean/Shift.lean).

### Why $p$ inputs suffice

In any associative unital $K$-algebra with the stated relations, put $c_i=U^i D^{p-1}$. Then

$$
D c_0=0,\qquad D c_i=i c_{i-1}\ (i>0),\qquad Uc_i=c_{i+1}.
$$

The last expression is zero when a positive wall is hit. Agreement of two words on all tested inputs therefore means their difference $z$ satisfies $z U^i D^{p-1}=0$ for all $0\le i<p$.

Suppose more generally that $z U^i D^k=0$ for $0\le i\le k$ and $0<k<p$. For $i<k$, multiply on the right by $U$ and commute it to obtain

$$
0=zU^{i+1}D^k+k z U^i D^{k-1}.
$$

The first term is zero by hypothesis, and $k$ is invertible in $K$. Descending to $k=0$ gives $z=0$. This is [`separate_columns`](../lean/Universal.lean). It works without a dimension assumption.

The proof for $W_{p,N}$ uses the opposite ring. Swapping $U,D$ there preserves $DU-UD=1$ and interchanges the power relations. Passage to the opposite ring reverses products. Thus reversing and exchanging letters needs no sign correction. [`swap_same`](../lean/Scan.lean) carries out the argument.

The equality criterion is formalized for the actual quotient of a free algebra. [`Relations` and `QuotientW`](../lean/Presented.lean) use Mathlib's `RingQuot` on the free associative algebra on two generators. [`transfer` and `presented`](../lean/Presented.lean) prove equivalence between equality there and equality for every pair with the prescribed relations.

### Each test matters

For a selected input $i<p$ the product $D^{p-1}U^{p-1-i}$ has exactly one surviving tested column, at $i$. The upward run takes it to $p-1$, and all downward factors are nonzero. Every other tested input either reaches a wall or has the wrong residue for the final $p-1$ downward steps. Compare this word of length $2(p-1)-i$ with $D^p$. They disagree only at $i$. Thus none of the $p$ tests can be dropped for arbitrary words. See [`indispensable`](../lean/Witness.lean). Section 5 sharpens the count when displacement and length are known.

## 3. Exact lengths in the double quotient

Draw the unconstrained walk in $\mathbb Z$ from zero, with steps $+1$ for $U$ and $-1$ for $D$. Let $-l,h,s$ be its minimum, maximum and endpoint, including the initial zero. In $W_{p,p}$ a walk started at $i$ survives exactly when

$$
l\le i\le p-1-h.
$$

Indeed, leaving the bottom kills the derivative factor, and leaving the top hits the wall. On this interval the output position is $i+s$. In particular the word vanishes if and only if $l+h\ge p$. The nonzero algebra element remembers all three parameters, even if it admits several word representations. See [`corridor` and `visible`](../lean/Corridor.lean) and [`active_image`](../lean/Witness.lean).

**Length spectrum.** A nonzero word with these parameters exists at length $n$ exactly under the following conditions.

1. $l,h\ge0$, $-l\le s\le h$ and $l+h<p$.
2. $n\ge2(l+h)-|s|$ and $n\equiv s\pmod 2$.
3. If $l+h=0$, then $n=0$.

To visit both extreme positions one must travel from zero to one extreme, then to the other and finally to $s$. The two orders cost at least $2(l+h)-s$ and $2(l+h)+s$, respectively. Each bound is attained by following the three monotone segments. The parity condition follows from the counts of up and down steps. If the interval has positive width, insert arbitrary two-step returns at the start without leaving it. If the interval is a single point only the empty word is possible. Lean proves the lower estimate by induction on the first letter in [`cost_bound`](../lean/Lengths.lean) and the full result in [`supported_lengths`](../lean/Main.lean).

For example a single surviving input $i$ with output position $j$ forces $l=i$, $h=p-1-i$ and $s=j-i$. Its shortest possible word has length $2(p-1)-|j-i|$. Here only the support and shift are prescribed. Fixing the output scalar as well may change the answer.

## 4. One wall and a finite observation window

Now take $W_{N,p}$. For the rest of the discussion let the displacement $s$ be nonnegative. First ignore the upper wall. Every live path has final position $i+s$, by [`live_target`](../lean/Corridor.lean). A surviving path can never cross a multiple of $p$ downwards. If it ever reaches the positive multiple $N$, it must finish at or above $N$. Consequently the wall effect is exactly a final truncation. The only possible live inputs lie in

$$
J=\{i:0\le i<p,\ N=0\text{ or }i+s<N\}.
$$

For $i\in J$ the column agrees with the no-wall calculation. Outside $J$ every tested column vanishes. The size is $p$ for $N=0$ and $\min(p,\max(N-s,0))$ otherwise. [`barrier`, `trim` and `window_test`](../lean/Barriers.lean) prove these claims, including the empty window.

For each downward letter let $b$ be the integer height immediately before it in the walk from zero. Define

$$
F_w(X)=\prod_{\text{down steps of }w}(X+b)\in K[X].
$$

At input $i$ the gain without the upper wall equals $F_w(i)$ in $K$. If the nonnegative scan would go below zero, its first forbidden downward step already gives a zero factor in the unrestricted product. [`amplitude_eval`](../lean/Interpolate.lean) treats this explicitly.

With $k$ downward letters the polynomial is monic of degree $k$. Two such polynomials agreeing at $k$ distinct elements of $K$ coincide, because their difference has degree less than $k$ unless zero. The inputs in $J$ are pairwise distinct modulo $p$. Hence at fixed $s,k$, testing **any** $\min(k,|J|)$ inputs of $J$ suffices. This includes $k=0$. For $k\ge |J|$ the result follows directly by testing the full window.

## 5. Sharp sampling and shortest zero patterns

For $s\ge p-1$, the preceding upper bound on sample size is sharp. The proof goes through a separate extremal problem.

**Prescribing silent columns.** Let $E\subseteq J$ be the set of inputs to silence within the observation window. For displacement $s\ge p-1$ every such set can be realized exactly. Its shortest length is

$$
s+2|E|.
$$

All shortest realizations have the same image in $W_{N,p}$.

For the lower bound, each down step contributes one root residue, and a zero gain requires at least one such root. Thus at least $|E|$ steps must be downward. Since length is displacement plus twice the number of down steps, this gives the bound. Lean counts killed residues by tracking the input shifts of the two letters, in [`hits_residue` and `excluded_card`](../lean/LossCount.lean).

For existence, walk upwards from zero to $s$, visiting each position $0,\ldots,p-1$. At each visited height $j$ in this range insert a down step and an immediate up step if the residue $-j\bmod p$ belongs to $E$. The resulting path has the same endpoint and kills just the desired residues in the no-wall scan. The window theorem guarantees the same behavior on $J$ after imposing the wall. A turn at zero may kill a scan starting at zero. This occurs exactly when the input zero was to be silenced. See [`pattern_data`](../lean/Masks.lean) and [`least_falls`](../lean/Sampling.lean). The latter statement uses the no-wall gains **within** $J$, equivalent by [`trim`](../lean/Barriers.lean) to the actual gains there.

For uniqueness of the shortest image, both words have $|E|$ down steps and agree on the $|E|$ prescribed zeros. Interpolation gives the same gain polynomial, necessarily $\prod_{i\in E}(X-i)$. The common shift then fixes all nonzero columns. [`shortest_unique`](../lean/Sampling.lean) proves the stronger statement that prescribing those zeros and the indicated length already forces equality. It does not require that any further columns have been tested.

**Exact test count.** Fix $s\ge p-1$ and $k\ge0$. Among words with displacement $s$ and $k$ downward steps, a subset $T\subseteq J$ suffices for comparison if and only if

$$
|T|\ge\min(k,|J|).
$$

It remains to prove necessity. For $|T|<\min(k,|J|)$ pick $i\in J\setminus T$. Construct two words silencing $T$ and $T\cup\{i\}$, respectively. Each has at most $k$ downward steps. Pad them to exactly $k$ downward steps using two-letter loops at the start. If $i=0$, step up then down. Otherwise step down then up. In the calculation without the wall the chosen loop survives at $i$ with unchanged position, and the new prefix cannot revive any previously silent input. The two resulting words therefore agree on all of $T$ but disagree at $i$. The window argument again transfers the conclusion to the quotient. This proves [`sample_iff`](../lean/Sampling.lean).

The theorem concerns sampling individual columns. It imposes no claim about arbitrary linear measurements. Nor does it say the sufficient count is necessary at smaller shifts. At $s=0$ in the double quotient, for example, the interval restriction from Section 3 immediately excludes most possible sets of silent inputs.

### A small calculation

Take $p=5$, $N=10$, $s=7$. The window is $J=\{0,1,2\}$. To silence exactly $\{0,2\}$, insert down-up loops at heights zero and three on the upward walk to seven. The resulting length is eleven. The polynomial is $X(X+3)$, so the only surviving tested column is the input one, with coefficient four at height eight. For these values of $s$ and $k=2$, any two of the three inputs suffice to compare arbitrary words. No single input suffices.

## 6. Checks and boundaries

The [independent script](../scripts/check.py) expands words by commuting $D$ past powers of $U$. In ordinary product notation it uses

$$
D U^i D^j=U^iD^{j+1}+iU^{i-1}D^j,
$$

omitting the second term at zero. It keeps a dictionary of coefficients of $U^iD^j$ and drops terms at the prescribed powers. The powers at positive multiples of $p$ commute with both generators, so these terms stay in the relation ideal. The script compares the partition into equal coefficient dictionaries with the partition into equal scan outputs. It checks every word of length at most nine for $p=2,3,5,7$ and $N=0,p,2p$, including the empty word. For the double quotient it also checks the first length seen for each surviving interval and shift against the exact formula.

The second computation checks 1,869 prescribed sets and 7,744 pairs of sampling witnesses, allowing $N=3p$ as well. These finite checks supply no inputs to Lean. The main theorems apply for all prime characteristics and unbounded finite word lengths.

The source's Question 10.4 asks about generating identities in the original positive-characteristic Weyl algebra by local moves. It remains outside this study. The equality criterion here is a walk test in the specified quotients. The original algebra appears in the proof of separation for the example from Question 10.5. No claim to publication priority is made.
