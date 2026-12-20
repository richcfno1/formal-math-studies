# Counting self-complementary tournament score sequences

> Technical note for the Lean formalization. The main statement is [`Score.literal`](../lean/Literal.lean). This study has not undergone journal peer review.

**Result.** We prove both asymptotic estimates conjectured by Stockmeyer for self-complementary score sequences of tournaments. With or without strong connectivity, their number is of order $2^n/n^{3/4}$. The proof combines a factorization at the first minimum of an area process with a bijection that moves a marked excursion. The former gives bounds on a fourth convolution, the latter converts bounds for partial sums to bounds at each index. The proof in Lean 4 includes the equivalence between score inequalities and tournament realizations.

## 1   What is counted

A tournament chooses one winner in each unordered pair of distinct vertices. Direct the edge from the winner to the loser. A score sequence is the nondecreasing list of numbers of wins. In the terminology of [1, Definition 5], a list $s_1,\ldots,s_n$ is self-complementary if

$$s_i+s_{n+1-i}=n-1\qquad (1\leq i\leq\lfloor n/2\rfloor).$$

Write $S(n)$ for the number of distinct such score sequences and $S_*(n)$ for the number realized by strongly connected tournaments. We count a list once regardless of how many tournaments realize it. Self-complementarity is imposed on scores and does not require an isomorphism of tournaments.

**Theorem 1.** For either $f=S$ or $f=S_*$ and every integer $n\geq4$,

$$\frac{1}{128}\,\frac{2^n}{n^{3/4}}\ \leq\ f(n)\ \leq\ 128\,\frac{2^n}{n^{3/4}}.\qquad (1)$$

This proves the joint conjecture at the end of [1, Section 6]. The constants are convenient common bounds. The theorem leaves open both a limiting constant and the limiting proportion of strong sequences.

## 2   From tournaments to half-lists

We first justify the criteria of [1, Propositions 1 and 7]. A sorted list of nonnegative integers is realizable precisely when

$$\sum_{i=1}^j s_i\geq\binom{j}{2}\quad(1\leq j<n),\qquad \sum_{i=1}^n s_i=\binom{n}{2}.\qquad (2)$$

It is strong precisely when the proper prefix inequalities are strict. Indeed the sum on any vertex subset counts all internal games and the games won against the outside. The first $j$ entries minimize this sum among subsets of size $j$. A tournament is strong exactly when every proper nonempty subset has an outgoing edge. Otherwise one can take the set reachable from a vertex that cannot reach the entire tournament.

For sufficiency, make $s_i$ slots at vertex $i$. Match each game to one slot at either endpoint. For any family of games with endpoint union $U$, the number of games is at most $\binom{|U|}{2}$, at most the number of available slots in $U$ by (2). Hall’s theorem gives an injection and equality of the totals forces a bijection. The matched endpoint wins.

Let $m=\lfloor n/2\rfloor$. Define $A_m$ to count nondecreasing lists $u$ of length $m$ with values in $[0,m]$ satisfying the weak prefix inequalities through $j=m$. Set $A_0=1$. We claim

$$A_{m-2}\leq S_*(n)\leq S(n)\leq A_m\qquad (n\geq4).\qquad (3)$$

The first half determines the tail by complementation and the middle, when present, by the total. Its largest entry is at most $m$. Conversely, for $q=m-2$ replace a list counted by $A_q$ by

$$(u_1+1,\ldots,u_q+1,q+1,q+1).$$

This half has strictly positive prefix slack. The last two steps add 1 and 0 to the slack. Insert a middle $m$ if needed and append the reversed complements of the half. The list stays sorted. The slack at $n-j$ equals that at $j$ by symmetry, and the original $u$ is recoverable. This proves (3).

## 3   A bridge and its area

Use letters $X,Y$ of height change $+1,-1$. A bridge has final height zero. There are $B_m=\binom{2m}{m}$ bridges of length $2m$. At each $Y$ record the number of earlier $X$ letters. The resulting list is nondecreasing in $[0,m]$. Conversely insert just enough $X$ letters to realize each successive record, then append the unused $X$ letters. These operations are inverse.

For a word $w$, let $h(w)$ be its final height, $d(w)$ the number of $Y$ letters, and $a(w)$ the sum of the heights immediately before its $Y$ letters. Then

$$a(uv)=a(u)+a(v)+h(u)d(v).\qquad (4)$$

For a prefix containing $j$ down-steps the area equals the slack

$$u_1+\cdots+u_j-\binom{j}{2}.$$

Call a bridge good if all its prefixes ending at height zero have nonnegative area. This suffices for every prefix. Between successive returns to zero the heights stay on one side of zero and the area is monotone. In particular $A_m$ counts exactly the good bridges.

**Example.** Take $w=XXYYYX$. Its records are $(2,2,2)$ and the successive slacks are $2,3,3$. At the first return, after four steps, the area is 3. The last two letters contribute zero. This illustrates why the height is sampled just before each down-step.

This convention has a small asymmetry. Write $\bar w$ for the result of exchanging the two letters and $w^R$ for reversal. If $w$ is a bridge of length $2m$, then

$$a(w)+a(\bar w)=m,\qquad a(w)+a(w^R)=m.\qquad (5)$$

In the first identity the two areas sum to the negative sum of height times height increment, which telescopes using squared heights. In the second, opposite readings of a down-step contribute 1 in total.

## 4   Factorization at an extremal return

Call a bridge low if every nonempty suffix that is a bridge has strictly negative area. Let $L_m$ count these bridges, including the empty bridge at $m=0$. For sequences on the nonnegative integers use ordinary convolution

$$(p*q)_m=\sum_{i=0}^m p_i q_{m-i}.$$

**Lemma 2.** We have $L*A=B$ and $L_m\leq A_m\leq L_{m+2}$.

**Proof.** Among all returns, including time zero, take the first one at which the area is minimal. The segment before the cut is low by strict comparison with every earlier return. The remainder is good by comparison with every later return. Conversely these two properties identify the cut uniquely, since (4) is additive at a return. This proves the factorization.

Reversal sends a low bridge to a good one by (5). For the other injection, start with a good bridge $w$ and form $v=XXwYY$. We assert that each nonempty balanced prefix $p$ of $v$ satisfies $a(p)>d(p)$.

A return inside the original word gives $p=XXu$ where $h(u)=-2$. Here $a(p)=a(u)+2d(u)\geq2d(u)>d(u)$. In the two final down-steps only the last is a return. At this return

$$a(v)=a(w)+2m+3>m+2.$$

Consequently $v^R$ is low. Both operations are injective, proving the lemma.

By nonnegativity and a shift of two indices in the low factor, we obtain

$$ B_m\leq(A*A)_m\leq B_{m+2}.\qquad (6)$$

The use of the earliest minimum matters. Choosing any minimum would overcount bridges with tied minima.

## 5   Marking a step and moving its excursion

An excursion is a nonempty bridge without an interior return. Let $K_m$ count bridges of length $2m$ with a marked step in their first excursion, and let $K_m^+$ count the same objects with total area nonnegative. Both counts vanish at zero.

**Lemma 3.** For every $m\geq0$,

$$(B*K)_m=2mB_m,\qquad (A*K^+)_m=2mA_m.\qquad (7)$$

**Proof.** Mark any step of a good bridge. Split it as $xey$, where $e$ is the excursion containing the mark and $x,y$ are bridges. Split $y=uv$ at its first minimum as in Lemma 2. Thus $u$ is low and $v$ is good. Send

$$x\,e\,u\,v\ \longmapsto\ (v,\ e\,u\,x),$$

carrying the same mark inside $e$. The second component has nonnegative area, equal by additivity to that of the original prefix $xeu$.

Conversely, start with a good $v$ and a marked bridge of nonnegative area whose first excursion $e$ contains the mark. Remove $e$ and factor the remainder $ux$ at its first minimum. Here $u$ is low and $x$ is good. Reassemble $xeuv$. All returns in $x$ satisfy the required inequality. After $x$ and through the end of $u$, every return has area at least $a(xeu)$, since $e$ has no interior return and the remaining suffix of $u$ is low in the sense needed for this comparison. Finally $v$ is good. Both cuts are unique, so these maps are inverse.

For unrestricted bridges use the same map with $u$ empty, allowing arbitrary $x$ and $v$. The inverse removes the first excursion and takes the entire remaining bridge as $x$. This gives the first equality.

The mark is attached to a particular step. A cyclic symmetry therefore requires no multiplicity correction.

## 6   A pointwise estimate

**Lemma 4.** For $m\geq1$ we have $K_m=4^m$ and $K_m/2\leq K_m^+\leq K_m$.

**Proof.** The first identity in (7) determines $K$ recursively since $B_0=1$. The central binomial recurrence gives

$$\sum_{i<m} B_i 4^{m-i}=2mB_m.$$

Indeed the next sum is four times the current sum plus $4B_m$, and $(m+1)B_{m+1}=2(2m+1)B_m$. This proves the formula for $K$. Exchanging the two letters preserves return times and the position of the mark. By (5) any negative-area bridge is sent to a positive-area one, proving the comparison.

Put $x_m=A_m/4^m$ and $M_m=\sum_{i<m}x_i$. The second identity in (7) and Lemma 4 give

$$M_m\leq 4m x_m,\qquad m x_m\leq M_m.\qquad (8)$$

The upper inequality allows slack by a factor of two. These estimates pass from partial sums to individual coefficients without a monotonicity assumption.

**A finite check.** The table was computed directly from bridges. For example at $m=3$ the positive-side convolution gives $46+2\cdot12+5\cdot4=90=6A_3$.

| $m$ | $A_m$ | $L_m$ | $K_m^+$ |
| --- | --- | --- | --- |
| 0 | 1 | 1 | 0 |
| 1 | 2 | 0 | 4 |
| 2 | 5 | 1 | 12 |
| 3 | 15 | 3 | 46 |
| 4 | 48 | 11 | 172 |
| 5 | 161 | 39 | 664 |

## 7   Why the exponent is three quarters

The central convolution $(B*B)_m=4^m$ follows for instance by squaring the generating series $(1-4z)^{-1/2}$. For a finite proof set $D_m=(B*B)_m$ and $J_m=\sum_{i=0}^m i B_i B_{m-i}$. Symmetry gives $2J_m=mD_m$ and the central recurrence gives $J_{m+1}=4J_m+2D_m$. Thus $D_{m+1}=4D_m$.

Convolving the two sides of (6) with themselves gives

$$4^m\leq (A*A*A*A)_m\leq4^{m+4}.$$

For the upper bound both indices shift by two and the omitted terms are nonnegative. Divide by $4^m$. In $M_m^4$ all quadruples of nonnegative indices with sum less than $m$ occur. Every quadruple that occurs has sum less than $4m$. Hence

$$m\leq M_m^4\leq 1024m.$$

For $m>0$, (8) now yields

$$\frac{4^{4m}}{256}\leq m^3 A_m^4\leq 1024\cdot4^{4m}.\qquad (9)$$

Finally set $m=\lfloor n/2\rfloor$ and $q=m-2$. For the upper bound in (3) use $n\leq3m$ and $4^m\leq2^n$. For the lower bound use $2^n\leq32\cdot4^q$ and $q\leq n$. For $q=0$ use $A_0=1$ directly. In both directions the fourth-power loss is at most $2^{28}=128^4$. Taking fourth roots proves (1).

The exponent arises from the fourfold convolution together with the factor $m$ supplied by the mark. No limiting distribution of the integrated walk is needed.

## 8   Formal verification

The Lean statement `Score.literal` uses actual tournament realizations. A game is a two-element subset of the vertex set. A tournament assigns a member of that subset as its winner. A directed path is a reflexive transitive chain of wins. The parameter distinguishing the counts adds a path between each ordered pair in the strong case.

`Score.scores_iff` proves (2) with the cut criterion. `Score.cuts_iff_paths` passes from cuts to paths. `Score.literal_eq` identifies the resulting counts with those used in `Score.stockmeyer`. The explicit inequalities in fourth powers are recorded in `Score.explicit`.

The lists of Section 2 and the bridge language have equal cardinalities by `Score.half_count`. The first-minimum decomposition is `Score.factor`. The two uses of (7) are instances of `Score.pointing`. Both bijections are realized by mapping a common collection of marked pieces to the two sides.

The verification includes all indices in the theorem.

A separate program, [`check.py`](../scripts/check.py), enumerates all labeled tournaments through order 6, all candidate self-complementary half-lists through order 19 and all bridges through semilength 9. The direct computations agree, including the two different answers 6 and 3 for $n=6$.

## 9   Relation to earlier work

Stockmeyer [1] gave methods for enumerating both classes and reported numerical evidence for their common order of growth. The estimates here concern precisely the final joint conjecture of that paper. A statement about all score sequences would count a different family.

An exponent of three quarters also occurs in work on degree sequences of undirected graphs. Balister and coauthors [2] analyze persistence of an integrated lazy random walk bridge. The bridge used here has steps of size one and the functional in (4) samples the height before down-steps. The proof accounts explicitly for the change of area under reversal and letter exchange.

The factorization and marked decomposition provide finite identities before any estimates are made. They explain how to handle ties in the minimum and how to transfer the resulting bounds to both parities of $n$. The comparison (3) loses two entries only, so it does not distinguish the limiting constants of the two classes.

**Literature and scope.** The sequences can also be compared with the entries in [3] and [4]. A search by title, author, sequence identifiers and the two class names did not locate a prior resolution of the joint conjecture. That search cannot establish priority.

### References

[1] P. K. Stockmeyer. [Counting various classes of tournament score sequences](https://cs.uwaterloo.ca/journals/JIS/VOL26/Stockmeyer/stock14.pdf#page=8). Journal of Integer Sequences 26 (2023), Article 23.5.2.

[2] P. Balister, S. Donderwinkel, C. Groenland, T. Johnston and A. Scott. [Counting graphic sequences via integrated random walks](https://arxiv.org/abs/2301.07022). See Proposition 1.2.

[3] OEIS. [A345470, self-complementary score sequences](https://oeis.org/A345470).

[4] OEIS. [A351869, strong self-complementary score sequences](https://oeis.org/A351869).
