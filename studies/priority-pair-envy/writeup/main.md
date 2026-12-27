# Testing a pair of priorities

## Target and interpretation

There are $N-1$ outsiders in a fixed relative order, with $N\ge1$. Choose $0\le i\le j<N$. Insert one of the two named agents after $i$ outsiders and the other after $j$ outsiders. In the resulting queue their zero-based positions are $i,j+1$. In particular $i=j$ means they are consecutive. The masses of these outcomes in orientations $AB$ and $BA$ are $\alpha_{ij},\beta_{ij}$. Write $M$ for their sum over all slots and both orientations.

Take $C,z\ge0$. We seek a guarantee for every stock of goods, everyone else's preferences, and every honest observer $A$ with utility $u$ in $[0,1]$. Let $B$ denote the other agent. The random quantities $u(A),u(B)$ both use $A$'s utility. The target is

$$
\sum_{\text{outcomes}} w\,[u(B)-C u(A)] \le z.
$$

The Lean predicate `Fair` uses the displayed **mass units**. For $M>0$ the per-draw allowance is $z/M$. Probability weights have $M=1$. We allow zero mass and $N=0$ in the algebra. Neither gives a probability model. Nonnegative unnormalized weights permit conditioning and taking mixtures without division.

In `Ranking` a positive natural score is acceptable and strictly identifies a good. A chooser takes the highest acceptable score still present, or nothing if none remain. The outside option has value zero. `Honest` means $A$ ranks every positive-valued good as acceptable and respects all strict utility inequalities. A fixed tie break among equal values is allowed. No optimizer is assumed for the other agents. They choose by their own fixed rankings. Stocks are finite subsets of an arbitrary type with decidable equality. The operator `walk` runs a contiguous segment of the outsider order. `stock` runs the outsiders alone, and `later` inserts one named agent and then resumes the outsider order.

## Complete list of linear inequalities

For integers $0\le k\le N$, $k<p\le N+1$, write $[P]$ for the truth indicator. Define

$$
T_C(k,p)=\sum_{0\le i\le j<N}
\left\{
\alpha_{ij}\big([i<k,\ j<p]-C[i<p]\big)
+\beta_{ij}\big([i<p]-C[j<k]\big)
\right\}.
$$

`fair_iff` states that the universal bound holds exactly when every $T_C(k,p)\le z$. The same list works for all weights. The formal list retains repeated rows, in particular those for $p=N$ and $p=N+1$ when $k<N$. It entails a finite optimization algorithm and expresses every fairness constraint as a half-space in the lottery weights.

### The deletion argument

If stock $S$ is contained in $T$, every item remaining after a pick from $S$ also remains after the same chooser picks from $T$. When $T$ loses a good to that pick, it was acceptable there. If present in $S$ it would also be chosen there. The number picked from $S$ cannot exceed the number picked from $T$. Hence, when at most one item is missing from $S$ relative to $T$, this remains so after either stock undergoes the same next choice. See `near_step` and `after_near`.

Consider first the indicator of positive utility. Along the outsider-only run let $D_i$ count remaining positive goods after $i$ outsiders. It is nonincreasing and loses at most one per step. Thus $D_i>0$ exactly for $i<p$ and $D_i>1$ exactly for $i<k$ on the required positions. The first cutoff is determined through the extra position $N$ and the second through $N-1$. This allows two positive goods to survive every relevant position. Either the positive set is empty or $k<p$. The extra outsider at index $N-1$ is used only to represent the cutoff.

In orientation $AB$, the observer's hit is exactly $[i<p]$. For the second agent to hit, a positive good must survive through $j$ in the baseline and two must have been available at $i$ before the observer took one. In orientation $BA$, the first hit is at most $[i<p]$. If $j<k$, the observer still hits even if one positive good was lost by insertion. These are precisely the terms of `entry_bound`, using nonnegative weights and $C\ge0$.

For a general utility, peel off its smallest strictly positive value on the initial stock times the positive-set indicator. The residual $\max(0,u-u_{\min})$ is still honest and loses at least one positive good. Repeat. Layer coefficients sum to at most one. Linearity of the two payoffs and $z\ge0$ complete the induction in `envelope`. This also accounts for identically zero utility.

### Simultaneously attaining a row

Use $k$ ordinary goods numbered $0$ through $k-1$ and a target numbered $k$. Give $A$ value one on all of them. Agent $A$ takes the least remaining number. Agent $B$ takes only the target. Every outsider takes the least remaining ordinary good, except the outsider with zero-based index $p-1$, who takes only the target. This exception is outside the real queue when $p\ge N$.

At baseline position $j$, ordinary numbers from $j$ up to $k-1$ survive and the target remains exactly when $j<p$. Inserting $B$ removes the target if still present and leaves ordinary numbers untouched. Inserting $A$ at $i$ leaves ordinary numbers starting at $j+1$ by the second insertion and leaves the target precisely when $i<k$ and $j<p$. The exceptional outsider takes no ordinary good, but by then they are exhausted because $k<p$. The identities `scripted_stock`, `scripted_A` and `scripted_B` prove these facts. Substitution gives equality in every entry, independently of the weights and $C$.

## What bilateral guarantees force

Reverse the names by interchanging the two weight arrays. At $C=1$ impose the same allowance $z$ in both orientations. Define

$$
b_r=\sum_{i<r}(\beta_{ij}-\alpha_{ij}),\qquad
d_r=\sum_{i<r\le j}(\alpha_{ij}+\beta_{ij}),
$$

where both sums range over valid slots. The first quantity is $T_1(0,r)$ for $r>0$ and changes sign under reversal. The second is the sum of the two tests at $(r,N+1)$. Consequently $|b_r|\le z$ and $d_r\le2z$. If the two arrays coincide, `symmetric_iff` proves the cut bounds alone suffice. Extending $p$ to $N+1$ can only increase a test because the two terms involving $[i<p]$ cancel.

When $z=0$ the cuts forbid every off-diagonal entry. Successive differences of zero biases then force an even split at each diagonal cell. Conversely such a lottery passes every test in both directions. This is `block_rigidity`. A fair coin on the two names without adjacency would be insufficient.

Each slot contributes to $j-i$ of the cuts $1,\ldots,N-1$. Summing yields

$$
\sum_{i\le j}(\alpha_{ij}+\beta_{ij})(j-i)\le2(N-1)z.
$$

`apart_sharp` takes masses one in both orientations of slot $(0,N-1)$. It passes with $z=1$ and achieves equality. Mixing with any exactly fair block after normalization gives equality at every per-draw allowance in $[0,1/2]$. Larger allowances are subject to the trivial upper bound of $N-1$ outsiders.

## Uniform weights and finite optimal parameters

Set $\alpha_{ij}=\beta_{ij}=1$, with $M=N(N+1)$. Truncate $p$ to $N$. The positive crossing count at $C=1$ is $k(p-k)$. The coefficient of $C-1$ counts the observer's hits in the two orientations. Counting columns as in `test_chart` gives

$$
T_C(k,p)=k(p-k)-\frac{C-1}{2}\big(p(2N-p+1)+k(k+1)\big).
$$

For $C\ge1$ the expression is convex in $p\in[k,N]$. At $p=k$ it is nonpositive. Interpolation leaves only

$$
F_C(k)=k(N-k)-\frac{C-1}{2}\big(N(N+1)+k(k+1)\big).
$$

Thus the least nonnegative per-draw allowance is

$$
\frac{\max(0,\max_{0\le k\le N} F_C(k))}{N(N+1)}.
$$

The best integer $k$ is any nearest integer to $(2N-C+1)/(2(C+1))$ clamped to $[0,N]$. The exact two inequalities in `peak_iff` handle ties and endpoints, and `peak_exists` supplies a maximizing point. At $C=1$, `additive_iff` gives $\lfloor N^2/4\rfloor$ before normalization. At $z=0$, rearrangement gives the best ratio

$$
1+\max_{0\le k\le N}\frac{2k(N-k)}{N(N+1)+k(k+1)}.
$$

For example, four agents give $N=3$, additive allowance $1/6$ and ratio $9/7$. These are separate endpoints of one tradeoff.

## Comparing arbitrary distributions of full orders

Consider $N+1$ agents. A fixed distribution on full orders is independent of preferences and reports. In `Orders` each outcome has a permutation sending ranks to agents. For a named ordered pair $a$ write $Q_a$ for the marginal weights of its two slots and orientations, which are given by `marginal`. Diagonal name pairs contribute zero. The weights for distinct agents have mass one by `marginal_size`. For each valid slot, summing the first orientation over all ordered pairs gives one, and the same holds for the second. `orders_balanced` proves this identity from the permutation law.

For each $k$, the witness with $p=N+1$ has identical real outsiders. Its payoffs depend only on the two slots and orientation, even when the law on outsider orders varies with these slots. Therefore its expected excess for pair $a$ is $T_C^{Q_a}(k,N+1)$. By `anonymous_sum` the sum over ordered pairs is $F_C(k)$. Any law whose worst per-draw allowance is $z$ must therefore have $F_C(k)\le N(N+1)z$ for every $k$. More sharply, `bad_ordered_pair` produces a distinct ordered pair and a witness violating any nonnegative allowance below the uniform frontier. When a constraint is tight, `equalizers` forces every distinct ordered pair under an optimal law to incur exactly the same witness excess.

The matching upper bound is formalized on the full permutation space. For fixed slots and orientation, `layout` sends positions 0 and 1 to the two chosen slots in the named order. Position $x+2$ goes to $x$, $x+1$ or $x+2$ according to how many insertions have already occurred. The statements `fronts` and `outsider_slot` verify both parts. Right multiplication by this permutation is a bijection. The resulting permutation lists the observer and the second agent first, then the outsiders in their actual order.

The functional `total` sums both responses against their slot indicators and full-order weights. Its normalization follows from `total_one`. For each slot separately, `condition` changes variables by the bijection above. The mass is constant for uniform permutations, so the resulting sum groups into equally weighted insertion problems for each normalized permutation. Applying the conditional bound in every group proves `fair_full`. This upper bound even permits a scene depending on the normalized order.

The predicate `ByName` restricts scenes to a fixed stock and named rankings. It reads outsider $x$ from position $x+2$ of the normalized order. Unused positions of the infinite ranking list are irrelevant. The identical-outsider script satisfies this predicate, and `anonymous_full` reduces its expected excess to the marginal expression. Thus `full_lower` applies the arbitrary-order obstruction to the same full-order objective. The theorem `full_minimax` transfers any affine guarantee at $C$ at least one to the uniform permutation law, and `full_iff` characterizes those guarantees exactly. Pair marginals alone need not describe the payoffs of nonidentical outsiders.

## Prior work and checks

[Connor et al., Section 3](https://arxiv.org/pdf/2607.03463#page=8) determine the tight universal RSD envy ratio. Conditioning on the outsider sequence, tracking two remaining values and the step-profile reduction have direct precedents there. [Feldman et al., Proposition D.2](https://arxiv.org/pdf/2304.03706) supply the earlier lower-bound construction. The finite uniform calculations are closely related to these arguments. The question here asks for an exact feasible region for arbitrary correlated slot weights, a common adversary for each test and consequences for bilateral robustness and tradeoffs. We make no claim of priority for the uniform ratio, the symmetrization idea, or the unrestricted multi-round problem.

The [independent Python checks](../scripts/check.py) simulate 12,474 oriented witness outcomes through $N=9$. They check 276,480 inequalities on four goods with four agents, fixing one strict order by relabeling and exhausting the remaining rankings and all binary prefixes. They also evaluate 12,995 uniform tests through $N=23$. These checks use no external packages. They have no role in the Lean proofs.
