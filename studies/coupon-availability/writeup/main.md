# When is a least-collected coupon always optimal?

## 1. A choice can reveal the distribution of future offers

Suppose there are three types $a,b,c$. With probability $1/2$ the menu contains all three, and otherwise it contains $b,c$. From an empty collection the first two coupons retained by any greedy rule have different types. At round three the rule that always defers $a$ in ties succeeds only if the last menu is full. A rule taking $a$ at its first opportunity succeeds unless all three menus omit it. Their probabilities of completing the collection are $1/2$ and $7/8$.

A shorter experiment finds the same asymmetry if we can preload the collection. Give the collector a copy of $c$. On a first full menu the collector can take $a$ or $b$. Choosing $a$ guarantees completion on the next draw. Choosing $b$ leaves only a $1/2$ chance. The difference is conditional on the first full menu. Rules differing there have an unconditional gap of $1/4$.

These observations suggest two questions. Do two-step experiments with preloaded stock suffice to compare *all* policies over *all* finite horizons? If we have to start empty, how long must we observe greedy tie rules? A third issue concerns stability. Small differences in the experiments could conceal large inequalities among individual menu probabilities. We want a direct bound on the loss from greedy play.

### Model and payoffs

Let $D$ have $d$ types. A finite outcome space $\Omega$ carries masses $p_a\ge 0$ summing to one. Outcome $a$ presents a nonempty menu $S_a\subseteq D$. Each round uses a fresh independent outcome with the same law. Several outcomes can have the same menu. A policy sees the ordered previous outcomes, the stock $x\in\mathbb N^D$, and the current outcome. It picks $i\in S_a$ and the stock becomes $x+e_i$. Policies are deterministic, and greediness means always minimizing $x_i$ within $S_a$. The minimum is required even at off-path inputs. A fixed choice of minimizer supplies a default rule.

Write

$$
c_k(x)=\sum_{i\in D}\min(x_i,k),\qquad c(x)=(c_k(x))_{k\ge 0}.
$$

The prize $U$ maps the final stock and the earlier coverage profiles to $[0,1]$. Increasing the final profile and the earlier profiles pointwise at corresponding dates can only increase the prize. In particular, equal profiles at all dates force equal rewards. The Lean types `Prize` and `Record` use newest-first histories and compare histories of equal length. Define $J_T(P,x,U)$ as the expected prize with initial stock $x$ and policy $P$. The recursion `play` takes a finite weighted sum at each step, with no further probabilistic assumptions hidden in a transition kernel.

The prize `target` asks for $c_k(x)\ge r$ at the final date. For $r=dk$, this means $k$ full collections by that date (`cap_full`), since a single deficient type forces strict inequality. More generally `deadlines` checks successive pairs $(k,r)$ against the final profile, the profile one round earlier, and so on. A pair $(0,0)$ skips a date. Too many pairs give failure. For example, over three rounds the list $[(2,4),(1,2)]$ asks for two distinct types by round two and four retained coupons counted with multiplicity at most two by round three. With empty initial stock the second requirement would be infeasible, so the small checks vary the initial stock.

The key universal property is

$$
J_T(P,x,U)\le J_T(G,x,U)
$$

for every finite $T$, every $x,U$, every policy $P$ and every greedy $G$. This is `Universal`. It simultaneously covers bounds on the distribution functions of completion times and joint milestone events. Infinite-horizon expectations are outside the Lean statement.

## 2. Exact and approximate two-round tests

Set $\mu(S)=\sum_{a:S_a=S}p_a$ and $H(B)=\Pr(S_a\cap B\ne\varnothing)$. Call $i,j$ **linked** if some positive-probability menu contains both. Write $\tau$ for their transposition. Define the discrepancy

$$
\Delta=\max_{i,j\ \mathrm{linked}}\ \max_{B\subseteq D}
     |H(B)-H(\tau B)|.
$$

Linked pairs may coincide, in which case the expression vanishes. `Tolerance` states the one-sided bounds $H(B)\le H(\tau B)+\varepsilon$. Applying them again at $\tau B$ gives the other direction.

Take any missing set $M$. Put one copy at each type outside $M$ and none at types inside it. Choose an outcome $a$ with $i,j\in S_a\cap M$. Compare two greedy priority rules. On outcome $a$ they favor $i$ and $j$ respectively whenever the favored type is a minimizer. Otherwise both use the default. Score one if two new types have been retained after two draws. The signed difference in success probabilities is

$$
p_a\big[H(M\setminus\{i\})-H(M\setminus\{j\})\big].
$$

Indeed a first old coupon makes success impossible, while a first new one leaves only the question of hitting the remaining missing set. The last tie choice cannot change that event (`last_round`, `two_round_identity`). Consequently all contributions away from $a$ cancel, even if $a$ happens again on the last draw.

`TwoRound` requires the signed difference to be at most $p_a\varepsilon$ for every ordered experiment. This convention works at zero probability. For $\varepsilon\ge0$ it is equivalent to $\Delta\le\varepsilon$ (`two_round_iff`). If exactly one of $i,j$ belongs to a set $B$, take $M$ to be $B$ plus the other label and choose a positive witness to linkage. The other sets are fixed by the swap. Scaling the test by $p_a$ is essential when the revealing tie is rare.

## 3. From hit probabilities to path rewards

### The expected maximum

For any score $f$ on the types define

$$
F(f)=\sum_a p_a\max_{i\in S_a} f(i).
$$

For $0\le f\le R$ we have $F(f)\le F(f\circ\tau)+R\varepsilon$ whenever the hit bounds hold for $\tau$. The proof uses only finite sums. If some score is positive, let $r$ be the least such value and let $A=\{i:f(i)>0\}$. Subtract $r$ on $A$ to form $g$. A menu maximum decreases by exactly $r$ on hitting $A$, and stays zero otherwise. Thus

$$
F(f)=F(g)+rH(A).
$$

The relabelled scores give the corresponding identity with $\tau A$. Induction on the size of the positive support bounds the residual difference by $(R-r)\varepsilon$. This proves `eval_flip_aux`. Indicator scores recover the hit comparisons themselves. This step preserves the test error independently of the number of types.

### One transfer and its descendants

Let $V_n(x,h)$ be the Bellman envelope `opt`, where $h$ records previous profiles. It equals $U(x,h)$ at $n=0$ and otherwise obeys

$$
V_{n+1}(x,h)=F\big(i\mapsto V_n(x+e_i,c(x)::h)\big).
$$

It lies between zero and one and bounds the play of every policy, even if the policy uses the full earlier outcome list (`opt_bounds` and `play_le_opt`).

The relation `Move` allows either a linked transposition of the stock or the following transfer for linked $i,j$.

$$
x=z+e_i,\qquad y=z+e_j,\qquad z_j<z_i.
$$

In either case $c(x)\le c(y)$. For a transfer this follows from $c_k(z+e_i)=c_k(z)+\mathbf 1_{z_i<k}$. When $z_j=z_i$, the two children differ by a transposition. This tie case is decisive in propagating a transfer. After adding the same coupon to both stocks, the base counts can become equal but cannot reverse their order. The resulting pair is again a move, possibly a transposition.

For a transposition one must instead add $\tau(i)$ on the left when adding $i$ on the right. The two resulting stocks are again transposes. Applying the expected-maximum bound to the left scores pays at most $\varepsilon$ for that change of index. These are the two cases of `move_step`. Induction on $n$ now gives `opt_move` for any move $x\to y$ and any ordered histories $h\le h'$.

$$
V_n(x,h)\le V_n(y,h')+n\varepsilon.
$$

On each positive-probability menu the maximizing choice and the greedy choice are linked. The latter has weakly smaller count, so the two successor stocks form a move. With $n+1$ rounds remaining the immediate choice therefore loses at most $n\varepsilon$ in continuation value. The inductive policy gap adds $\binom n2\varepsilon$. Summing gives `tested_regret`.

$$
J_T(P,x,U)-J_T(G,x,U)\le \binom T2\varepsilon.
$$

At zero error this proves sufficiency. Necessity follows by comparing the two priority policies, both greedy. Thus `universal_iff_two` holds without a reachability assumption.

## 4. Which laws pass, and how accurately can one recover symmetry?

### Contrasts and inversion

Fix distinct linked $i,j$. For $A,B\subseteq D\setminus\{i,j\}$ put

$$
d_{ij}(B)=\mu(B\cup\{i\})-\mu(B\cup\{j\}),\qquad
D_{ij}(A)=\sum_{B\subseteq A}d_{ij}(B).
$$

The event that the menu lies in $A$ has probability $1-H(A^c)$. Subtracting two such identities yields `contrast_eq`.

$$
D_{ij}(A)=H((A\cup\{j\})^c)-H((A\cup\{i\})^c).
$$

These are exactly the nontrivial hit comparisons, up to sign. Hence the uniform bounds $|D_{ij}(A)|\le\varepsilon$ are equivalent to the two-round tests (`controlled_iff`).

For a function on a Boolean cube whose subset sums have magnitude at most $\varepsilon$, the value at the top has magnitude at most $2^{|A|}\varepsilon$. Split off one coordinate. Subtracting the sums on the two faces bounds the new subset sums by $2\varepsilon$ and preserves the top value. Iteration proves `cube_bound`, a norm bound for Boolean Möbius inversion. It follows that

$$
|d_{ij}(B)|\le 2^{|B|}\varepsilon,\qquad
\sum_{B\subseteq R}|d_{ij}(B)|\le 3^{|R|}\varepsilon
$$

for every $R$ avoiding $i,j$. When $R=D\setminus\{i,j\}$ the sum is total variation from the swapped menu law, since each moved menu has exactly one partner and fixed menus contribute zero (`variation_eq`).

### Exact structure

At zero error all the atom differences vanish, giving invariance under every linked transposition. Conversely such invariance forces the contrasts to vanish. This proves `classification`. On the active labels linkage is then transitive. If $i,j$ occur together and a positive menu contains $j,k$, swapping $i,j$ in that menu supplies a positive witness for $i,k$ when the three labels are distinct (`linked_trans`).

Each positive menu lies within a single resulting block. Starting at a positive menu $A$, one can reach any same-size menu $B$ in its block by swapping out one element of $A\setminus B$ for one of $B\setminus A$ at a time. Every swap preserves its mass. Lean formalizes this by induction on the size of the difference (`class_mass`). The predicate `BlockUniform` asks that each such $B$ have the mass of $A$ whenever every element of $B$ is linked to some element of $A$. This direct condition also gives the converse by applying it to a positive menu and its image. If only the image has positive mass, apply it in reverse.

Thus `block_classification` gives exactly the laws obtained by choosing a block and size with an arbitrary joint distribution, then a uniform subset of that size in the chosen block. Unoffered types impose no constraints. For a concrete nonexchangeable example, take a singleton menu $\{a\}$ half the time and a uniform pair from $\{b,c,d\}$ otherwise. Global permutation symmetry would exclude this law. Every choice within the pair still satisfies the theorem.

### Simultaneous sharpness of recovery

An extremal signed array would have entries $(-2)^{|B|}$ and subset sums $(-1)^{|A|}$. The issue is to realize it as a probability law satisfying the tests for **all** linked pairs at once.

Fix a distinguished label $i$. Give every nonempty $S$ raw weight

$$
w(S)=2^d+1+\mathbf 1_{i\in S}(-2)^{|S|-1},
\qquad Z=\sum_{S\ne\varnothing}w(S).
$$

All weights are strictly positive. Assign the empty outcome zero mass and a dummy legal menu. For every pair $u,v$ and every $B$ avoiding both, the normalized law has

$$
d_{uv}(B)=(\mathbf 1_{u=i}-\mathbf 1_{v=i})(-2)^{|B|}/Z.
$$

The common background cancels, and when $i\in B$ so do both perturbations. Summation gives the same formula with $(-1)^{|A|}$ for $D_{uv}(A)$. All tests therefore pass at $\varepsilon=1/Z$ (`alternating_test`). Every swap of $i$ with another type attains equality in the variation estimate for every eligible $R$ (`alternating_variation`). This proves `sharp_recovery` with the alphabet fixed. For five types the independent computation gives $Z=1024$ and variation $27/1024$.

## 5. Testing without a prepared collection

Suppose we only observe greedy play from zero stock. For each $n\le K$, require all greedy rules to give the same probability of retaining $n$ distinct types in $n$ draws. This is `FromZero`. No comparisons with unrestricted competitors are required.

### Isolating a prefix

Call a stock $x$ consistent through $K$ if for every $n$ with $c_1(x)+n\le K$ all greedy rules agree on success at target $c_1(x)+n$ in $n$ further draws. Consistency at zero is exactly the assumption. If $x_i=0$ and some positive outcome $a$ offers $i$, consistency transfers to $x+e_i$.

To see why, take any two greedy continuations $P,Q$. On the first draw, use the same priority rule in both policies, favoring $i$ on $a$. If the initial outcome was $a$, follow $P$ or $Q$ on the remaining history with that outcome removed. Otherwise use the common default forever. These are legal greedy policies (`branch_greedy`). Terms off the selected branch agree, while the difference on the branch is $p_a$ times the desired continuation difference. The terminal prize ignores old profiles. Cancellation of $p_a>0$ proves `isolate`. This is an exact argument. Very rare prefixes could make the corresponding statistical comparison difficult.

Inductively one obtains consistency at the stock having one copy of each type in any set $A$ of active types (`cover`). At that stock the two-round test for the missing set $A^c$ has enough time whenever $|A|+2\le K$. Its identity forces $D_{ij}(A)=0$ for linked $i,j$ outside $A$ (`zero_contrast`).

### Why the size cutoff suffices

Suppose every positive proper menu has size strictly less than $K$. For distinct $i,j$ outside $A$, if either $\mu(A\cup\{i\})$ or $\mu(A\cup\{j\})$ is positive then $A$ is active throughout and $|A|+2\le K$. The same conditions hold for each subset of $A$. The preceding argument and cube inversion therefore give $d_{ij}(A)=0$. If both masses vanish this holds immediately. This avoids assuming that every alphabet label is reachable.

The theorem `from_zero_iff` now equates `FromZero` and `Universal` under the size cutoff. Taking $K=d$ always suffices, as expressed directly by `empty_classification`.

For $d\ge 2$ the law `omitOne` gives half its mass to the full menu and half to the full menu minus a fixed $i$. Every greedy pick before round $d$ is new, because fewer than $d-1$ types have been retained and every menu has at least $d-1$ types. Yet $i$ is linked to every other label by the full menu, and exchanging $i$ with any other label changes a menu mass from $1/2$ to zero. The shorter tests all pass and universal optimality fails. Hence $K\ge d$ is necessary and sufficient uniformly over laws on this fixed alphabet (`sharp_horizon`).

## 6. Sharp dynamic regret

An extremal menu discrepancy need not imply large regret. To force the dynamic constant, we construct a different family using a common menu and occasional singleton offers.

### Two pools and an exact recursion

Take $N\ge 1$ hot and $N$ cold types. The full menu has probability $1-N\delta$, and each hot singleton has probability $\delta$, where $0\le N\delta\le1$. For a set $A$ the hit probability is

$$
(1-N\delta)\mathbf 1_{A\ne\varnothing}
   +\delta\,|\{i\in A:i\text{ is hot}\}|.
$$

A transposition changes the hot count by at most one. Hence `shock_test` holds at error $\delta$.

Fix a target $T\le N$ and consider states with $n$ rounds left, $T-n$ distinct types retained and $k$ of those hot. A repeat makes success impossible (`missed`). On a full menu both pools still have unseen types whenever $n>0$. Consider the greedy rule favoring cold types ($b=0$) and the one favoring hot types ($b=1$). Write $C^b_n(k)$ for their success probabilities. By `prefer_curve`,

$$
C^b_0(k)=1,\qquad
C^b_{n+1}(k)=(1-N\delta)C^b_n(k+b)
                   +(N-k)\delta C^b_n(k+1).
$$

The absent term is the probability $k\delta$ of a singleton already retained, times zero. Each curve is nonnegative and weakly decreasing in $k$ on $k+n\le N$. For the induction step both continuation values decrease, and so does the nonnegative coefficient of the singleton term. On a full menu a greedy rule has to take a new coupon. Choosing hot increases $k$, so the hot rule gives the lowest possible greedy success probability. Choosing cold leaves $k$ unchanged and gives the largest possible success probability even among unrestricted policies, since taking a repeat yields zero. Lean proves these simultaneous bounds by induction in `success_interval`. Thus both endpoints are attainable.

### The exact linear coefficient

Put $a_n=\binom n2$ and $q=nk+a_n$. The hot rule has a product formula. The cold rule needs only a lower bound.

$$
\begin{aligned}
C^1_n(k)&=\prod_{t=0}^{n-1}(1-(k+t)\delta)
          \le 1-q\delta+q^2\delta^2,\\
C^0_n(k)&\ge 1-nk\delta-a_nN\delta^2.
\end{aligned}
$$

For the first estimate use the factor $1-k\delta$ and the next value of the linear coefficient $n(k+1)+a_n$. For the second substitute the two lower bounds for $k$ and $k+1$ into the recursion. After subtracting the desired bound for $n+1$ rounds the residual is $n(k^2+k)\delta^2+k a_nN\delta^3$, which is nonnegative. These are `hot_product`, `hot_upper` and `cold_lower`. Thus from zero stock the advantage of the cold rule satisfies

$$
a_T\delta-(a_TN+a_T^2)\delta^2
\le C^0_T(0)-C^1_T(0)\le a_T\delta.
$$

For any $C<a_T$ and $\eta>0$, set $N=T+1$ and take

$$
\delta=\min\left(\frac{\eta}{2},\frac1N,
                 \frac{a_T-C}{a_TN+a_T^2+1}\right).
$$

This satisfies $0<\delta<\eta$ and forces a gap strictly larger than $C\delta$ (`small_shocks`). The statement includes $T=0,1$, when only negative proposed coefficients are ruled out. For fixed $T$ the alphabet stays fixed while $\delta$ can be arbitrarily small. The theorems `sharp_novelty` and `sharp_regret` characterize exactly the valid linear factors. They leave open the optimal nonlinear envelope at a prescribed positive error.

## 7. Checks, interpretation and sources

The [independent checker](../scripts/check_small.py) uses exact rational arithmetic. For all 210 laws on three types with masses in multiples of $1/4$, it computes test differences by explicit two-draw enumeration, checks variation, and solves finite recursions for the smallest and largest greedy rewards and the largest unrestricted reward. It checks novelty through round three and a simultaneous deadline event for all eight binary starting stocks. Of the 210 laws, 36 pass all symmetry tests and 30 first distinguish greedy rules at round three.

For $T=N=4$ and $\delta=1/100$, the worst greedy probability is $470547/500000$, the optimum is $12470403/12500000$, and their difference divided by $\delta$ is $88341/15625$, about $5.654$ against a universal upper bound of $6$. As a check on the optimum, condition on the number of singleton offers. The cold rule succeeds precisely when all their labels are distinct. The script also checks the five-type alternating construction. None of these computations are Lean proof inputs.

The Lean development uses real subtraction for probabilities. The natural subtraction in the perturbation exponent $|S|-1$ occurs on a nonempty menu. Its normalizer is proved positive. The rate constraint guarantees nonnegative full-menu probability even at its endpoint. The recurrences are algebraically defined outside their probabilistic range, but the comparisons use the stated range hypotheses. The [audit](../verification/audit.txt) gives the exact definitions and quantifiers.

### Relation to earlier work

- [Weiyu Xu and A. Kevin Tang, *A generalized coupon collector problem*, Theorem 2, p. 1085](https://people.ece.cornell.edu/atang/pub/11/Coupon_collector.pdf#page=5) give expected-time optimality for a uniform fixed number of draws with or without repetition, keeping one coupon per round. In the present model multiplicities in an offer can be recorded in the outcome, with the distinct choices forming its menu. Both uniform models yield permutation-invariant menu laws. The converse, tests and stability questions in these notes are formulated here.
- [Aristides V. Doumas and S. Spektor, Problem II](https://arxiv.org/abs/2607.01463) study completion under least-collected retention, with detailed calculations for uniform multidraw offers. This study asks when the rule is optimal across menu laws.
- [Dimitrios Los and Thomas Sauerwald, Section 3](https://doi.org/10.4230/LIPIcs.ITCS.2022.103) use majorization to compare allocation processes. Here the local move restricts relabelling to types that can actually compete.
- [Ilya Molchanov, Section 1.3 and p. 8](https://www.cemmap.ac.uk/wp-content/legacy/resources/molchanov_mc/lectures_sets.pdf#page=5) describes determination of a random set by hitting probabilities and integration against its capacity. The finite layer calculation and Boolean inversion above use these classical ideas. The extremal construction imposes all the linked comparisons on one positive law.
- [Sam Lobel and Ronald Parr, Appendix B](https://arxiv.org/abs/2406.16249) study finite-horizon error propagation under model perturbations. The comparison here concerns policies acting under the same transition law, using an error measured by conditional tie experiments.

The search included coupon retention, allocation by minimum load, routing with restricted choices, random set inversion and related formalizations. Searches of indexed sources and citing papers have incomplete coverage. No earlier resolution of this combination of questions was located. Global priority remains unverified.
