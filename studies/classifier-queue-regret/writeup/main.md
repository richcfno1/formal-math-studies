# Classification queues and the value of a first pull

## 1. The conjecture

The model is from [Dugois, Fagnon and Lucarelli, arXiv:2610.01343v1](https://arxiv.org/pdf/2610.01343v1#page=3). A single machine executes every job without interruption. The known confusion matrix gives a multiset of processing times in each predicted queue. Each scenario chooses a permutation of each multiset. A queue selection executes its next job. Sum of completion times for a realized order $p_1,\ldots,p_n$ is

$$
C=\sum_{j=1}^n(n-j+1)p_j.
$$

The comparator knows the permutations and may choose the best interleaving preserving them. Regret subtracts that scenario-specific comparator cost. Section 4.3, page 9, immediately before Theorem 3, conjectures that the deterministic Min-Max Regret optimality of Min-Cost extends to arbitrary class counts. Min-Cost exhausts each queue in turn, in increasing order of average duration.

The [five-job example](../README.md) has three nonempty rows, all diagonal entries positive, all true classes present and no tie of means. Two identical jobs in B have no effect on the scenario count in durations. The alternative is a fixed string of row labels, so it contradicts optimality under either deterministic information convention. The conjecture fails without any need to predict C's order.

The exact classifier rows are recorded in `confusion`. The two deterministic rows generate the vector `known` with one duration 1 and two durations 3. Row C generates either $(1,6)$ or $(6,1)$. The theorem `scenarios` derives exactly these two assignments from the row counts, with row lengths 1, 2, 2. In a separate list model `Serves` describes every interleaving obtained by repeatedly taking a queue head. The function `completion` charges each duration once for the current job and once per remaining job. Theorems `offline_small` and `offline_large` prove lower bounds by complete case analysis on legal interleavings. The definition `AtMost` bounds the cost of a proposed plan by every comparator cost plus a nonnegative allowance. It uses addition to avoid truncated subtraction. The equivalences in `direct_regret` show that the smallest such allowances are 4 for ABBCC and 3 for ABCBC, independently of the general optimization proof.

The pair-cost comparison works on the same two duration scenarios. It proves both lower bounds and attained values for the offline comparator over arbitrary interleavings. The first order permits the sorted durations $(1,1,3,3,6)$, giving 30. In the second, putting the two C jobs last gives 39. Sorting all five durations freely in the second scenario would violate C's chain.

## 2. A reduction for one unreliable pair

Let the two uncertain jobs have durations $0<a<c$ and the known jobs have lengths $b_i\in[a,c]$. Known jobs may come from homogeneous queues and can be identified by index. Any sequence of their lengths can be implemented by pulling a queue with the prescribed known length. Repeated equal lengths are interchangeable. Write $+$ for the scenario $(a,c)$ and $-$ for $(c,a)$.

Each job contributes its own duration plus one copy of it to the completion time of every later job. Thus the cost equals the sum of own durations plus the earlier duration in each unordered pair. A plan places every known job in one of three slots, before, between, or after the hidden jobs. Within each slot the order is by a real key with an index tie break. Any permutation has such keys, for instance its positions.

The known-known contribution is minimized by sorting durations. The hidden-hidden contribution is fixed in each scenario. For a single known length $b$, the cross-pair costs are

| Slot | $+$ | $-$ |
| --- | ---: | ---: |
| Before | $2b$ | $2b$ |
| Between | $a+b$ | $c+b$ |
| After | $a+c$ | $a+c$ |

The column minima are $a+b$ and $\min(2b,a+c)$. They can be attained simultaneously over all known jobs in the relevant scenario while keeping the known durations in increasing order. Put all between for $+$, or put $b\le(a+c)/2$ before and the rest after for $-$. These are the formal offline values. They hold for endpoint times and repeated durations.

For a **fixed sequence**, the middle slot has regret pair

$$
(0,q_i),\qquad q_i=\max(b_i-a,c-b_i).
$$

Of the two outer slots, choosing the closest endpoint gives $(p_i,0)$ with $p_i=\min(b_i-a,c-b_i)$. This weakly dominates the other outer choice. For any choice of the $k$ smallest $p_i$ as outer jobs, the three slots can be ordered with all known tasks sorted. Indeed all lower outer jobs precede every middle job in duration and all upper outer jobs follow every middle job.

For an **adaptive rule**, both branches share the same prefix before the first pull of the hidden queue. After that pull the scenario is known. If a known job is in the prefix, it pays at least $(b_i-a,0)$. Otherwise it pays at least $(0,\max(a+c-2b_i,0))$. Put

$$
p_i=b_i-a,\qquad q_i=\max(a+c-2b_i,0).
$$

For a prefix chosen by the smallest $p_i$, discard any prefix task beyond the midpoint. This lowers the first charge and leaves the second unchanged. Put the surviving prefix first, then pull the hidden queue once. If the first duration is $a$, process the remaining known jobs before the second pull. Otherwise pull again immediately. These plans attain the indicated charges after discarding dominated choices. The formal upper closure `Up` records this distinction and its removal for optimal values. Randomized adaptive rules may sample their complete decision tree in advance. Only two scenarios exist, and the attainable time outcomes depend on finitely many orders, so finite mixtures suffice.

## 3. Deterministic and randomized thresholds

In both reductions sorting by increasing $p_i$ puts $q_i$ in decreasing order. Write

$$
U(S)=\sum_{i\in S}p_i,\qquad V(S)=\sum_{i\notin S}q_i.
$$

Any fixed-cardinality allocation is weakly improved in both coordinates by a prefix. Take the longest prefix $S$ with $U(S)\le V(S)$, and let $j$ be its successor. If the full prefix works then the optimum is zero. Otherwise $S'=S\cup\{j\}$ has $U(S')\ge V(S')$. The exact pure value is

$$
\min\{V(S),U(S')\}.
$$

Every smaller prefix pays at least the first quantity in the second scenario. Every larger one pays at least the second quantity in the first scenario. In the randomized game, minimize the weighted sum $q_j U+p_j V$. Both neighboring cuts are minimizers by componentwise exchange, so every mixture satisfies the same lower bound. Mixing $S'$ with probability $(V(S)-U(S))/(p_j+q_j)$ and $S$ otherwise equalizes the two risks. This attains

$$
\frac{q_jU(S)+p_jV(S)}{p_j+q_j}.
$$

The denominator is positive in both applications since $c>a$. The formal results also cover ties at the crossing. Randomization means the adversary selects a scenario against a distribution before seeing any random choices, as in [Mastin, Jaillet and Chin, §2](https://arxiv.org/pdf/1401.7043#page=4).

For the five-job example the fixed charges are $(0,5),(2,3),(2,3)$, and the adaptive charges are $(0,5),(2,1),(2,1)$. Thus the pure and mixed values in the README follow immediately. A family with times $1,2,3+\varepsilon$ keeps the same classifier and strict means. For $0<\varepsilon\le1/2$, the static value becomes $1+\varepsilon$, while the adaptive optimum is $2\varepsilon$. Its ratio to the Min-Cost regret tends to zero. The source specifies rational processing times, so take rational $\varepsilon$ for this application. The Lean family holds for all real parameters in the displayed range. At exact symmetry, if every known job is a midpoint job, feedback reduces regret to zero while the best fixed lottery still pays half the Min-Cost regret.

## 4. A second exact game, with one known job

Now allow any duration multiset in one queue and a single known job of duration $b$. Write queued durations as $b+x_i$. For physical instances take $b>0$ and all $b+x_i>0$. The Lean inequalities on centered increments hold for arbitrary reals. The order inside the long queue is fixed in a scenario. The only decision is when to insert the singleton. Putting it after $k$ pulls costs a common constant plus the prefix sum $F_k=\sum_{i\le k}x_i$, using one-based job positions. `insert_score` proves the cross-pair identity. The comparator is the least prefix, including the empty one. The formal test compares against every prefix, so no offline tie convention is needed. List take beyond the end simply represents the last prefix.

Let $P=\sum_i(x_i)_+$ and $N=\sum_i(-x_i)_+$. A fixed insertion has minimax regret $\min(P,N)$. Putting the singleton first or last attains the corresponding bound. To see the reverse inequality, if the chosen position is at most the number of nonnegative entries then the adversary can retain every loss after this position and put them immediately next. Otherwise the adversary can put every nonnegative entry in a block ending exactly at the chosen position. The comparator can insert at the start of that block.

**Adaptive insertion has exact value**

$$
V=\max_{U\subseteq\{i:x_i<0\}}\min\{N_U,P-N_U\},
\qquad N_U=\sum_{i\in U}(-x_i).
$$

The empty set ensures $V\ge0$. Lean ranges over decompositions into two lists whose concatenation permutes the multiset. Losses ignore nonnegative entries, so this gives precisely the same possible $N_U$, including multiplicities.

A rule stopping after prefix $k$ is causal if every permutation sharing that prefix induces the same stop. To guarantee regret at most $r$, two tests are necessary when stopping.

1. The current sum is at most $r$ above every previous prefix sum.
2. The total remaining negative mass is at most $r$. Otherwise the still-unseen negative entries could be placed first, without affecting the stop.

They are sufficient as well, since the future drop cannot exceed the remaining negative mass. Both tests are observable from the prefix and given multiset. Use the first prefix passing both. At a global minimum of the path the past test holds. If the remaining loss there is $L>V$, the formula gives $P-L\le V$. At the end the height above that minimum is at most $P-L$. Hence some stop succeeds, even when the chosen minimum is nonunique.

Conversely put the negative jobs outside $U$ first, then every nonnegative entry, then the negative jobs in $U$. In the first two blocks any stop leaves loss at least $N_U$, so the second test forces $r\ge N_U$. After these blocks the height above the first block's endpoint is at least $P-N_U$. This proves the formula. The proof exploits the option of changing the unseen order in an indistinguishable scenario. It does not require the adversary to observe any random draws.

Consequently $V\le P/2$ with equality exactly when a subset of losses totals $P/2$. When $P=N$, this is precisely the equal-partition condition on the negative magnitudes. For example, given positive integers of total $N$, take their negatives and one increment $N$. Choosing $b>N$ gives positive processing times. This interpretation explains how an adaptive threshold can encode a discrete partition question even though finding the optimal static value is immediate.

## 5. Arbitrary reflected rows

For any number of queues, label the positions by $i$, ordered within a row. Let $\mu_i$ be its row mean and let $w_{ij}$ be the probability that position $i$ precedes $j$, with $w_{ii}=1$. For a fixed lottery its expected completion sum is $C_w(t)=\sum_{ij}w_{ij}t_i$. Its margins are nonnegative and $w_{ij}+w_{ji}=1$ for distinct positions. Min-Cost $M$ orders row means, so $C_M(\mu)\le C_w(\mu)$ pairwise.

If each row multiset equals its reflection about its mean, then $2\mu-t$ is legal whenever $t$ is legal. For a static guarantee $R$, compare against any legal interleaving $u$ at $t$, then against Min-Cost at the reflected scenario. Adding the two bounds gives

$$
C_M(t)-C_u(t)+2\big(C_w(\mu)-C_M(\mu)\big)\le 2R.
$$

`reflected_two` only needs those two comparator inequalities. It even allows pair margins without a global distribution. The fixed nature of $w$ across scenarios is essential. A midpoint example attains the factor two. The calculation is a reflection argument of the kind used in centered robust optimization. This result does not assert a uniform factor for arbitrary asymmetric rows.

## Checks and scope

[The independent test](../scripts/check.py) enumerates full schedules and exact segment intersections on 786 small pairs of scenarios. It also solves 3,432 singleton games by a separate adversarial recursion, comparing the result with the subset formula. All 4,218 cases passed. The Lean proofs do not rely on enumeration. The results concern nonpreemptive total completion time. Other comparator conventions, uncertainty about the classifier counts, and randomized stopping on arbitrary long queues are separate questions.
