# Protecting heterogeneous reserves in online fractional scheduling

## 1. A distinction between installed capacity and the benchmark

A pool of machines has an initial reserve vector $a$. A scheduler sees jobs one at a time and must immediately place all work among the eligible machines. Suppose that in hindsight the new work alone can be scheduled with at most one unit per machine. What reserves are necessary and sufficient to guarantee no online overflow? Which installations minimize *every* overload threshold if individual machines have different bounds? How much can be learned from observing the guarantees?

A two-machine example motivates keeping the initial coordinates separate. With a total of three, the installation $(1,2)$ suffices against that benchmark, but $(1/2,5/2)$ fails. For the latter, a unit job restricted to the first machine already causes overflow. The proof of `pair_budget` in [Checks.lean](../lean/Checks.lean) treats all admissible histories. The size of the problem is not governed by total capacity alone.

The starting point is [Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893, Theorem 1 and Lemma 2, p. 9, and Theorem 3, pp. 10–11](https://arxiv.org/pdf/2603.26893#page=9). They establish majorization optimality and reductions to nested sequences, including nondecreasing quantities in an upper-triangular instance. Their [polymatroid treatment, arXiv:2612.04735, Theorem 1, Algorithm 1 and Lemma 6](https://arxiv.org/pdf/2612.04735#page=18) gives a broader comparison framework. The stepwise lemma allows general load vectors. Algorithm 1 starts the accumulated loads at zero. We use the familiar policy and nested adversary, and claim no novelty for either. Here the same heterogeneous reserves must be held fixed even when changing the adversarial input. The offline quota measures only the new work and can be varied independently of those reserves. Treating initial commitments as ordinary jobs would generally change that quota constraint. This study asks for the resulting exact value, equality cases, design set and inverse information.

### Model

Write $I$ for a finite set of $n$ machines. Reserves and work amounts are real. Reserves may be negative. A job consists of a nonempty set $E\subseteq I$ and a quantity $q\ge0$. A valid split $z$ is nonnegative, supported on $E$ and satisfies $\sum_i z_i=q$. It changes the residual $x$ to $x-z$. There is no rejection or later reassignment. The initial residual is $a$. The operator $x(S)$ denotes $\sum_{i\in S}x_i$.

A rule is a function of the observed job history and the current job. In [Jobs.lean](../lean/Jobs.lean), lists store the **newest** job first, so prefix extension in time uses list cons. The rule must give valid splits on all histories. A randomized rule in the lower bound is a finite lottery over such deterministic rules, using a single private seed for the entire history.

The offline benchmark is a nonnegative nonincreasing sequence $\beta_0,\ldots,\beta_{n-1}$. Put $Q_0=0$ and $Q_k=\sum_{j<k}\beta_j$. A finite history is admissible if it has an offline split of every job with aggregate load $y$ satisfying

$$
 y(S)\le Q_{|S|}\qquad(S\subseteq I).
$$

Only the first $n$ terms of the sequence affect the game. Lean uses an antitone sequence on all natural numbers, which can be obtained by padding with zeros. For a constant sequence $c$ this says precisely that there is an offline schedule of makespan at most $c$. Every prefix of an admissible history is admissible by restricting its splits. The model also covers partial utilization and zero quotas. We never assume that testing a necessary cut condition alone certifies an offline schedule. The lower bound builds explicit offline allocations.

We seek lower bounds $s_k$ on the sum of the $k$ smallest final residuals, or equivalently on $x(S)$ for every $|S|=k$. Another useful observable is the total deficit below $t$,

$$
 D_x(t)=\sum_i(t-x_i)_+.
$$

At $t=0$ this is the total overload. At positive $t$ it measures a headroom requirement. Each observable is monotone as jobs accumulate, in opposite directions for residuals and deficits.

## 2. Exact recursion and the main result

Start at $s_n=a(I)-Q_n$. In decreasing order $k=n-1,\ldots,0$ compute

$$
\begin{aligned}
 h_k&=\max_{|J|\le k}\frac{s_{k+1}+Q_k-a(J)}{k+1-|J|},\\
 s_k&=s_{k+1}-h_k .
\end{aligned}\tag{1}
$$

The denominator is always positive. For each cardinality $j$ it suffices to use the $j$ smallest starting reserves. With sorted prefix sums the recursion takes $O(n^2)$ real arithmetic operations. The Lean definition `level` takes a finite maximum over all such subsets. Define

$$
 W_{a,\beta}(t)=\max_{0\le k\le n}(kt-s_k).
\tag{2}
$$

**Simultaneous guarantee.** The scheduler lowers the highest eligible residuals together, leaving all those already below the cut untouched. It never uses $\beta$. Against every admissible history the result $x$ satisfies $x(S)\ge s_{|S|}$ for every $S$ and $D_x(t)\le W_{a,\beta}(t)$ for every $t$.

**Simultaneous lower bound.** For any finite lottery of schedulers there exists one admissible input of $n$ jobs on which, for each $k$, some $k$-set $S$ has $\mathbb E[x(S)]\le s_k$. The same input satisfies $\mathbb E[D_x(t)]\ge W_{a,\beta}(t)$ for all $t$. For the deterministic scheduler above, one such input attains all lower tails and the entire deficit curve exactly. See [`minimax`](../lean/Main.lean), [`water_exact`](../lean/Adversary.lean) and [`all_thresholds`](../lean/Mixtures.lean).

In particular the optimal guaranteed minimum residual is $s_1$ for $n>0$. An overload budget $B$ at threshold $t$ is attainable if and only if $s_k\ge kt-B$ for every $k$. In the proofs, the residual vector, the nondecreasing knot positions $h_k$, and the aggregate guarantees $s_k$ have separate definitions. No tie-breaking convention on equal machine coordinates is needed.

### Why the cut is well defined

The identity

$$
 D_a(t)=\max_{J\subseteq I} \big(|J|t-a(J)\big)
$$

has a maximizing set $J=\{i:a_i<t\}$. Put $w=s_{k+1}+Q_k$. At step $k$, $w$ is at most every $(k+1)$-set sum of $a$. This is true initially by $\beta_{n-1}\ge0$. Choose a maximizing $J$ in (1). If it contained a reserve strictly above $h_k$, removing that entry would improve the maximum. If it omitted one strictly below $h_k$ and $|J|<k$, adding that entry would improve the maximum. When $|J|=k$, adding such an entry would exhibit a $(k+1)$-set with sum strictly below $w$. Hence

$$
 \#\{i:a_i<h_k\}\le k,\qquad
 k h_k-D_a(h_k)=s_k+Q_k.
\tag{3}
$$

The right side is at most every $k$-set sum, proving the induction for the next step. At $k=0$ the count forces $D_a(h_0)=0$ and $s_0=0$. The empty machine set gives $s_0=0$ directly. The count in (3) specifies the relevant branch of a piecewise-linear equation. Dropping it causes a genuine inverse ambiguity in Section 6.

## 3. Proof of the scheduling bounds

### Upper bound by charging work below a level

For a job $(E,q)$ and current residual $x$, choose a level $v$ with $\sum_{i\in E}(x_i-v)_+=q$. The left side is continuous, is zero at the highest eligible residual and is at least $q$ when that highest value is reduced by $q$. This provides the exact split in [Filling.lean](../lean/Filling.lean).

For any final residual $x$, suppose all machines outside $S$ have $x_i\ge t$. If a past job could use an outside machine, after that job the residual there was still at least $t$. All eligible machines ended that job at or below its cut, so its cut was at least $t$. That job added no deficit at threshold $t$. The remaining jobs were confined to $S$, so their combined work could not exceed $Q_{|S|}$ by offline feasibility. We obtain

$$
 D_x(t)\le D_a(t)+Q_{|S|}\qquad
 \text{if all }i\notin S\text{ have }x_i\ge t.
\tag{4}
$$

Start with $x(I)\ge s_n$, which follows from conservation. Suppose all $(k+1)$-sets meet their guarantee. For a $k$-set $S$, if some outside $i$ has $x_i<h_k$, use the guarantee for $S\cup\{i\}$ and subtract $x_i$. Otherwise apply (4) at $h_k$. Then

$$
 x(S)\ge kh_k-D_x(h_k)\ge kh_k-D_a(h_k)-Q_k=s_k.
$$

Taking the maximum deficit over all sets proves the threshold bound. This is the induction in [`floor_of_charge`](../lean/Upper.lean).

### Matching nested input

Suppose $k+1$ machines remain active in $S$. Send one job of size $\beta_k$ compatible with all of $S$. Delete a machine $i$ with highest post-job residual $v$ among them, then continue on $S\setminus\{i\}$. The deleted machine can take that whole job offline. These assignments use distinct machines, and every subset gets at most the corresponding sum of largest benchmark quantities. [Ladder.lean](../lean/Ladder.lean) proves this explicitly.

Before the job the active residual sum is at most $s_{k+1}+Q_{k+1}$. The initial bound is equality. Every inactive machine started at least as high as all remaining residuals, since it was deleted at a maximum and coordinates only decrease. After the job the sum is at most $s_{k+1}+Q_k$. If $v\ge h_k$, deletion leaves at most $s_k+Q_k$. If $v<h_k$, the post-job active sum is at most $(k+1)v-D_a(v)$, since every active residual is at most both $v$ and its starting reserve. Deletion leaves at most $kv-D_a(v)$. Equation (3) and its count bound give

$$
 kv-D_a(v)\le kh_k-D_a(h_k)=s_k+Q_k.
$$

Indeed, using the supporting set at $h_k$ bounds the increase in $D_a$ from $v$ to $h_k$ by $k(h_k-v)$. This proves the induction. Once $k$ machines remain, exactly $Q_k$ future work is confined to them. These machines therefore witness the desired final inequality for $k$. All witnesses belong to a single chain of sets.

For a finite lottery, average its split at each possible history. This is a valid deterministic rule. Construct the chain by simulating this mean rule, so the entire input is fixed without knowing the seed. On that input its residual equals the mean residual. The inequality $D_{\mathbb E x}(t)\le\mathbb E D_x(t)$ follows by evaluating at a maximizing set for the mean. The argument allows persistent randomness across all jobs.

## 4. What heterogeneity costs

For $n>0$, let $\bar a=a(I)/n$ and define

$$
 C(\beta)=\sum_{j=0}^{n-1}\frac{\beta_j}{j+1},\qquad
 \Delta(a,\beta)=\sum_{k=1}^{n-1}\frac{D_a(h_k)}{k(k+1)} .
$$

The sharp minimum residual is

$$
 s_1=\bar a-C(\beta)-\Delta(a,\beta).
\tag{5}
$$

To prove this, divide (3) by $k$ for $k\ge1$. Use $s_{k+1}=s_k+h_k$ to obtain

$$
 \frac{s_{k+1}+Q_{k+1}}{k+1}
 -\frac{s_k+Q_k}{k}
 =\frac{\beta_k}{k+1}+\frac{D_a(h_k)}{k(k+1)} .
$$

The identity telescopes, including the $\beta_0$ term from $Q_1$. The guard in `penalty` sets index zero to zero. The per-machine fractions in the proof only occur with positive denominators.

The levels are nondecreasing. Indeed consecutive equations give

$$
 (k+1)(h_{k+1}-h_k) -
  \big[D_a(h_{k+1})-D_a(h_k)\big]=\beta_k.
\tag{6}
$$

A negative step would make the left side negative by the count in (3) at $h_k$. In particular each spacing is at least $\beta_k/(k+1)$. Therefore the whole defect vanishes exactly when $D_a(h_{n-1})=0$. At the terminal level

$$
 n h_{n-1}-D_a(h_{n-1})=a(I)-\beta_{n-1}.
$$

Consequently $\Delta=0$ if and only if every $a_i\ge\bar a-\beta_{n-1}/n$. In the reverse direction this candidate level satisfies both the equation and the count, so it is the specified cut. These are [`exact_defect` and `first_cut`](../lean/Defect.lean).

At target headroom $t$, any safe installation needs total reserve at least $n(t+C(\beta))$. Equality is achievable by a constant vector. At that exact total, **every** successful installation satisfies

$$
 a_i\ge t+C(\beta)-\frac{\beta_{n-1}}n \quad(i\in I),
$$

and this condition suffices. This includes the case $\beta_{n-1}=0$, when even a small departure from equal reserves prevents attaining the minimum total. For $\beta_j=1$ the symmetric term $C$ is the classical harmonic sum. The nonnegative defect and equality criterion specify precisely what changes with heterogeneous starting reserves.

### Comparing two installations

Write $h_k^a,s_k^a$ and $h_k^x,s_k^x$ for two designs at the same quota. Suppose $a(I)\ge x(I)$ and $D_a(t)\le D_x(t)$ for every $t$. Define $J=\{i:a_i<h_k^a\}$, $m=k-|J|$, and $e_k=s_k^a-s_k^x$. [`propagation`](../lean/Passage.lean) gives the exact identity

$$
 (m+1)e_k=m e_{k+1}+
 D_x(h_k^x)-\big(|J|h_k^x-a(J)\big).
$$

The last difference is nonnegative because $D_x\ge D_a$ and $J$ gives a lower bound for $D_a$. The identity follows by subtracting (3) for the two designs and substituting the supporting set $J$ for the first deficit. Thus $e_k\ge0$ by downward induction. Equality requires the last difference to vanish and either $e_{k+1}=0$ or $m=0$. In this last case a higher-tail advantage may disappear completely before reaching the worst individual machine.

### Linear certificates and interpolation

Each level in (1) gives the family of inequalities

$$
 (k+1-|J|)s_k\le (k-|J|)s_{k+1}+a(J)-Q_k
 \qquad(|J|\le k).
\tag{7}
$$

At least one subset is tight. Replace $s$ by unknowns $z$ and add $z_n\le a(I)-Q_n$. The largest feasible vector in coordinatewise order is $s$. Therefore a target vector $b$ can be guaranteed precisely when this finite system has a solution $z\ge b$. The same water rule handles any family of admissible quota scenarios if the separate certificates exist. The statement [`simultaneous`](../lean/Polyhedron.lean) even allows an infinite family, with one finite-dimensional certificate per scenario.

The bounds $s_k$ are jointly concave in the initial vector and benchmark. A strict convex combination of two instances has equality at index $k<n$ precisely when they have a common tight subset in (7) and either $|J|=k$ or equality also holds at $k+1$. To see this, subtract the convex combination of the two slack expressions from the mixed-instance inequality, using a subset tight for the mixture. The nonnegative contributions are the two weighted slacks and the next concavity gap multiplied by $k-|J|$. For the reverse implication, evaluating at the specified common tight subset forces the current gap to vanish. See [`interpolation_iff`](../lean/Interpolation.lean).

## 5. Capacity design within machine limits

Suppose there is at least one machine and

$$
 \ell_i\le a_i\le u_i,\qquad a(I)=B,\qquad \ell(I)\le B\le u(I).
$$

Choose $w$ with $a_i=\max(\ell_i,\min(w,u_i))$ summing to $B$. Continuity between the smallest lower limit and largest upper limit ensures existence. Every competing installation $x$ with the same constraints satisfies $D_a(t)\le D_x(t)$ for all $t$.

* For $t\le w$, the deficit at each coordinate of $a$ is as small as its upper limit allows. Equality holds exactly if every $x_i\ge\min(t,u_i)$.
* For $t\ge w$, compare the terms $\max(t,a_i)$ and $\max(t,x_i)$. The first is no larger. Summing uses $D_a(t)+B=\sum_i\max(t,a_i)$. Equality holds exactly if every $x_i\le\max(t,\ell_i)$.

By the previous section this design simultaneously minimizes the worst deficits at every threshold and for every quota. The installation and rule can be fixed before either becomes known, as stated in [`provision`](../lean/Main.lean).

For a fixed quota, the complete optimal design set has a shorter description. Under the dominance just established, equality of the full curves is equivalent to equality of $D_a$ and $D_x$ at the levels $h_k^a$ of the clamped design. Necessity follows from the inverse result below. For sufficiency reverse the propagation argument. It requires the deficit comparison only at these particular levels. Among the levels at or below $w$, use only the largest as the lower-limit test. Among those at or above $w$, use only the smallest as the upper-limit test. An empty side contributes no restriction. The original box and total together with these strengthened coordinate bounds describe the full equivalence class. See [`two_knot_test`](../lean/Design.lean).

## 6. What the optimal curve reveals

From (1) and the initial condition, $s_k=\sum_{j<k}h_j$. Since the levels are nondecreasing,

$$
 W_{a,\beta}(t)=\sum_{j<n}(t-h_j)_+.
\tag{8}
$$

Every line $kt-s_k$ is active somewhere, possibly only at a single point shared by several lines. For $0<k<n$ one may take $t=h_k$. The endpoint lines are active far enough to either side. Thus $s_k=\sup_t(kt-W_{a,\beta}(t))$, so the curve determines all levels including multiplicities. [Spectrum.lean](../lean/Spectrum.lean) and [Recovery.lean](../lean/Recovery.lean) formalize this using exposed affine pieces.

**Known reserves.** Equation (6) reads off each $\beta_k$ except the last. The terminal equation in Section 4 recovers the last. More generally, given proposed levels $\sigma_k$, define $B_j(t)=jt-D_a(t)$. Compute

$$
 \widehat\beta_k =
 \begin{cases}
 B_{k+1}(\sigma_{k+1})-B_{k+1}(\sigma_k),& k+1<n,\\
 a(I)-B_n(\sigma_{n-1}),&k+1=n .
 \end{cases}
$$

For an admissible $\beta$, the proposed levels are correct precisely when $\widehat\beta_k=\beta_k$ and $\#\{i:a_i<\sigma_k\}\le k$ for every $k<n$. The reverse proof starts at the terminal equation and uses the count to select the correct root at each descending step. This is `inverse_knots`.

**Known benchmark.** Replacing $a$ by $x$ preserves the whole curve exactly when their totals agree and, at every old knot $h_k^a$, both

$$
 D_x(h_k^a)=D_a(h_k^a),\qquad
 \#\{i:x_i<h_k^a\}\le k
$$

hold. For a strictly positive benchmark the count follows from the sampled values. If $k+1$ or more coordinates were already strictly below $h_k^a$, the deficit would grow by at least $(k+1)(h_{k+1}^a-h_k^a)$ up to the next sample, contradicting (6) with $\beta_k>0$. At the final sample use the total and the terminal equation instead. This is [`sampled_iff`](../lean/Sampling.lean). Zero quotas require care. With zero work and reserves $(0,2)$ the old knots are $0,2$. Reserves $(1,1)$ have the same total and deficits at those two points but a different deficit at one, as [`missing_counts`](../lean/Checks.lean) verifies.

### The limit of observing only one machine

For $a=(0,10-s,10+s)$, $0\le s\le10$, consider every constant benchmark $\beta_j=c>0$. Formula (7) for $k=2,1$ gives

$$
 s_1(c)=\min\left(-c,\frac{40-11c}{6},\frac{20-7c}{4},
                  \frac{10-s-3c}{2}\right).
$$

Here the subscript denotes the worst individual residual, while $s$ without a subscript denotes the spread parameter. If $s\le10/3$, the fourth term is redundant. For $c\le20/3$ it is at least the first, and for $c\ge20/3$ it is at least the third. At $c=20/3$ the observation is $(-10-\max(s,10/3))/2$. Consequently the entire family of single-machine safety queries for all real headroom targets and all $c>0$ determines exactly $\max(s,10/3)$.

For $s=0$ and $s=1$ at $c=1$, the two knot lists are $(-1,8.5,9.5)$ and $(-1,8,10)$. The minimum agrees. The worst total deficits at threshold nine are $10.5$ and $11$. This distinction is checked by [`worst_machine_tie`](../lean/Checks.lean). The exact classification appears in [BlindInterval.lean](../lean/BlindInterval.lean) and [`indistinguishable`](../lean/Main.lean).

## 7. Verification and scope

The [independent rational experiments](../scripts/check.py) compare the sorted recursion with direct splitting on arbitrary benchmark-feasible histories, the nested adversary against a persistent random seed, and exhaustive small starting vectors and quota sequences. They cover 748 small combinations, 330 additional seeded scheduling and provisioning cases through eleven machines, and 3,751 observations in the three-machine family. These tests are separate from the Lean proof. The [audit](../lean/Audit.lean) displays the definitions, theorem statements and axiom sets.

This study concerns divisible work and exact real-valued guarantees. The results allow arbitrary finite histories and finite policy lotteries. The adversarial inputs constructed for a lottery may depend on the known rule distribution. They are independent of the realized seed. No claims are made about restricting the number of jobs below the machine count, integer assignments, migration or partial acceptance.

For an earlier fairness perspective see [Goel, Meyerson and Plotkin, *Approximate Majorization and Fair Online Load Balancing*](https://web.stanford.edu/~ashishg/papers/scheduling_fair.pdf). The search through 2026-12-27 also considered restricted assignment, exact minimax majorization, starting loads, asymmetric reserve design and inverse questions. The references and coverage limits are in [metadata](../metadata.json). The equal-reserve case and several tools have substantial prior literature. Priority for the heterogeneous formulas and inverse results is unverified. This technical note accompanies AI-assisted formal code and has not undergone peer review.
