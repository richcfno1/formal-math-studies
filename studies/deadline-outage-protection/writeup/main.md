# Choosing which slots must survive

A protected slot is one that the processor can count on using. The remaining slots are still usable until they fail. This distinction makes a small protection set potentially much more useful than a fixed timetable.

Two notions of stability pull in different directions. Within one outage budget, it is always possible to reconfigure equally large feasible sets by shortest exchanges. Between neighboring budgets the optimum may change everywhere. The protection count in every time prefix is nevertheless monotone for one canonical choice of optimum. This study develops these claims together with an exact quality bound for the simpler practice of deleting arbitrary redundant protections.

## 1. What the adversary controls

Fix a finite job set \(J\). Job \(j\) requires one slot from a finite set \(W_j\subseteq\mathbb N\). For most of the study, \(W_j\) is a block of consecutive slots. Slots start at zero. The last slot of a window counts as eligible. Windows of different jobs may coincide, even exactly.

A schedule for a failure set \(E\) is an injection \(f:J\to\mathbb N\) with \(f(j)\in W_j\setminus E\). There is a single server and no simultaneous processing. The designer chooses a finite protected set \(H\). A set of failures is admissible if \(E\cap H=\varnothing\) and \(|E|\le b\). Thus

\[
 \operatorname{Robust}(W,H,b)
 \iff \forall E\text{ admissible},\ \exists f\text{ scheduling every job}.
\]

The quantifiers initially allow the schedule to see the entire outage set. Section 3 proves that a causal priority rule achieves this guarantee for interval windows. The planning stage knows the job system. In the online stage the status of slot \(t\) is visible before selecting its job.

Our questions were motivated by [Adjiashvili, Bindewald and Michaels, §1, pp. 2–3](https://arxiv.org/pdf/1703.06074#page=3), who describe node-robust assignment in terms of job and machine sets and failure scenarios. There one purchases machines to use in the surviving assignment. Here one purchases protection for time slots, every slot starts available, and the purchase changes which failure sets are legal. Issues about recourse also arise in [online piercing with recourse](https://doi.org/10.1007/978-3-032-06706-7_2). Our relocation experiment keeps every window fixed while changing the global failure budget. We ask the following precise questions in this setting.

* Is one protection choice cheapest for every nonincreasing time tariff, while allowing online dispatch?
* How good is every protection set from which no single slot can be removed?
* Are shortest exchanges possible inside the robust family?
* How much must be replaced when the budget rises by one?

## 2. Sharp certificates of failure

For a set of jobs \(S\), put \(N(S)=\bigcup_{j\in S} W_j\). For a finite slot set \(I\), put \(d(I)=|\{j:W_j\subseteq I\}|\). An interval with a given count always refers to jobs whose **entire window** is enclosed.

For fixed \(E\), the finite marriage theorem gives the exact condition \(|S|\le |N(S)\setminus E|\) for every \(S\). The Lean proof `hall` invokes Mathlib's finite version `Finset.all_card_le_biUnion_card_iff_existsInjective'` and checks the set identity distributing outage deletion over the union of windows.

For any fixed resource set \(I\) and requirement \(d\), all admissible failures leave at least \(d\) slots if and only if

\[
 d+b\le |I| \qquad\text{or}\qquad d\le |H\cap I|. \tag{1}
\]

Either inequality plainly suffices. If \(d>|I|\), even the empty attack succeeds. Otherwise, failure of both inequalities gives at least \(|I|-d+1\) unprotected slots in \(I\) and this number is at most \(b\). Deleting exactly that many leaves \(d-1\) slots. No natural subtraction is used without first treating the deficit case. This is the key numerical lemma `demand_iff`.

By `cut_test` one can apply (1) to \(N(S)\) with requirement \(|S|\) for every job subset. Equivalently one can test every slot set \(I\) with demand \(d(I)\), by `all_test`. The union of the windows enclosed in \(I\) is contained in \(I\), and \(S\) is contained in the jobs enclosed by \(N(S)\). These two inclusions prove the equivalence. Both tests apply to arbitrary finite eligibility sets.

### Why consecutive windows reduce the test to intervals

Let `Block` mean that every integer between two members also belongs to the set. If \(N(S)\) has a gap \(t\) between its extreme points, split \(S\) into the jobs with some eligible slot on the left of \(t\) and the remaining jobs. No job can straddle the gap. Both parts are strictly smaller than \(S\) and their slot sets are disjoint. After subtracting any \(E\), the slot sets are still disjoint. Hall's inequalities for the two parts therefore add to the one for \(S\).

Inducting on the job subset gives `interval_hall` for a fixed failure set. Quantifying over failures gives `interval_test`, (1) with \(d=d(I)\) for all finite intervals \(I\). Importantly, only the **original** windows have to be consecutive. Removing failed slots can leave many gaps.

One may read the second branch of (1) as a covering constraint on every interval where \(|I|<d(I)+b\). Checking the original job windows alone need not suffice. For instance two jobs with windows \([0,1]\) and \([1,2]\), budget two and \(H=\{1\}\) pass the individual tests. The union needs two protected slots. Failing slots zero and two exhibits the obstruction.

An empty window is permitted by `Block`. It is detected by testing \(I=\varnothing\). The empty job system needs no protection. Budget zero reduces to nominal feasibility. `all_slots` says that protecting the union of all job windows works at any budget exactly when there is a schedule with no failures.

## 3. Passing from offline feasibility to one causal rule

[Prosa's verified EDF result](https://prosa.mpi-sws.org/results/) is an example of the substantial prior literature on earliest-deadline scheduling. Here is the precise version required by the outage model.

For a nonempty window its deadline is its largest eligible slot. `priority_exists` fixes positive integer priorities \(P_j\), all distinct, such that an earlier deadline implies a larger priority. One construction uses an injective label \(a_j\in\{0,\ldots,|J|-1\}\), a maximum deadline \(L\), and

\[
 P_j=(L-\operatorname{deadline}_j)|J|+a_j+1.
\]

Assignments of equal deadline therefore have fixed tie-breaking. Empty windows need never be dispatched.

The predicate `Greedy` says a feasible schedule \(f\) has the following property. Whenever \(t\in W_j\setminus E\) and \(t<f(j)\), some \(i\) is assigned \(t\) with \(P_i>P_j\). Consequently an available slot cannot be idle while a job is ready, and an assigned job has the highest priority among ready unfinished jobs.

For given \(E\) with a feasible schedule, minimize the natural-valued potential \(\sum_j f(j)P_j\) among such schedules. An earlier idle eligible slot would permit a strict decrease by moving its waiting job. If job \(i\) runs before \(j\) even though \(j\) is eligible at \(f(i)\) and has higher priority, then the deadline of \(i\) is at least that of \(j\). The interval property places \(f(j)\) inside \(W_i\). Swap the two assignments. The decrease is

\[
 (f(j)-f(i))(P_j-P_i)>0.
\]

Thus a minimizer satisfies `Greedy`. This argument proves `edf`, with no requirement that surviving slots be consecutive.

Convexity of the original windows is essential to this dispatch argument. For eligibility sets \(\{0,1\}\) and \(\{0,2\}\), a failure at time two leaves a feasible schedule serving the second job first. EDF based on the original last eligible dates serves the first job first and loses the second one.

Why is an existential choice of offline minimizers sufficient? The theorem `causal` compares even two different systems provided they agree through the dates being compared. At each earlier date they must agree on failures, eligibility of every job, and relative priority of coeligible jobs. Inductively the set of completed jobs is then the same. If a job acted in only one system at the current time, the other greedy schedule would have to serve a higher-priority job. That job would still be waiting in the first system, a contradiction. This proves equality of every action, including idling.

In particular, choose a greedy realization for each admissible \(E\) separately. The preceding uniqueness on prefixes makes the choices jointly consistent. `online` proves

\[
 \operatorname{Robust}(W,H,b)
 \iff \exists\,\text{a policy with these greedy actions and prefix consistency}.
\]

The formal policy is defined on all finite sets, but correctness and consistency are required only for admissible ones. It can be understood as a rule on observed histories by extending a history with no further failures. The theorem proves existence and causality. It gives no runtime bound for the logical choices used in the proof.

## 4. Removing protection in chronological order

Once (1) is established, the optimization becomes an instance of interval demand hitting. [Datta Krupa R, Basu Roy, De and Govindarajan, §2](https://web.iitd.ac.in/~minati/archive/HitCover.pdf#page=3) describe a greedy approach that fills outstanding demands from the right. The following proof instead analyzes deletion in time order and gives a certificate at every prefix. No assumption that the intervals avoid containment is needed.

Let \(D\) be any finite set of eligible protection sites whose simultaneous protection is sufficient. It may be a strict subset of the slot universe. Choose \(n\) larger than every member of \(D\). Start at \(D\) and, for \(t=0,\ldots,n-1\), erase \(t\) if the resulting set is still robust. This is `prune`. The use of the robust predicate in its definition can be understood via (1). No probabilistic information is assumed.

For \(U\) write \(P_U(l)=|U\cap[0,l)|\). Let \(H\) be the current set just before processing \(t\). The invariant is

\[
 P_H(l)\le P_Z(l)\quad(0\le l\le t)
\]

for every robust \(Z\subseteq D\). Furthermore, every site of \(D\) at or after \(t\) is still protected by \(H\). If deletion succeeds, the new prefix inequality follows at once. Otherwise `critical` finds an interval \(I\) with \(t\in H\cap I\),

\[
 |I|<d(I)+b,\qquad |H\cap I|=d(I).
\]

A failed deletion has to invalidate a previously valid constraint by exactly one. In particular \(|Z\cap I|\ge |H\cap I|\). Writing \(l=\min I\), the identity behind `exchange` is

\[
 P_U(t+1)+|U\cap I\cap(t,\infty)|=P_U(l)+|U\cap I|.
\]

The right side for \(H\) is no greater than that for \(Z\). On the left the term after the prefix is no smaller, since all future sites are still protected. This proves the invariant at \(t+1\).

At termination, `prefix_minimum` gives a single simultaneous minimum of **every** prefix and therefore of the total count. For any nonincreasing natural-valued tariff \(c\), expand \(c(t)\) as the number of levels \(a\ge0\) with \(c(t)>a\). On the finite union of the two sets being compared, each nonempty level set is a prefix. Summing prefix bounds gives `cheapest`. `optimal_policy` combines the cost guarantee with the causal priority policy from Section 3.

Here is a small illustration at budget two. Take windows \([0,2]\), \([1,3]\) and \([2,4]\). The individual windows have two spare slots, as do the two neighboring pairs and the full union. No protection is needed. If the budget rises to three, each individual window must be hit, and the five-slot union must contain three protected slots. Chronological deletion from \(\{0,1,2,3,4\}\) leaves \(\{2,3,4\}\), itself a feasible schedule. Any solution protecting three slots with one earlier than two is weakly more costly for every stated tariff.

A stronger budget narrows the set of feasible competitors. When \(D\) works at the stronger budget, `stronger` makes every prefix count of the canonical solution weakly larger there. This does not imply set inclusion. Section 7 shows how far inclusion can fail.

## 5. Local optimality has an exact threshold

A deletion-minimal protection set is robust and loses robustness on erasing **any** one member. Monotonicity of protection identifies this condition with inclusion minimality. A cardinality optimum is deletion-minimal, but the converse has a budget threshold.

### Budgets at most two

The result `local_small` holds for arbitrary finite job eligibility sets, with no temporal convexity requirement. Suppose \(H\) is deletion-minimal, \(Z\) is robust for the same budget \(b\le2\), and \(t\in H\setminus Z\). A failed deletion of \(t\) gives a slot set \(I\ni t\) for which

\[
 |I|<d(I)+b,\quad
 |I\cap(H\setminus\{t\})|<d(I)\le |I\cap Z|.
\]

Such a witness forces \(b\ge1\) by nominal feasibility. The absence of \(t\) from \(Z\) forces \(|I|\ge d(I)+1\). Hence \(b=2\) and \(|I|=d(I)+1\). There is some \(u\in I\cap (Z\setminus H)\) by the strict inequality. Associate one such \(u\) to every \(t\) under consideration.

Suppose the same \(u\) was associated to distinct \(t,r\), with witness sets \(I,L\). The demand is supermodular,

\[
 d(I)+d(L)\le d(I\cup L)+d(I\cap L).
\]

Indeed a job counted twice is enclosed in the intersection and the union, and a job counted at least once is enclosed in the union. Since \(u\in I\cap L\) is unprotected by \(H\), (1) gives \(|I\cap L|\ge d(I\cap L)+1\). Subtracting demands from the cardinality identity for union and intersection yields

\[
 |I\cup L|-d(I\cup L)\le1.
\]

At budget two the union therefore requires at least \(d(I\cup L)\) protected slots. But \(Z\) misses both \(t\) and \(r\) there. This contradiction proves injectivity of the association in `collision`. Thus \(|H\setminus Z|\le |Z\setminus H|\), implying \(|H|\le |Z|\). At budgets zero or one the argument rules out even a single \(t\in H\setminus Z\).

### Every budget for interval windows

Take one tight critical interval through every \(t\in H\), where \(H\) is deletion-minimal. For each selected interval \(I\), every robust competitor \(Z\) satisfies \(|I\cap H|\le |I\cap Z|\). Remove redundant intervals until the family is an inclusion-minimal cover of \(H\).

No time point can belong to more than two retained intervals. Among the intervals through it, choose one reaching farthest left and one reaching farthest right. Their union includes every other interval through that point, making a third one redundant. This proof also works when a single interval realizes both extremes. `two_at` formalizes the argument without relying on a diagram.

If \(\mathcal F\) is the resulting family, double counting gives

\[
 |H|\le\sum_{I\in\mathcal F}|H\cap I|
 \le\sum_{I\in\mathcal F}|Z\cap I|\le2|Z|.
\]

`factor_two` states this as an abstract covering lemma. `local_large` supplies the family of intervals from the outage problem. The inequality covers even the case where zero protections suffice, with no division by an optimum value.

### Sharpness at every larger budget

For any \(b\ge3\), take two jobs with windows \([1,b]\) and \([b,2b-1]\). Each window alone must be hit, and their union has \(2b-1\ge b+2\) slots. The two-job constraint is automatic. Therefore \(\{b\}\) is optimal, while \(\{1,2b-1\}\) is deletion-minimal. `fork_sharp` verifies these statements, and `local_iff` concludes that for interval systems the universal equivalence between deletion minimality and optimality holds exactly through budget two.

## 6. Shortest exchanges at a fixed budget

A move replaces a protected slot by any previously unprotected slot. The two changes are simultaneous. A `Route` of length \(l\) is a sequence of \(l\) such moves in which the initial, intermediate and final sets are robust for the same \(W,b\). There is no geographic limit on a move.

For any equally sized robust \(H,Z\), each move removes at most one slot of \(H\setminus Z\). The lower bound in `route_lower` is therefore \(|H\setminus Z|\). For the upper bound take the earliest member \(t\) of \(H\setminus Z\) and the earliest member \(u\) of \(Z\setminus H\), assuming the differences are nonempty. If \(t<u\), replace \(t\) by \(u\) in \(H\).

Only intervals containing \(t\) and excluding \(u\) can lose a protected slot. Every such interval ends before \(u\). All members of \(Z\) in it already lie in \(H\), since \(u\) is the earliest new slot, and none are \(t\). After the exchange the interval still has at least as many protections as under \(Z\). All constraints hold. The distance to \(Z\) drops by exactly one.

If \(u<t\), exchange in the other direction, recurse and reverse the route. This proves `shortest` by induction. For two minimum sets all intermediate sets remain optimal since size is constant. `optimal_routes` specializes the result. The proof need not assume that the feasible sets form a matroid.

## 7. A one-step increase can move everything

Fix \(k\ge0\) and put \(m=2k+1\). Give jobs \(0,\ldots,m\) the intervals

\[
 W_i=[6i+1,6i+7],
\]

extending \(W_0\) by one slot to the left and \(W_m\) by one slot to the right. Thus \(W_0=[0,7]\) and \(W_m=[6m+1,6m+8]\). Neighbors meet in exactly one slot, and nonneighbors are disjoint.

Every job has the five private slots \(6i+2,\ldots,6i+6\). Any set of \(r\ge2\) jobs therefore has at least \(5r\ge r+8\) eligible slots. The Hall inequalities for two or more jobs are automatic at both budgets. A job alone needs one protected slot exactly when its window length is at most the budget. Hence

* at budget seven, only the \(2k\) internal jobs must be hit,
* at budget eight, all \(2k+2\) jobs must be hit.

For a run of \(2l\) consecutive jobs starting at \(s\), the unique minimum cover consists of \(l\) contacts,

\[
 C(s,l)=\{6(s+2r)+7 : 0\le r<l\}.
\]

Here the run must be contained in the given chain. To see uniqueness, remove a chosen point hitting the first job. It cannot hit any job after the second. If the cover has at most \(l\) points, the remaining jobs from the third onward force all other points inductively. None of the forced points hits the second job, so the removed point must be the contact between the first two. `cover_unique` carries the upper bound on the run explicitly, preventing any use of a last endpoint past the chain.

Consequently `relocation` gives the two unique optima \(C(1,k)\) and \(C(0,k+1)\). One is congruent to one and the other to seven modulo twelve. They are disjoint. The number of deletions required to stay optimal is exactly \(k\), while the optimum size increases by just one.

For \(k=2\), the six windows run from \([0,7]\) through \([31,38]\). The first optimum is \(\{13,25\}\), the second \(\{7,19,31\}\). The active singleton conditions and their protection witnesses are as follows.

| Job | Window | Budget seven | Budget eight |
|---|---|---|---|
| 0 | \([0,7]\) | Already has slack | 7 |
| 1 | \([7,13]\) | 13 | 7 |
| 2 | \([13,19]\) | 13 | 19 |
| 3 | \([19,25]\) | 25 | 19 |
| 4 | \([25,31]\) | 25 | 31 |
| 5 | \([31,38]\) | Already has slack | 31 |

It is possible to retain both old sites by adding zero and 38. That upgrade costs four slots in total.

In general, for \(k>0\) no superset of the old optimum of size \(k+1\) or less can work at budget eight. It would have to be the unique disjoint optimum. Adding the two external endpoints to the old set always works. `immutable_lower` and `immutable` give the exact new minimum \(k+2\) under the no-removal condition. At \(k=0\) the old set is empty, which explains why positivity is necessary for this last conclusion.

This family isolates the difference between two forms of change. Robust choices at a fixed budget have no extra exchange distance. Across budgets, even the two best choices can have no common site. The example concerns seven rising to eight. It does not classify the first budget where complete relocation is possible.

## 8. Verification and research scope

The script `scripts/crosscheck.py` enumerates multisets of \(n-1\) nonempty interval jobs on \(n\) slots for \(n=2,3,4\). For every outage mask it compares direct search for a schedule with a chronological EDF run. It compares direct adversarial enumeration and the interval criterion over 18,308 protection tests. It also checks prefix minima, local deletion bounds and progress along exchange routes. A fixed-seed search checks 388 cases with arbitrary eligibility sets for the small-budget assertion. Additional tests concern the two-job instances for budgets three through ten, the unique covers for short chains, and the constructed solutions on longer ones.

The checks use explicit enumeration and sets. Lean's proofs quantify over the full indicated domains, with no exhaustive-search result used as a premise. The arithmetic on cardinalities uses natural numbers. Slack comparisons are encoded by addition so a deficit cannot be rounded up to zero and mistaken for a feasible interval. The objective does not count unprotected slots, and the tariff theorem is for nonincreasing nonnegative integer costs.

These notes describe a formal study distributed under Apache-2.0. The [metadata](../metadata.json) records related work, the scope of the search and its limits. The classical ingredients include Hall's theorem, earliest-deadline scheduling and interval covering arguments. Priority for the precise refinements remains unverified. No peer review is claimed.
